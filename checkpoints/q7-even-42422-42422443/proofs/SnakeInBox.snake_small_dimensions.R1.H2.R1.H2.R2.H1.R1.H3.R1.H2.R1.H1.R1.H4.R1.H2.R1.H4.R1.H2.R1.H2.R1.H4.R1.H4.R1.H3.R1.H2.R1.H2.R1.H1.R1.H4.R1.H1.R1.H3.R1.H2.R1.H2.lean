import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s36747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 7305739413381651562546) (lf 57349)) (node (lf 88255274414894044227608610) (lf 136349911810076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 663623) (lf 105012487979016) (lf 663623) (lf 663623)) (node (lf 7315693605) (lf 6567779555349635563528) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3260771) (lf 990893080339775544) (lf 5033517067)) (node (lf 102816082649227) (lf 95669054717996) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 860288695038050342) (lf 62127843434513) (lf 62127843434513)) (node (lf 17181843694) (lf 8117504215927661133832) (lf 17181843694) (lf 17181843694))) (node (node (lf 12013756563) (lf 11678277678) (lf 990900776921169990) (lf 12013756563)) (node (lf 31339638579221) (lf 954865381221548084) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 1004413779926663224) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150697582724241866934) (lf 7748569341049868779540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 8855220860888101011472) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 138553095848026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 122608834936902) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 7674737337554715590692) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597575) (lf 3506491) (lf 8117450195821876772914) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 9150666010240467468316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 882786897200971796) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 9002758780282980319240) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279621) (lf 3309941) (lf 7674755365147364638780) (lf 10537279621)) (node (lf 7315365933) (lf 136350985551916) (lf 7315365933) (lf 7315365933)) (node (lf 50033618231379) (lf 105014501408806) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 738671708655091732) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408787) (lf 14362894422) (lf 9003002015344788996178) (lf 14295408787)) (node (lf 64325524299797) (lf 981901273039798324) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 909832140706365500) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 6789149506826970382372) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684861589) (lf 136349106503696) (lf 12684861589) (lf 12684861589)) (node (lf 103916399599773) (lf 9298167932724164952142) (lf 103916399599773) (lf 103916399599773)) (node (lf 794719) (lf 122609505861712) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 1098968476817391652) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 7231970454783723536440) (lf 13221568645)) (node (lf 2751782949) (lf 100066832859176) (lf 2751782949) (lf 2751782949)) (node (lf 14832722117) (lf 860278799299035172) (lf 14832722117) (lf 14832722117)) (node (lf 15772246187) (lf 9002812823478508863496) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3383707) (lf 7674737355146901635140) (lf 9731956871)) (node (lf 1071961176664260750) (lf 9150593961442522431532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 990896932791222314) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434528969722038816768052) (lf 7305712375291212873748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 1080977171206242382) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 131953610063926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 909834889686761540) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 6789203550022498926628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319055) (lf 9298167898639304491024) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 120952655151192) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457297) (lf 882796793678037030) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 891813887195267128) (lf 11208417415)) (node (lf 828755251310133384) (lf 8043735271623384268840) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858267791) (lf 936838888822538276) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 846751503984590856) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715081) (lf 774711505823563816) (lf 9002956971651933814852) (lf 10805715081)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 936853737799548978) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023543) (lf 846758101054357524) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 85771570872336) (lf 1946378251) (lf 1946378251)) (node (lf 136351858475176) (lf 136353267253326) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817045) (lf 122608700719172) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345000124) (lf 9002839860469435924516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319069) (lf 8855211860285916020764) (lf 1319069) (lf 1319069)) (node (lf 6912860231) (lf 9298276037806919712880) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 6051198663690790535176) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 7674692304856976687146) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548869) (lf 3391797) (lf 828760195219259442) (lf 548869)) (node (lf 95119098552453) (lf 8265096193911231774748) (lf 95119098552453) (lf 95119098552453)) (node (lf 581641) (lf 122604674187272) (lf 581641) (lf 581641)) (node (lf 16443547845) (lf 7305649318299359805448) (lf 16443547845) (lf 16443547845))) (node (node (lf 1663115) (lf 3211625) (lf 7453367414664683094076) (lf 1663115)) (node (lf 8633913991695816810658) (lf 1008900880973856812) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 882810541465698342) (lf 62128917192721) (lf 62128917192721)) (node (lf 17181843664) (lf 74774039166984) (lf 17181843664) (lf 17181843664))) (node (node (lf 1220629) (lf 1597492) (lf 945870276863344720) (lf 1220629)) (node (lf 64325524299827) (lf 14227767348) (lf 64325524299827) (lf 64325524299827)) (node (lf 990909030104334484) (lf 105015709204536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8120901689) (lf 9002947938064399990804) (lf 8120901689) (lf 8120901689))) (node (node (lf 10478164998020239958042) (lf 981863889644191760) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 1004418179181199434) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 7674755351953225105444) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3547567) (lf 9002902918560800620594) (lf 1597587)) (node (lf 127005338443943) (lf 94569274638376) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519691862294538) (lf 936830092729516052) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121098281) (lf 7305676339897124077576) (lf 8121098281) (lf 8121098281))) (node (node (lf 1286289) (lf 3424633) (lf 936852082492309564) (lf 1286289)) (node (lf 12684992683) (lf 7896161321232462676012) (lf 12684992683) (lf 12684992683)) (node (lf 102158438020456222074355730) (lf 860285396771553322) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 6567788569145960087572) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 15033172035) (lf 134148204101720) (lf 954848892909928580)) (node (lf 93091568025196665124454420) (lf 1080981565829988404) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553951382) (lf 1004418178241675324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 747687704002871332) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 8265069165716397735952) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916332482716) (lf 8265105231896812109908) (lf 103916332482716) (lf 103916332482716)) (node (lf 1843423) (lf 114356457824336) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 7305739406784581795878) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 8117414170323392626744) (lf 11074183301)) (node (lf 3825541159) (lf 113260972589096) (lf 3825541159) (lf 3825541159)) (node (lf 1712325) (lf 1004400584444756004) (lf 1712325) (lf 1712325)) (node (lf 68727060930605) (lf 7674674271766769500168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706443) (lf 3539327) (lf 9002902928456405270596) (lf 13892706443)) (node (lf 3154485265) (lf 9298276000423524368428) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 1098983323848310826) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 9002812830075578630164) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805747849) (lf 1135023662652096547) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 116560715481146) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1004417079266902084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 7674647265562168016932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269903) (lf 6862945485923151052828) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 9298167937122211463254) (lf 680003) (lf 680003)) (node (lf 843877) (lf 14966161496) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 936839989206581286) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3277149) (lf 909828287046959160) (lf 1122313)) (node (lf 101166412497032) (lf 9298113868637915480104) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405532684431) (lf 105014367027236) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 882780299661443080) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233928) (lf 107213926858796) (lf 990899677409542212) (lf 936836693155233928)) (node (lf 92487031319405306755432466) (lf 123156980039726) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 990896933328093234) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 7674728321559367811092) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 756683905725431824) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 123159530176596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 909835989198389318) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 7674692301558441803812) (lf 1056879) (lf 1056879))) (node (node (lf 15100813457) (lf 10469408796) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173319) (lf 1004392885984198664) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990891) (lf 6936642379230459625480) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 7305793452179133595690) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 846774592386596914) (lf 1106053)) (node (lf 774711505958748292) (lf 9150548916650155622428) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 729157) (lf 1004392886789505044) (lf 729157) (lf 729157)) (node (lf 1892455) (lf 738665112927502344) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3260781) (lf 8117450201319434911804) (lf 13624369291)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 1004413778718703654) (lf 132506252353743) (lf 132506252353743)) (node (lf 7718199347) (lf 6272631656766815633428) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 13087719478) (lf 114356457766992) (lf 46732801187861)) (node (lf 33538930286629) (lf 16107044916) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653250196) (lf 105015709368376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140754200477940) (lf 9002956945263654748180) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 103914386186389) (lf 102264245534736) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 8265096221399022469198) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101304989) (lf 122609103372362) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 8117504231320823922724) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 936846586276347954) (lf 2483101701)) (node (lf 100617059360903) (lf 9297933724652820332584) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772377291) (lf 122605479329812) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 6789203534629336137736) (lf 1925227) (lf 1925227))) (node (node (lf 1417349) (lf 3219847) (lf 945859281747066940) (lf 1417349)) (node (lf 3154468903) (lf 9150539918246993887276) (lf 3154468903) (lf 3154468903)) (node (lf 133605361361107) (lf 882798991828877354) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329415221) (lf 6567806583544469602324) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237139) (lf 16643981347) (lf 1237139) (lf 1237139)) (node (lf 93694038668630720082395158) (lf 1135026961187029044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 1004423675799896124) (lf 5973401685) (lf 5973401685)) (node (lf 16846315707) (lf 6789167521225479897124) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 8265096187314162008080) (lf 221207) (lf 221207)) (node (lf 1135011022429847708) (lf 9150566961834990714964) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1843297) (lf 1099000918584492112) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7674692302657953431590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 7453367412465659838520) (lf 2617319431)) (node (lf 3825541157) (lf 123156577386536) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 846766896274964516) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 828737105475076104) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7600842263877932630150) (lf 13087408144) (lf 7748569367438147846212) (lf 7600842263877932630150)) (node (lf 7583686673) (lf 1080959575597154350) (lf 7583686673) (lf 7583686673)) (node (lf 48933972369429) (lf 860290894866645042) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641205973) (lf 7748461254658811691028) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 828750302433935496) (lf 1117010368419266646) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 107764958036036) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 9002812838871671652388) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564823) (lf 8264898035527627112476) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 9150593986731289870426) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 120959097733212) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 9002812842170206535722) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 936849884811231288) (lf 92918464454791)) (node (lf 90068884478223274941366282) (lf 8855419032465845207080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 990882084351082532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 7674737322161552801800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 963877534184423468) (lf 909835983628353606) (lf 5570207763)) (node (lf 133603213598867) (lf 9150512897748741242926) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 1098983324385181746) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 882786898073387028) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 8855193839290336739344) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 119861129461846) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 1004417079401119814) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 9002857874867945439268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 417827) (lf 100066027552796) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 860290892048072712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 891806191956049962) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 7305793456577180106802) (lf 1597573)) (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 5973352457) (lf 860288693830090772) (lf 5973352457) (lf 5973352457)) (node (lf 6912794663) (lf 7231871349203642138632) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187979) (lf 3482023) (lf 891816086218522684) (lf 1187979)) (node (lf 59926403964965) (lf 117659287601196) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948497) (lf 105014501244966) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 7231862348601457147924) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 13826023502) (lf 1098992666073202768) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 1008919572671742004) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 882810542942093372) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477880) (lf 990873289130475540) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805813397) (lf 117657408552976) (lf 10805813397) (lf 10805813397)) (node (lf 68723570810909) (lf 8265105228598277226574) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053717661) (lf 945870277333106768) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 990882084149723172) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 97863783350322) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 954855485616848936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 105013293449236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 7674647250169005228040) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3441021) (lf 1098981670956761148) (lf 3154255887)) (node (lf 131403384971407) (lf 8265123224305089069100) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 909832139498405930) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329300533) (lf 9002776801278559600660) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 113261912113206) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 1099000917242314812) (lf 6510288981) (lf 6510288981)) (node (lf 9298289549712696230074) (lf 7674611236765148987428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778263) (lf 8855419019271705673744) (lf 778263) (lf 778263)) (node (lf 516143) (lf 9150666041026793046100) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 122609640243282) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 9002857875967457067046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 8117450199120411656248) (lf 11208302727)) (node (lf 101716168335525) (lf 8265069178910537269288) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465358) (lf 891817740586237988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 7453331357280361742344) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728584) (lf 89620667072540) (lf 9002947964452679057476) (lf 10035389081661512728584)) (node (lf 7583637521) (lf 102266258800686) (lf 7583637521) (lf 7583637521)) (node (lf 64327135158341) (lf 1004410480989077554) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 7231970434992514236436) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 101165808402568) (lf 1080987066810892384) (lf 101165808402568) (lf 101165808402568)) (node (lf 12416639145) (lf 116562057658446) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 990899676537126980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 7674674287159932289060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627507527822) (lf 774704901304713244) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14295801989) (lf 9298276025712291807322) (lf 14295801989) (lf 14295801989)) (node (lf 1925349) (lf 1099000919389798492) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 828755795830571050) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342520453) (lf 3514795) (lf 9002956965054864048184) (lf 11342520453)) (node (lf 129204361732267) (lf 9298167911833444024360) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965263) (lf 1099000915631702052) (lf 7583965263) (lf 7583965263)) (node (lf 925805) (lf 9002902895471056437256) (lf 925805) (lf 925805))) (node (node (lf 12013707411) (lf 1080958479508570156) (lf 9002947965552190685254) (lf 12013707411)) (node (lf 1089973376418857106) (lf 9298239972726016966702) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319301) (lf 882810542673657912) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 891794097328144404) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 8264916043329066860560) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 138552827412566) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 108858027212870) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 882795692824231972) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 5973270597) (lf 891817738707189768) (lf 5973270597) (lf 5973270597)) (node (lf 827461) (lf 666607518889443336) (lf 827461) (lf 827461)) (node (lf 3506479) (lf 1098971775352111146) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 7674674294856513683506) (lf 90117)) (node (lf 88255274378863047984037892) (lf 138548935098396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399625) (lf 122604674023432) (lf 5436399625) (lf 5436399625)) (node (lf 7852564549) (lf 6789140484234552836104) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171595) (lf 3309923) (lf 9003002001051137835064) (lf 1171595)) (node (lf 129205167055019) (lf 8264925065921484406828) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096337) (lf 1004403883113906214) (lf 7584096337) (lf 7584096337)) (node (lf 16175186128) (lf 936823496532164616) (lf 16175186128) (lf 16175186128))) (node (node (lf 14161240211) (lf 13087653934) (lf 9003002008747719229510) (lf 14161240211)) (node (lf 64325255864371) (lf 1008908577555300404) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 936853738202202168) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 936830092259754004) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962132) (lf 9664102416) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227824150619963546) (lf 131956428636256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 1099000917913403462) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 891802892078989348) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3522875) (lf 882803390747803698) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 9298239962830412316700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081278475) (lf 1004410478975811604) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 6789167505832317108232) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021445) (lf 3342709) (lf 8117477222917199183932) (lf 11611021445)) (node (lf 59927477723173) (lf 138550008840236) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026216531) (lf 122606687453222) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 8117306064141126238228) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312389) (lf 14631067738) (lf 1098993765584830546) (lf 10537312389)) (node (lf 64324987297813) (lf 1008922871206674484) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1004413780195098684) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 6936723459416915230756) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345237) (lf 138548129792016) (lf 14832345237) (lf 14832345237)) (node (lf 139100906021037) (lf 9150666037728258162766) (lf 139100906021037) (lf 139100906021037)) (node (lf 778331) (lf 990906280049344592) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 6936741474914936373286) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1220741) (lf 3440975) (lf 7305757431078695960632) (lf 1220741)) (node (lf 2751782949) (lf 102265856147496) (lf 2751782949) (lf 2751782949)) (node (lf 1663173) (lf 1004393987374891044) (lf 1663173) (lf 1663173)) (node (lf 1126030764498567338) (lf 7231952413996934955016) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3408255) (lf 891820484265033796) (lf 11745239183)) (node (lf 1071961176664227982) (lf 9298167914032467279916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 1004423674591936554) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676543674628493180980) (lf 7674647256766074994708) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10134659209) (lf 963886881576763476) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 909834883244310596) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 6936777502612443775012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564833) (lf 9150666003643397701648) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 9298140915524447191126) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 122610311200856) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178773) (lf 891803991590617126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 8117459206319666413624) (lf 13355901063)) (node (lf 101166412513444) (lf 8265096200508301541416) (lf 101166412513444) (lf 101166412513444)) (node (lf 131405666967695) (lf 1004417077119418404) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 9002857859474782650376) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940553) (lf 92369915904040) (lf 990899676335767620) (lf 14026940553)) (node (lf 32439284441139) (lf 116559910174766) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 1004418177570586674) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147507) (lf 9002857866071852417044) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959660571) (lf 8043483056850111528976) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 1098986074036666436) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606779068) (lf 7231970443788607258660) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 15100813469) (lf 9297933718055750565916) (lf 15100813469) (lf 15100813469)) (node (lf 5302181895) (lf 860268901815189512) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 6124985639985762959368) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 8117414162626811232298) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 9002839868166017318962) (lf 90119)) (node (lf 125905692598437) (lf 9150539909450900865052) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352517) (lf 1098983321566609416) (lf 5973352517) (lf 5973352517)) (node (lf 16443547813) (lf 7674584199774221926408) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3178861) (lf 7674728343549600366652) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 1080958476085526572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206735) (lf 1004410480183771174) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 1098953083654438920) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465171) (lf 119857706909748) (lf 8117513262709334491216) (lf 29139004465171)) (node (lf 29140480991253) (lf 14362001460) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 101161445818424) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950812216) (lf 945837291514511380) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020038606868) (lf 1008885487811067920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305045) (lf 111063492919370) (lf 15101305045) (lf 15101305045)) (node (lf 1958111) (lf 909817291930681380) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7748569357542543196210) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 8043555127638289121320) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233317385788735498) (lf 1004418175557320724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925737) (lf 7674611221371986198536) (lf 925737) (lf 925737))) (node (node (lf 1417361) (lf 3449251) (lf 8117504244514963456060) (lf 1417361)) (node (lf 12684992677) (lf 8043735273822407524396) (lf 12684992677) (lf 12684992677)) (node (lf 120410953392339) (lf 860290894329774122) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159701) (lf 7231871355800711905300) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 15033983072) (lf 1098999263142969436) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 1135024762163740724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553853078) (lf 105015977639996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 8117315080136474017828) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 8855364976076177129488) (lf 270363) (lf 270363)) (node (lf 138551150198956) (lf 9150548947436481200212) (lf 138551150198956) (lf 138551150198956)) (node (lf 1827035) (lf 122609506025552) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 828753596807315494) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 846777892263657528) (lf 13221666949)) (node (lf 2751782921) (lf 116559507521576) (lf 2751782921) (lf 2751782921)) (node (lf 1810641) (lf 860288694903832612) (lf 1810641) (lf 1810641)) (node (lf 13429788193594314408036) (lf 7748461248061741924360) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 1597475) (lf 7674755369545411149892) (lf 11745222791)) (node (lf 7583686701) (lf 837765192095268910) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076883) (lf 1099000916034355242) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104664576213) (lf 6936804515414115024916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416458901) (lf 1008923975214694486) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 117660227125306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 945863686705791044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 7748434241857140441124) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 9150666042126304673878) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 134153237332056) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 9002947947960004640806) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2751602697) (lf 3293533) (lf 7748569360841078079544) (lf 2751602697)) (node (lf 1400875) (lf 8265105207707556298792) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 90166329540644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 8117450172732132589576) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 11543085091) (lf 9003002007648207601732) (lf 1204243)) (node (lf 102816619585683) (lf 131953073193006) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 1004423675128807474) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798647) (lf 7748515297854340235284) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 92368640737296) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 131955623329876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 1004413780866187334) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 846766895805202468) (lf 1056863) (lf 1056863))) (node (node (lf 303139) (lf 981870486713958428) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 860278797419986952) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 7231790284410349322248) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 7674728333653995716650) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 8117414167024857743410) (lf 1138821)) (node (lf 8412490009117514285188) (lf 8265123215508996046876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973254153) (lf 860278798225293332) (lf 5973254153) (lf 5973254153)) (node (lf 843847) (lf 9002749773083725561864) (lf 843847) (lf 843847))) (node (node (lf 13624500363) (lf 3309933) (lf 882808888305942588) (lf 13624500363)) (node (lf 3020251173) (lf 8855274919476792344620) (lf 3020251173) (lf 3020251173)) (node (lf 132505178595473) (lf 936853736994242598) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395719213236274) (lf 6567779561946705330196) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182836931262867980292) (lf 12483584058) (lf 1098992666073038928) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 16643981364) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 122607895412792) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 990873288056700948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 8855274904083629555728) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 8855392031758801862734) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1098989367538212938) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 936838889694953508) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9002947954557074407474) (lf 4630585349)) (node (lf 127005875364007) (lf 95668786282536) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504331) (lf 990896931314827284) (lf 14698504331) (lf 14698504331)) (node (lf 7449976939) (lf 7231925392399170682888) (lf 7449976939) (lf 7449976939))) (node (node (lf 1417373) (lf 3375485) (lf 9002956967253887303740) (lf 1417373)) (node (lf 91277957943849737030778894) (lf 9298113870836938735660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410819158163) (lf 1004410480452206634) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 7231889370199221420052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 16644333688) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123407855654) (lf 1080987063388209204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 105015977803836) (lf 6510288983) (lf 6510288983)) (node (lf 16846250203) (lf 6936741473815424745508) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 8855391997673941401616) (lf 221199) (lf 221199)) (node (lf 138551150084252) (lf 9298140914424935563348) (lf 138551150084252) (lf 138551150084252)) (node (lf 53332555800657) (lf 115461539430482) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 846767995316830246) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 7674728341350577111096) (lf 4765048839)) (node (lf 2751766537) (lf 131952670539816) (lf 2751766537) (lf 2751766537)) (node (lf 44535523139655) (lf 882810541331480612) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590572) (lf 9002839845076273135624) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 927831143100301328) (lf 936856480538820676) (lf 1187857)) (node (lf 3020234769) (lf 1135002771930906670) (lf 3020234769) (lf 3020234769)) (node (lf 51132995625029) (lf 1004406082942500914) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 828743701202665492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87970997764232) (lf 1008926174237950042) (lf 87970997764232) (lf 87970997764232)) (node (lf 66524279136297) (lf 136351925076026) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 107758515585092) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 6936804524210208047140) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 8855193845887406506012) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 9298167939321234718810) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 120953527591004) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 6936804527508742930474) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342520455) (lf 3440993) (lf 9002947957855609290808) (lf 11342520455)) (node (lf 90068884532266470469812234) (lf 9298140890235679752232) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 105014367191076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 891787498916200456) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 1008900885470511148) (lf 936857580050448454) (lf 5570453523)) (node (lf 837769598262853778) (lf 8855419035764380090414) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785989) (lf 1099000916571226162) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 9002893894868871446548) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 94567664025616) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 123159664394326) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 1004418178912763974) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 7305793448880598712356) (lf 2105595) (lf 2105595))) (node (node (lf 1351843) (lf 102265050841116) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 882810539452432392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 7748299118475156291592) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 936842186887659562) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 7674728338052042227762) (lf 1138823)) (node (lf 30239724216359) (lf 8855446047466539712540) (lf 30239724216359) (lf 30239724216359)) (node (lf 663561) (lf 860290892853379092) (lf 663561) (lf 663561)) (node (lf 16040911047) (lf 747672310840082440) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119755) (lf 3424627) (lf 8117459208518689669180) (lf 11611119755)) (node (lf 59927477723179) (lf 119858310889516) (lf 59927477723179) (lf 59927477723179)) (node (lf 132506252353681) (lf 122606687289382) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662515) (lf 7305649324896429572116) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 14228414548) (lf 990907372917162066) (lf 83418980840616371454885892)) (node (lf 64325255864341) (lf 1080977167783411764) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 882808887433527356) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754200461496) (lf 9003001981259928535060) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 103914654638229) (lf 119856431841296) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 8265123242996786741326) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 1004418179583852624) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 90167201955876) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122437) (lf 3260747) (lf 1098976173398622258) (lf 1122437)) (node (lf 8486322021408760414342) (lf 1008898681950601256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027415749) (lf 122605479493652) (lf 14027415749) (lf 14027415749)) (node (lf 16040943819) (lf 7748434226463977652232) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3506557) (lf 990895279363031100) (lf 5301739535)) (node (lf 131403384938639) (lf 8855419034664868462636) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 1004417077522071594) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 6789203541226405904404) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669491) (lf 116560447045686) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769429) (lf 891820491177246788) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 765702102512386084) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 9298140877041540218896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 9298239993616737894484) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 1098993770618060882) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 7305793449980110340134) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 882806689282687032) (lf 13355786375)) (node (lf 92919941079177) (lf 8855364989270316662824) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 1004411579561197604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 7674692286165279014920) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 10940022812) (lf 945863679793578052) (lf 9731956873)) (node (lf 1369155862459154472) (lf 8043618181331607306286) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 46734814781461) (lf 891817741525762098) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 7674692292762348781588) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 101165808386184) (lf 1117015863829921888) (lf 101165808386184) (lf 101165808386184)) (node (lf 136901614297257) (lf 119860592590926) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 1004423676336767044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 828752497295687716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830097) (lf 94568469331996) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 9150666047623862812768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 134153237332076) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 828755797172748330) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11342585993) (lf 3539297) (lf 990893079266000952) (lf 11342585993)) (node (lf 102815948431499) (lf 9150666016837537234984) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465169) (lf 860280998456541222) (lf 5436465169) (lf 5436465169)) (node (lf 7584194641) (lf 909801897425715208) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161191059) (lf 1080958476085649452) (lf 990900775847395398) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 12214255668) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 882806688410271800) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 9002902902068126203924) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 8855211853688846254096) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 123159932829786) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 122608834773062) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 8117450188125295378468) (lf 2105535) (lf 2105535))) (node (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 581701) (lf 1004411577682149384) (lf 581701) (lf 581701)) (node (lf 827429) (lf 9002677715489687502856) (lf 827429) (lf 827429)) (node (lf 3178801) (lf 1098971775352274986) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 828760193877082162) (lf 155653)) (node (lf 88255274414891845003001860) (lf 8265069172313467502620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 729159) (lf 1004423672310235144) (lf 729159) (lf 729159)) (node (lf 7852564517) (lf 6936714436824497684488) (lf 7852564517) (lf 7852564517))) (node (node (lf 1269899) (lf 3342691) (lf 1098979471933669432) (lf 1269899)) (node (lf 129204361715851) (lf 11543150636) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510223377) (lf 860290894061338662) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541456) (lf 9002947931467330224136) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161436819) (lf 1008901984982138926) (lf 936859779073704010) (lf 14161436819)) (node (lf 33538661834789) (lf 1135009369000722484) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 1004417078461595704) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131097) (lf 8117504222524730900500) (lf 8121131097) (lf 8121131097))) (node (node (lf 10478164982626875818004) (lf 927820693310439440) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9224227823600260169882) (lf 136354475212896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 936859785985917002) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 891802893421166628) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3277117) (lf 9002893911361545863218) (lf 1597579)) (node (lf 100617059377319) (lf 9298275991627431346204) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063694914) (lf 1004411578487455764) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1108016365720617126) (lf 6936741458422261956616) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187973) (lf 3252619) (lf 909830486070214716) (lf 1187973)) (node (lf 103915460059301) (lf 8265069181109560524844) (lf 103915460059301) (lf 103915460059301)) (node (lf 102157552558725185994768402) (lf 1098983323579875366) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 738671709997269012) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474325) (lf 14631329882) (lf 120953527566424) (lf 14295474325)) (node (lf 93091568025198314593337380) (lf 1135023662652096564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 1004417078730031164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 7305658340891777351716) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 7822347307946563190800) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 9298239990318203011150) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 990906273606893648) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 7231925408891845099558) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1351813) (lf 3457359) (lf 7674692312553558081592) (lf 1351813)) (node (lf 2751782921) (lf 8855274917277769089064) (lf 2751782921) (lf 2751782921)) (node (lf 1810635) (lf 860280998322323492) (lf 1810635) (lf 1810635)) (node (lf 68727060930667) (lf 7305739390291907379208) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892722831) (lf 3441023) (lf 8117459212916736180292) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 9150666019036560490540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 105014769844266) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187076642734132) (lf 801722103438393364) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416376981) (lf 1008922875703066708) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 936856487451033668) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 7231925407792333471780) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 6346436651858344083484) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 8855446079352376918102) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 12818677848) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227925) (lf 891803992932794406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3178845) (lf 7674755362948341383224) (lf 13356032135)) (node (lf 92919873962120) (lf 8855392010868080934952) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405532717255) (lf 945860936114782244) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 7305793433487435923464) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027071633) (lf 11275624488) (lf 107759388000324) (lf 14027071633)) (node (lf 63225878470707) (lf 117659421818926) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610181) (lf 105015306551346) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147495) (lf 7305793440084505690132) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107144219) (lf 8264843985735028801552) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 117661971955796) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 1098986069003329604) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054572732) (lf 7305757420083579682852) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319057) (lf 95667980976156) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 1004384089891045384) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 6272559592575707807752) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 846770195682263082) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3506485) (lf 7231970451485188653106) (lf 155659)) (node (lf 125905424130181) (lf 9298113862040845713436) (lf 125905424130181) (lf 125905424130181)) (node (lf 663621) (lf 1099000913752653832) (lf 663621) (lf 663621)) (node (lf 15369543845) (lf 738665111585325064) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3195245) (lf 7748515319844572790844) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 1135001672419278892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948559) (lf 1004411579695415334) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 990866692060708872) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465157) (lf 123156241842228) (lf 9002956978249003581520) (lf 29139004465157)) (node (lf 64324987412517) (lf 14630469684) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 122607895248952) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554745) (lf 8117513229723985657876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478164998020239958036) (lf 1080943082922737680) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218709) (lf 111057050468426) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 7748569349845961801764) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3195205) (lf 936846584934170674) (lf 1089541)) (node (lf 127005875314855) (lf 8264916056523206393896) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698537163) (lf 105013293285396) (lf 14698537163) (lf 14698537163)) (node (lf 991273) (lf 765686709349597192) (lf 991273) (lf 991273))) (node (node (lf 11611119749) (lf 3506553) (lf 936852083834486844) (lf 11611119749)) (node (lf 103365704237220) (lf 8265096202707324796972) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605092925651) (lf 1004406082405629994) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306159669) (lf 7674593213570546450452) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3691175955) (lf 16107462768) (lf 3691175955) (lf 3691175955)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 122608163684412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 747687705345048612) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 9150512881256066826256) (lf 270359) (lf 270359)) (node (lf 138551150198940) (lf 9298122900026426048596) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827031) (lf 1098992671106433104) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 8117396146029278461990) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 9002857885863061717048) (lf 13221798021)) (node (lf 2751766537) (lf 117659019165736) (lf 2751766537) (lf 2751766537)) (node (lf 1810629) (lf 846766894127480868) (lf 1810629) (lf 1810629)) (node (lf 110016824881924623630630956) (lf 828737104132898824) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706439) (lf 1335363) (lf 909834882774548548) (lf 13892706439)) (node (lf 3154452497) (lf 11677368366) (lf 3154452497) (lf 3154452497)) (node (lf 48933972369477) (lf 860288695843356722) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028069) (lf 7231952420594004721684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416360585) (lf 1008923977362178134) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 945863680263340100) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 801730899531415588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826971) (lf 7822176177757792567324) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 9298276023513268551766) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 134148203995224) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 7231925411090868355114) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 936849883469054008) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 9150548923247225389096) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 122606553071652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 882780301003620360) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 11544059948) (lf 1098986069003436100) (lf 1543675923)) (node (lf 133603213631667) (lf 136351119769646) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 105015306715186) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 882786896731209748) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 7600815242275805528080) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 136353669906516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 936857586962661446) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 8117414159328276348964) (lf 1007735) (lf 1007735))) (node (node (lf 319523) (lf 1008892084880834588) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 1004393985495842824) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 7305577260705321746440) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 882798991359115306) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 846774593728774194) (lf 1204357)) (node (lf 1026913085091496068) (lf 8855419025868775440412) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565257) (lf 860280997248581652) (lf 565257) (lf 565257)) (node (lf 843815) (lf 6272640657369000624136) (lf 843815) (lf 843815))) (node (node (lf 10537279627) (lf 3342701) (lf 9002893916859104002108) (lf 10537279627)) (node (lf 4094009387) (lf 113261241024556) (lf 4094009387) (lf 4094009387)) (node (lf 16175079633) (lf 945860936248999974) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 6789140490831622602772) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 13087752250) (lf 990906274479308880) (lf 10182981046450943836164)) (node (lf 64325524332597) (lf 16912449588) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587159) (lf 1098983324787834936) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315284664) (lf 81371108933652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861595) (lf 113259361976336) (lf 12684861595) (lf 12684861595)) (node (lf 33538661785629) (lf 9298113889528636407886) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353237) (lf 1099000918181838922) (lf 16980353237) (lf 16980353237)) (node (lf 8658067577) (lf 9002947946860493013028) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 945853784188928050) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 837761893560385576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 990873288258060308) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 7305712368694143107080) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479498884) (lf 3391869) (lf 990895278289256508) (lf 774704907479498884)) (node (lf 96218744414351) (lf 8265105209906579554348) (lf 96218744414351) (lf 96218744414351)) (node (lf 133604958691475) (lf 891817740988891178) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867061) (lf 7674611227969055965204) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 16643981379) (lf 1499287) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 1135030259721961524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 122608163848252) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 7231889378995314442276) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 9298113855443775946768) (lf 778267) (lf 778267)) (node (lf 516155) (lf 9150593983432754987092) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537232) (lf 122609640079442) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3318163) (lf 8117414160427787976742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 7748515317645549535288) (lf 9597689991)) (node (lf 466985) (lf 136350717116456) (lf 466985) (lf 466985)) (node (lf 61028197556295) (lf 882795693293994020) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314358828) (lf 7231970428395444469768) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1140973577) (lf 1008895936393117712) (lf 8117504248913009967172) (lf 1140973577)) (node (lf 7583670313) (lf 100067235512366) (lf 7583670313) (lf 7583670313)) (node (lf 64327672045651) (lf 882810542271004722) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513108) (lf 828743702544842772) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 101165808402580) (lf 1008926176385433690) (lf 101165808402580) (lf 101165808402580)) (node (lf 66524279119913) (lf 138550948364346) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 122608700555332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 7231952429390097743908) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 9150341751067296202780) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 9150666044325327929434) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 122610311331932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 7453313361573549899818) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907717) (lf 3473761) (lf 945857082723811384) (lf 9731907717)) (node (lf 102816082665643) (lf 8855446054063609479208) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 122606553235492) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 8117459179931387346952) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 8117504250012521594950) (lf 10134659219)) (node (lf 1089973376620322978) (lf 9298140893534214635566) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206611) (lf 860290895269298232) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 7674737328758622568468) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 7600833256674315042832) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 131955757547606) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441861204) (lf 108857557303359) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105591) (lf 7674728330355460833316) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 113260167282716) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 882780300131205128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893029) (lf 666607517547266056) (lf 893029) (lf 893029)) (node (lf 3359023) (lf 936842188229836842) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7748515314347014651954) (lf 1204359)) (node (lf 56628540203047) (lf 9150593952646429409308) (lf 56628540203047) (lf 56628540203047)) (node (lf 729097) (lf 1004406080929234964) (lf 729097) (lf 729097)) (node (lf 16040911015) (lf 8117315064743311228936) (lf 16040911015) (lf 16040911015))) (node (node (lf 1286283) (lf 3178869) (lf 891816087560699964) (lf 1286283)) (node (lf 4094009381) (lf 123156845821996) (lf 4094009381) (lf 4094009381)) (node (lf 1080987069898670224) (lf 990896932522786854) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880275) (lf 7674584206371291693076) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645553156100) (lf 14228676692) (lf 115455969394770) (lf 10182981059645553156100)) (node (lf 33538661720085) (lf 1135020364117164084) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1004410481660166204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1098959680724369428) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 123154966773776) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900734477227950124) (lf 9298140911126400680014) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9298167940976811344028) (lf 114362027802704) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 1098968476817227812) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 990889781804892210) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1080956277062271016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771275) (lf 1098983322371915796) (lf 14832771275) (lf 14832771275)) (node (lf 16040943787) (lf 801715506368626696) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3539325) (lf 9003002003250161090620) (lf 5301985295)) (node (lf 855780147877691534) (lf 9298140892434703007788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361344659) (lf 1004418177033715754) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582389332) (lf 6936777493816350752788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 1008919577168183374) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 891820484734795844) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019293) (lf 765702103854563364) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319067) (lf 8855446040869469945872) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 9298276022413756923988) (lf 1564855) (lf 1564855)) (node (lf 106390194929471083827036192) (lf 1099000918718709842) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375377) (lf 7674728331454972461094) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 9002893914660080746552) (lf 11208351879)) (node (lf 101716168335497) (lf 9150512894450206359592) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 1004413778584485924) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 846751502642413576) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 13087506460) (lf 8117513256112264724548) (lf 14026940559)) (node (lf 11216124825265393434640) (lf 8264979110216524578862) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327135158293) (lf 1004411580500721714) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 846758099712180244) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 123159127523406) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 107764958199876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 8117396144929766834212) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6509830173) (lf 8043555121041219354652) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 134148204101727) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 9002839863767970807850) (lf 3178789) (lf 3178789)))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 101162318233656) (lf 756683911430455428)) (node (lf 129205167038635) (lf 9298239969427482083368) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 860285396503117862) (lf 62128917192783) (lf 62128917192783)) (node (lf 925777) (lf 7748569334452799012872) (lf 925777) (lf 925777))) (node (node (lf 12013723795) (lf 1116987276527599660) (lf 108858899628102) (lf 12013723795)) (node (lf 33538930286643) (lf 1135007169977434164) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319253) (lf 1004410481391730744) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 7674755343157132083220) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 9150359758868735950864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 131956025983066) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 1004423676470984774) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 882795694166409252) (lf 2056439) (lf 2056439))) (node (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294601) (lf 936853734980976648) (lf 4765294601) (lf 4765294601)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 6936804531906789441586) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 8117396152626348228658) (lf 286725)) (node (lf 88255274414894044026257412) (lf 8043735265026314502172) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973270537) (lf 105012488142856) (lf 5973270537) (lf 5973270537)) (node (lf 6778560549) (lf 7231862342004387381256) (lf 6778560549) (lf 6778560549))) (node (node (lf 1400971) (lf 3178857) (lf 7305793462074738245692) (lf 1400971)) (node (lf 6862972516324592599178) (lf 954857684640104492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965201) (lf 1004406082137194534) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541456) (lf 990866690986934280) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 1335348) (lf 8117504252211544850506) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 13825065012) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364932) (lf 1004418177973239864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131065) (lf 936830093601931284) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663781805736280084) (lf 954842291477315600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 936859779543466058) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 9002902910864219226148) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3350935) (lf 891810588660383794) (lf 1335443)) (node (lf 96218610196615) (lf 6862963506918730334248) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328513094792527882) (lf 909832138022010900) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 991345) (lf 7231889363602151653384) (lf 991345) (lf 991345))) (node (node (lf 11611119761) (lf 3375481) (lf 9002920938456868274236) (lf 11611119761)) (node (lf 11611234469) (lf 8855364991469339918380) (lf 11611234469) (lf 11611234469)) (node (lf 102158438020455122562727954) (lf 1099000915765919782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 9002749779680795328532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 15033720928) (lf 1098999263142838360) (lf 14295408773)) (node (lf 93091568025198314593337364) (lf 1008923970718318644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 945860937725395004) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 7674593222366639472676) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832607389) (lf 8043708236831480463376) (lf 14832607389) (lf 14832607389)) (node (lf 139100905906333) (lf 8043744303011894837332) (lf 139100905906333) (lf 139100905906333)) (node (lf 778319) (lf 114362027966544) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 6936804525309719674918) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1613957) (lf 3490127) (lf 846777890921480248) (lf 1613957)) (node (lf 335911) (lf 9297996775047603634216) (lf 335911) (lf 335911)) (node (lf 14832771269) (lf 860285396368900132) (lf 14832771269) (lf 14832771269)) (node (lf 68727060930661) (lf 7453313342881852227592) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222795) (lf 3506559) (lf 891820485607211076) (lf 11745222795)) (node (lf 3154485289) (lf 9298239971626505338924) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056095482002) (lf 122606955888682) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 801722104780570644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416376969) (lf 1117009268907638868) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 9150666024534118629430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 936856481008582724) (lf 67626072694859) (lf 67626072694859)) (node (lf 68726792364093) (lf 7305712384087305895972) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269911) (lf 756690502795198492) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 9150593984532266614870) (lf 614467) (lf 614467)) (node (lf 1153045214564843680) (lf 7248535640) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277077) (lf 936839987864404006) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3244381) (lf 909828285704781880) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 9150539916047970631720) (lf 101166412513416) (lf 101166412513416)) (node (lf 113813078204559) (lf 1004418176631062564) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 7674728314962298044424) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817673) (lf 13087604776) (lf 1098986069003272260) (lf 114909770817673)) (node (lf 92487031301390908245950482) (lf 119858445107246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 122607492595762) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7453367392674450538516) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644179) (lf 9297861653864642740240) (lf 3959644179) (lf 3959644179)) (node (lf 94902964506261946789871642) (lf 119860995244116) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605909) (lf 1099000917779185732) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609204125884) (lf 7453331372673524531236) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1843361) (lf 8855220867485170778140) (lf 1843361) (lf 1843361)) (node (lf 118211393151111) (lf 860277697908342792) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 6567707497755597504520) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 9002857878166480322602) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 7674692309255023198258) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8265105201110486532124) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383241) (lf 860277698713649172) (lf 5436383241) (lf 5436383241)) (node (lf 134155788124324) (lf 8117306057544056471560) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 11476885643) (lf 3244397) (lf 882808886963765308) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 100067101294636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448465) (lf 909832139229970470) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 1098953083654602760) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509573) (lf 12215148598) (lf 990906273405534288) (lf 46731190509573)) (node (lf 64324987412501) (lf 15033172020) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 1004423675531460664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956283577) (lf 945837292856688660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361557) (lf 100065222246416) (lf 10537361557) (lf 10537361557)) (node (lf 33539064438813) (lf 8043735292514105196622) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980386013) (lf 990902975072010314) (lf 16980386013) (lf 16980386013)) (node (lf 1827007) (lf 936838888352776228) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 8117504239017405317170) (lf 1409359877)) (node (lf 127004935774343) (lf 8855211866882985787432) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772278987) (lf 81370236518420) (lf 15772278987) (lf 15772278987)) (node (lf 13282196226605658701864) (lf 765686710691774472) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 1286277) (lf 3187075) (lf 9002947960054632546364) (lf 1286277)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 882810541734133802) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329415253) (lf 747678907909849108) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 16107724912) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 1080983764853276724) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 990896933999181884) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 6567806592340562624548) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 8043735258429244735504) (lf 778273) (lf 778273)) (node (lf 1135011022429847708) (lf 8265123246295321624660) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827023) (lf 1098992666073096272) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 7231970444888118886438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3293523) (lf 7305793459875714990136) (lf 1105927)) (node (lf 335909) (lf 119858042454056) (lf 335909) (lf 335909)) (node (lf 120960239354052) (lf 860290893927120932) (lf 120960239354052) (lf 120960239354052)) (node (lf 13429734148749317144620) (lf 8117396129536604045320) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892968591) (lf 10939924496) (lf 8117477227315245695044) (lf 13892968591)) (node (lf 7583686697) (lf 954858784151732270) (lf 7583686697) (lf 7583686697)) (node (lf 64327403610195) (lf 1004403883919212594) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028053) (lf 7674674278363839266836) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416458889) (lf 1117010366271782998) (lf 12416458889) (lf 12416458889)) (node (lf 31339772813353) (lf 123157785346106) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139091) (lf 1004418178778546244) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 801730900873592868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 8043537106642709839900) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 8855446081551400173658) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 134155384815704) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 7453286339975785627690) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9731907719) (lf 3375457) (lf 8117504242315940200504) (lf 9731907719)) (node (lf 90068884532267570048622626) (lf 8265123222106065813544) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092566125297806) (lf 990896932388569124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 9002893888271801679880) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 13087637548) (lf 8117477228414757322822) (lf 3422724115)) (node (lf 133602945163411) (lf 138550143057966) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045589) (lf 122607492759602) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 8117450179329202356244) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 8264898028930557345808) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 138552693194836) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 936857580520210502) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 846766897147379748) (lf 1007711) (lf 1007711))) (node (node (lf 352291) (lf 1134992876326256668) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 1004403881100640264) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 7453151213295266594824) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 882798992701292586) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 9002857882564526833714) (lf 1335429)) (node (lf 1026915284114751620) (lf 9150566931048665137180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 729169) (lf 860285395295158292) (lf 729169) (lf 729169)) (node (lf 7986798663) (lf 6936723444023752441864) (lf 7986798663) (lf 7986798663))) (node (node (lf 11611021451) (lf 3285391) (lf 7674737350748855124028) (lf 11611021451)) (node (lf 7315234859) (lf 116559775957036) (lf 7315234859) (lf 7315234859)) (node (lf 15101206673) (lf 1004418176765280294) (lf 15101206673) (lf 15101206673)) (node (lf 16846332147) (lf 6936714443421567451156) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645553156114) (lf 13825761358) (lf 9003002014245277368400) (lf 10182981059645553156114)) (node (lf 31339638464533) (lf 954876376337989684) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 1099000916973879352) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905708437688) (lf 1098959680724205588) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14832345243) (lf 116557896908816) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810925) (lf 8043744299713359953998) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832803997) (lf 945870283775557712) (lf 14832803997) (lf 14832803997)) (node (lf 8658067569) (lf 8117513238520078680100) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 990889780731117618) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 11274715176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 1004423673115541524) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 7453286321284087955464) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3416479) (lf 103361341489212) (lf 1171471)) (node (lf 131403384971431) (lf 9150548925446248644652) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 1004411579963850794) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 765693306419363860) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1761431) (lf 16644595832) (lf 1761431) (lf 1761431)) (node (lf 101717107957927) (lf 102266795671606) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 1098983325056270396) (lf 8120901719) (lf 8120901719)) (node (lf 16846119099) (lf 7305676355290286866468) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 8265123208911926280208) (lf 188431) (lf 188431)) (node (lf 516151) (lf 9298167936022699835476) (lf 516151) (lf 516151)) (node (lf 106389051217826615441096736) (lf 115461539594322) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326211) (lf 846767996659007526) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 882806687940509752) (lf 10134560903)) (node (lf 335881) (lf 138549740404776) (lf 335881) (lf 335881)) (node (lf 43435743043599) (lf 1004410480049553444) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 7305757404690416893960) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 1080953530431176720) (lf 936856481880997956) (lf 5435957257)) (node (lf 7583670289) (lf 8855256906177794457646) (lf 7583670289) (lf 7583670289)) (node (lf 51132995624981) (lf 882803389875388466) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 9002839851673342902292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165137297544) (lf 1080983768276009050) (lf 101165137297544) (lf 101165137297544)) (node (lf 1405189058262892584) (lf 8265069188806141919290) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8191345281055680184474) (lf 990899682979577924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 7305739405685070168100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826959) (lf 9297915703657241051164) (lf 1826959) (lf 1826959)) (node (lf 15369674949) (lf 9298239996915272777818) (lf 15369674949) (lf 15369674949)) (node (lf 1892581) (lf 1098999268176199772) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 7674674290458467172394) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 8117513249515194957880) (lf 92918464454789)) (node (lf 96218878664843) (lf 9150593959243499175976) (lf 96218878664843) (lf 96218878664843)) (node (lf 6510223439) (lf 1098983323445657636) (lf 6510223439) (lf 6510223439)) (node (lf 7584194641) (lf 891787500258377736) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 1080958476085461027) (lf 936857581392625734) (lf 10403094675)) (node (lf 1089971177395601554) (lf 8855446057362144362542) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785941) (lf 1004406083345154104) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 891794095985967124) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 7895981161854204739600) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 136353804124246) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441811996) (lf 108864469663814) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105583) (lf 7748515306650433257508) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 116558702215196) (lf 1400995) (lf 1400995)) (node (lf 5436399685) (lf 1004410478170505224) (lf 5436399685) (lf 5436399685)) (node (lf 958565) (lf 8117233999950018412552) (lf 958565) (lf 958565)) (node (lf 3408175) (lf 93465736839210) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 882803389405626418) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 9298167905236374257692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 882810540257738772) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 747672312182259720) (lf 16577781959) (lf 16577781959))) (node (node (lf 1417355) (lf 3277173) (lf 9002902924058358759484) (lf 1417355)) (node (lf 7315234853) (lf 131952938975276) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 1004423674323501094) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 7748371182666264117268) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 14362632278) (lf 1098993765584666706) (lf 10537312403)) (node (lf 64325524299813) (lf 963886874261880884) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215052822) (lf 1004411581171810364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 6567788577942053109796) (lf 8389615731) (lf 8389615731))) (node (node (lf 12684894365) (lf 131951059927056) (lf 12684894365) (lf 12684894365)) (node (lf 95509714816837451367415836) (lf 8855446074954330406990) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 114355585351760) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 990882085223497764) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 1098976173398786098) (lf 11074084997)) (node (lf 1384489) (lf 1134999473396023336) (lf 1384489) (lf 1384489)) (node (lf 1712331) (lf 1099000914557960212) (lf 1712331) (lf 1712331)) (node (lf 16846250187) (lf 801715507710803976) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3359103) (lf 1098981670956924988) (lf 9731956875)) (node (lf 1071961176664260774) (lf 8855446056262632734764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 105014769680426) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582258228) (lf 7231925398996240449556) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 1004411581708681284) (lf 8120967257) (lf 8120967257)) (node (lf 70926889492573) (lf 9002776810074652622884) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1319063) (lf 9150593946049359642640) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 8265123247394833252438) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 120959097602136) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408145) (lf 882796792335859750) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 101716168319113) (lf 7896161319033439420456) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 936853736860024868) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 8117414143935113560072) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697059465) (lf 1080953531236483100) (lf 945863681135755332) (lf 114908697059465)) (node (lf 1369155862324903952) (lf 8855274920576303972398) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 51133264076869) (lf 909832140035276850) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982748884) (lf 8117414150532183326740) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1946378259) (lf 6862891436130552741904) (lf 1946378259) (lf 1946378259)) (node (lf 16711622825) (lf 131955220676686) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 107759388057668) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975676) (lf 828752498637864996) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509830161) (lf 8264916049926136627228) (lf 6509830161) (lf 6509830161)) (node (lf 5839118407) (lf 9298276029010826690656) (lf 5839118407) (lf 5839118407)) (node (lf 1876131) (lf 134155384815724) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7231970447087142141994) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3228003) (lf 1098979471933505592) (lf 1138699)) (node (lf 129204227498123) (lf 9298275998224501112872) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412305) (lf 1004400584578973734) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 936823495189987336) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161207443) (lf 1116999921515298860) (lf 1098987168514900038) (lf 14161207443)) (node (lf 31339638579237) (lf 12482723892) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 1004411580903374904) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 909808494495481876) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 136354072559706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 108864469827654) (lf 14832853205) (lf 14832853205)) (node (lf 2056431) (lf 9002893903664964468772) (lf 2056431) (lf 2056431))) (node (node (lf 29140078338053) (lf 131951865233436) (lf 29140078338053) (lf 29140078338053)) (node (lf 5973352519) (lf 1004417075240370184) (lf 5973352519) (lf 5973352519)) (node (lf 7315693637) (lf 6272631650169745866760) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 7231952437086679138354) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p36747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88e2ee85d707e1080e03b883703f6183c11182028f57222c457887c844718d48d1420380ee02248334077906e41fc03b85df0bba088c7ad87ab20ae010401587b1049e080a3d8c68d0d1e41d408290048407088c7ad82031da600d441b907f00ee1ed40f585f3040a1f8c3d8889f0f56415c83e91bf0e8213bc361420384463d6c41b907f00ee177c2ee87b50f56415c020802b01f2401434785f320fa471c10180fb20ea470c26a91be840707ac6848d0d04020a441518203208d471e11191c5849e3d6a8e1c7e30f62227c36191c18e8246fe226907aa37719dc8d5c6350c9d1ed62ef85dd06460c347699005007a03e401547ab84463d6c01c83c303d620dc83f85f30f5600f47698323233620cc3da87e5049e08123d5c2231eb600e40f58077106e41fc2f985df0bba00ac8d588330f6a1f94127820506460c348dd8ed2844701dc41b907f0bbe177401f907d0056088c33c82910c1a415c83e85f305560a9c8238fd90e8618dc326888b111e1eac3d78801105e0f0c8cd91ab1da645c48ddc0f9200946ae1e1919b07aa3b4c26c80fb20e945960f08154844701dc2ef85dd007e00ac30690570bae3424686840d07f641b483080e307e20fcc05a846122b605ac8d54203a36606848bf80db016901de2ef85dd002200741018223208e45943069057006e3b4c15581a1016a01dc10851658446411c2ef85d91a1234348b28fd9055246ec146516584063d6c02c8fab048641f40f6805b20c2184c02782b122ca45f2111c0591f5607b441b907f0be646fc7ad8243063e41f411182a3040146fe02d90610c1a46f23f4c0b5031e06640ec420380b23eac02d90610fd2080c8dec3fb20ad46ee02b8055002246cc1ba81d8a373458c44551b7905e46d6452888ea367067c07080b4840707b441b907f0be6177c2ec860d1eb641f41218203040a0a4414c82a3061a46d47ec47e980b641841fd90570fd246be3068f5aa35b0ac47ec47e9a0fa088e02d90610c2601647d587dd0f561fa402781ed0486088c19681fb10fa0f1441b85f30c1e100483691ad0baa18d421d9066a35b007483f85df0bb61a3c17b9004906f46cc3058f5b0c12415c01c83c303d641f42f985df0bba17642eb840d07f610548d7906d20c23934769805b07e2114422e9067235a20dc7ec824f0406081414882a3061646d6146904706de401241bc63501020a64213913f106e18ac3d5888b0c9d46ce304819d833a415a8d8c24f227d46b68d68ed3235f182482b85df0bba175c6848d0d081a0fec20a906d20c2393402d83f1007a1184015814922fd46b63f287b51066182c7ad860920ae00e41e185f307aa13b4206907b089641b28d5c1e103b1469637f8141068d06760ce91ab20cd06768d2819d10561eac41b83c30bae01fc012801b07f641841f88451084e18d483e51a59a12343401b80331da639348cfc085233d06761e185f30bae01fc012801b033a41fc305907d1eb618d41fd91a520c20fc42288427106e1eac3ee888b227e18ac327419d878617cc1ea84c9233613ac26c8ed320f641d48d680250bb6008c26281790986175c00d80131a1234341f88523019207640ce8128a35746ac8d6c3fb20c146ae2eb802500360fc422e91a9881a41b28d3c837115e20aa8d1d07d0c1a3d6c8d285f30bae01fc1e3844920da19dc8d1864f22d2109a8d2c299010e3f628d1c0250036114422983f120c1468633c864ea33f020c8cec149028607628cdc603006e13c41ea51998d461cdc17c519789ba03c408d51958c0a0c8c10351938dfe0504294519183ba06ec2dc87d7118221ba8c7c11b231b1f8c3e3c8970f8d462e24691898cc61a128c3c6650585461639585588cab021c05a45c78b52171a328c5df0bba063c0cc91668b9719542e58650a307052c344c14503b11a0e34187770d11460631a8652a2ff03dc07a81d8a2fb0a5c8b9517b83e60964108446f8cde11ba8bcc3bf05811d9e2d7866f08e51d963b287730ecd45260fc9148a2db0024001916ca2ef16bc2375167a2ae07623f7d1670fdd001e45788368003001c0008615044145c60038005061245c28bac8af0fdd45ce00380030c6e09c2444c7430ca5206609b81d88f731ee440c484d8f6221323d6c7ad111145c61b2868f05d1200e3d88802a2df18348af516d8c6a109a8b5c839114a212a8b4c83722cf22bc4455165a2ca08823f5c8b10fd50af61df82bca2cb1fac45887f0a2c722bc3f4516187960f6a8afc1f3042d457643a87c191321f028adc13b027e00aa8acc13d027200aa8abc133026200aa8aac72b02e215628a9c0650475454607c82f680ef01c403b802a8dbf1dec3bb827705811b6636f85db0db129065208b43069e2952520c35106aa29028a7c1f5056a0a1a8a6c3891691452e8a584cb09be41528a5d05709a641d28a4c0f90d360bda8a3c1e1026a05628a2d145228e400c1849072a28f0c5417e9032a28b403c8228303215d450e1fd8415082239ca89fc1eb040544e60fa85e305da08f289bd139226e44fc7b882ff202d45063bd877304f60e0a89cd139062a0bf41888f50a27f0c0c18c8f42a27b24bc468913b85a2240a89bd137227344e4184831f1e8144e67b08305201544de7a98ffd061a413289ac77b0ef244ce02e806103b144c63bc877302f61562897c359026a055a896c0430251) (ReplayFast.packedGroup 6 0x23044074897912e227a434c89710d1209644b882490cf22944334839914a20e23ffc8a50ffd1ff645887fc90fb22bc43e4849915e21223b8c8c90ee1226e4618770910b231c3b84883918a1dc2440c8bf0ee11a4e44d86928bab22042ea487f90fe175243ec87d0ba91f6e44285d48fb3220c2ea41bb8fb206ea3ebc7db03751ede3eb81ba801f1edc00747b38f66003a3e7c1dd0b4216ec43888b70f9e058c0c388b50e461d3443788c110360c3c1b54367876a0d9a1b5c3b506d50db61da836c8a93168c2a4451d8b4a147228fc5a50a3d116e2d3845a88530f1c2144425878e1092253c3c9094d16e62d085b88b6b16842da45b78b4216da7bbc3bb1eed0f6e1e583daa30b16ac8c252318efe48c2917c1f5245d48262d692089d470eec751523587a248d28f6c1f323d947be0f991eea3cb077c8f252018c7248028eac6a523a9466e1e1919a8447016c111519983f246628d1c3b5234547062d591c0a30f0efc8c351558b1245528bdc04922f50afe1df82be858b0efc162421583e60852108c1f3042111ce2d78472850f07dc143428b83ee0a2a144c1f7051115562d5855488730f3c21c515183f24542236c5af08d911ae2d7846a88e316bc2384345877a0d121a4c3bd06910d2e1de834a897f0f4425f438587760e121bfc3bb06fd0df61dd837c847707d411d423783ea08da11ec1f504790a360fb828ca29f022c8a742f383f20bca17bc1f905ed131e1e884c689830f44260423583ea08d21f9c3cd07e514b62d6852c8a5716b429545298b5a14a21a1c3bd06850d1e1de83468dbf031c36f42fb83f20bea17ac1f905e90be60fc82f8851f07dc14743f5879a0fd21f8c3cd07e10fb61e683ec87df0f341f744c587a21312292c5ad0a49149e2d685268b8716a42e1455d8b5615722acc5ab0ab1155e2d585568ab716ac2ad45c18b5217022dfc5a90b7d17162d485c4a4df0f34937526b86ba49aa916c3d1245948660fb9218a4ff182c8ed51f783e647da8c9c5ad232520de0fc8836a34b0ef48d242c1846a08ec30e82c0a4fb03ec09447c990da1f2408c527b8bc61b5a42cc87910b1204e4558812a4f31994340527783ca03a293ac235046e00442eb8214914347c4450527380ba49b411c52718f220aec0ec526f80ca188c1fa526d8196031c01540218bca008411c526b877a1bd409a8346a28305dc8a0526985a60b544cf5267a4ce133c27484e51dd5499e93384dd09b23bb2933cf0b09e2436a932c3d10985498e1df80c3230d498626e90dca4bf05e405f81d8a4bb1e6c29d856f249a496e0ee887b030e1f5641487d4a4b305a439284a10a91495e0f281509eef1cb41bf4e9f9d3e3ddc74c84d71ef516f62d085bc87b701041ed52558cc2197c2f85253877a04d41a1525182d600aa927c873115322ac454524d8b4207742b785b8a3d718348f5524b9de6439c26890e0a4933c6c87584db2241491e3ba877d0eb9130e35284c2a48b0f441e5850ca4871e843af52419dc642cc26d909489870414261523f8f42223c91585f087030eec1c0523d837a071c0a847f3904e1fca91dc1c503a6054291cd227246f07840e381a8a46b03ec2625233a45648ba918c7770ec548be02c823aa45b16ac2d684bea457188430e8790a45309d41bf42e783e20b9a913c1e102a148961688aec9f2f0f4407d84c29d471cb41c04e9f9f2e3a7c2698ea29f2f13b426d8f96a44718dc0f7829b0f55223e3d0888ea4430f44261521f83ca056290ec13506910e0e1dd8382a4370eec3968382a4331904049828ca42f1e5435a874c85870efc161421783e6182c10b5215857e484e33686690be1484620a84092185483e3be87730e3148361238e1ea4171e5c3a65209826e14a2903c3bb0d2e1a6c1c25205837a071c0a9520387761a5c34d837ea40307bc0408272a3ff07cc15591eca3fb1b6434c8508a3f717fc1ea483390da20ca8fcc1bd038e05628fbc60d009a08528fac60b0dad46560788035064613748ca91f3a31a04628f8c86d0f9147be0228210a3db011410b47cb904e1f2a8f5c04d042547a62f085e30e71454e3119152a3cf14ec2dc51e58b421e7424485ba911317f444451e38e4e1e7c3c851e1879a16bc2d683f4a3bf07a48e351dd810209c2400c8af1001476e0f9804904294766167897ea3af181430090ec82b73df42fe8f7e82af055c0df815aa3ab04142634335876e0cd238dc71b1059474e1e6805f019e0fd2177c02b22b20bbc1a351d1805605ac0ec47f591821fd28e7c5a10b7606148e6c871239722dc3e751c9826e0562393c7290e4e17c28e3c0c301d1084e0f98212847307d411c515383ea454a237c5af019e11ba8e0c72f0962156243bc87910ed46be021917f0055468e392816906d5223e32f8790906f1a9408282f68f771a542f886f10db51eae2ea87ab0ca51ed62fd82048f5f023c2f385e50bc20a3c0b9802a8e3722c43dd464d8cca1a1203bc0771c9a1c6c7ad8253235e468c83385f320fa18d414f913f0fc21ebc44787b50cf219323dac7b520fa20dc8e0907e8f6b1ed438dc0771c9a18343d847178e361dd438b51af806600c48d79056a3871e843ae51a3a346110c82b51bfa36a1f828d1c077082a39323dac8370c1d1ec620a905684071ebc447864e80ef01dc83e419d849e0a4c89f407780ee080c7ad860d0339)) (q (ReplayFast.packedGroup 6 0x2e2449b8933170a16a432286d916da15cc35d81110dbe2dfc2bc934f1bae42f41d983ad05b20b4439b817b14aa2bb4898855904ea03ec1c29331098620dc1ac91c88dbf059439091908c8b162c9a8848b16c21b7c32285c2a26310cc0bc855a8c8b1dcc2b58b7f0cb211d439d8b1305a20b5c8e08aed15422d0c8988b53075a4cf432282e32022104c224900ca2631dcc0bd913104ea4b22322cb430ad62dfc05d81db16262d4c39182e30c8a1ef406c523fa47e05640ab812722ad48fe039807922ae48fc01551c18eee1dcc3ba82d905a20b5c52a8aed1542089415f82c304ea07240e7855923820d2c25982f88dbf16a458985c30ef61ddc3b98775126624dc16c82d105ae29545768aa10dbe4cfc1ac8b4326822d4c13a92cb057e07240e7825d070a054c07c812724d94cfe4998937267e2d0c9a08b5304ea4b2c0e481cf070a05640aa80f926614d462c585c0a69310b49a4534f8d76044478d52eda5da210a9a6c12f0dda48729a5c17503b14d263b98777268f156c9a2c1c922ed4d0e35d81111e114d06391816303b60b8c1b5882190421f4c0c45337917a06228c8c187117a482a3a7c1630e461d3c0c443318b16170a0afca01134246445c4922505ae2a84589857123ca21c48e5848903ba09d4198928b16da2d8405d865902be2d0c99b82d906b2295299bc16105b22952963c0430ca9497e02180b4a3231e6458989a117122d4c50084890f9f15c43e7493584ee45e2498c82710411bae0e4855a8c8b206c41f836b08b2057420f855a866304440c64161844a0afc15e87850661057e49889350f322c4c2b887cf16a6077497e8871113e4cdc8e5815f10ea1f04439881310de168419683b7258e497c905919111021914375818d031203640b087daa58f1c743908b7f02f615fc9638384a67f08941618331839e0d220b0c10d06360c3c0d88161001e0144198533d85ea0bcc08091c0a677188c03283f2a67309d4945c0cf25154cde358871f2415057e085815ea66b11d434153338e6a09f41c1530787764c1a998c03d245200aa997d0b91dba13c4847532d839203a2956c72b2559145641381650e4206ec28a8548a65704d40aa53298a0a4582993c5d90bd21b6a992c5d905154c8e13d9316a6432154439531f90ba21c298ec7a10c994c6e3bf92caa63308c498bc2eb00554bd60b192f4a62b05ac0b6802aa5eb0e4c97a531380de00aa988c16f24354c3e3ba877d0ec54c363d08680a6171bdc3c853098cba1162983c73107021a7e34f8790a60b012410b53038092457a980c7ad0fbd4bfe39a8382a5ab0e4c96a52fd8ae21e642dd52fb84ea1dcc3bb838303924b2a97cc77f07054bde0b192f58e460db2979c60922c120662d68818a4971ea492552f18246047c01552ef908e2212976c8550a3d497e3ce925f23c94a4e3d1858f25254bae24c8682a5d30af4161866905194ace39592b2a5cf1f9c41a52e5839e0542971c4950c994ae63d092b8a5c345641a452df817a116a96ec7370ab9057e0af8186a5b7028c04b802aa5b314cc1ef92d78dda04bc28f52d582c615c4969c1dd253d4b4609a8346a59f125434152998cb24a62966c73102e60bc41c252cb84ea45e2964c83707094b1e41b8558a58b05ec2ad474f8e9e22f63ea88bca58705a42a552c183824afe0e78152a57b016411c52bba4be16ea95cc4950b1e16fa95bc58f0b89492e0f1924aa56b05c42ad52b389561552958c65908b14abe390854aa55b10b42ad52aba37e194a950c1dd25414aa60bd87370ab54a9e0619178a54b00fc10a52a38da61d72950d1e5253f47340c4529d81864a3294dc157026a0d8294cc0bb08b14a5e8e685baa52b19641ef845aa52707a424b85c4a52348a403e528f82ca1c842508548a51b19948bc528b8cde45e2944c1e70b854a1e41f845aa50b0aac8f75283892e171a940c84d106149ce3908548a4e3073c0ac525f8e9e496644f8870a49716442e247f38fe61f6a91fc12102a948ce440886ea453015402b81d88f671ecc3ec521d8376221290ac66308e147ee04e802aa3cf00fc10851dd8cca0afa8ecc82310f5473e40d836aa367041435282f8a32b004400e8128a3231d342fe874e919307d491f48c7877e49c23f4c0430fd10bbe1de82ee918b16848c8465180861942160c1f50581230e1de921c91830efc90a48bf83ea48ca45bc1dd239d22d60fa92729163499c92548af8f36479a455c5ab24bd223e2d192588e531ca444748a5877e48a244cc2d923b121e60f5919490db0f0c8fd48618c7247723dac1eb0f6920a601d91b2833b17ec0ce426f83de09ba139c1ef04e509c60f7827088570f1c21545bb8b4216ea10fc1ed043d08860f68220884f0f1c2134333876e0cca198c3b706610da61da836885670ee4159420583d60812100c1eb0401081e0f5820685d307c417443d587860f52254c3c9095112961e484a48a97168c2a544598b4e11623ebc8290fad208e4148822902f20a440b41bb90f206ea3e9c8790fa5211e43c8846904f21e4430400f904e003a3f3c8270fcd1ece43687b290d721b4435484f90da213a422c89910891a4e4558692901722ac40548559156215244fc8b71169217645b885c903b22dc40e4809916e2022440c8c111011ede46087b690b7230442d48519182214241fc8c1107d206e460881a901f) (q (ReplayFast.packedGroup 6 0x1f7c62083bb077a0efc8af85d90bb6182c306828905ea32846448c7b18fa00dc6478c13192706841d4407f80fe304c6498c8517d63276650878d0ef61a049f34c938fbe3104649878307761dec15591ff0752182c64cc1a70eb9324e3ef8c4107760aac1d54c818bea46825f5c3bb077a0c841838ca518fa1f2634d82f480ff328403f8ca5077a0eec9a98c7d0f061dec5f587c907761f7c62082ab07511f2603f83bd07764d4c63e87df188201243c1877b077e1f248af85d90512328463d8c8f034a1d741d547c999420ef41dd935318fa01fc6408c7b0f921f7c620820b23fe323e652878307761dec642875f06121d0c1b28b04990332943ef8c410f061dec1528ca117d71d7c642830913271d0c58a407f8fbe3104024860b22be01fc059899280ff32843ef8c410c1613242828c8910da20ac8ba880123fe01fa4c9c7c913260d7c9eb49938fbe310402481290046182c8af83bd07764d4c63e83bf0db21b6c2f4828f18f6264c5f583db1931264e3ef8c4119421e0c1dd878d0ef60aac0558c850ec60d942258c930d0a19ec06b899280ff32143ef8c410092182c8af8291077a0eec9a98c7d054e31ec1b28637240209cc647800d00fe4f0c6408c9d0e8e2d52640c7df1882182c1de83bb26a631f428186dd0d1632029e1c7830ef611143b14c958e761b72640c7df1882182c3e483bb077e1b6436e835f0bd2320414782fd18f60d9417447df992a31f49e187dea7d7012c9e247df8fbe3266644841119314fa60d1912ca7cf19e458853df8e0a2c4a3efc7c903f61f7c13253d9810e0a1a9e5c62716251f7e9ef84c92795173e3ef87ad0fc246d42fd829f0cf2173a9e5d3cb0f9208fc0a68c1327b200d48c6c119231a1ed29f2c67904021f843ef91b50f5a173e32785cf0c5d4f7e9e593df194a4f8e30493e1808e45829efc7c906be2c4c3828c98a78300d49e053cb8f9207ec13153c58c124ca264ac7c9047e0eec1de82f505e620dc9a9869b01d632546098ca509ba0c8c01a8605278347cc10253bf840e1b049dcc8970fc51f263e48c41278a0ef49e08afa8f934efc9e88c7d23ee32249e08ca52796304c9ec803709e24ee434782e70f9220129e8c3bb077a0bd417985db002a08529dcd3b9061e31f29e5cca507760ef49a993cb18fa0c0c64093cda7920d829e3c04b22c14f069e88c41279a32649e0814d18264f7c2fd93c6a7bf132427384e9191232949edc60907b54f1e9e693c1029a304c9ec93d1188200d49e381190f8e1f8c9ed8204a7bb1a3c36053dba7a2093c62053d987760ef407580ef05e631f29e6d3cd27af1dec3c48718a7ab1a6491a53d383a2070c0aa53d1a77e4f249e653cf8ef61e2438953cda78e0ef4589836119020d4c51b53cb994a0ef49e48b1306c21c1c64053c98ef61e2438853c78ef60ef43c493b918fa4f1462093bf194a0c0c640871106c14f169dc8c7d27870bfc1858c81182605349e0cc99083a2faa9dfc1d1038649fc3058215007e054a9dec03f2777182c10a53b987760ef417a82f326a6176c34d801518260854652832318814ede1de83bf2747016411a521589224e8a249c49324294ed61da872311014ece0fb81f5057d12ee25d852ca7631e94340469f8d461a7a9d7c6e905c60d4419953ad9d9e41cc1918f58926b00ac9368934a7571ea40f4849b0b894ea636586d324254e9e8bc82c304f208a42f853a583d2126c9d1c7a90b8d4e7e2cb89f30b2a4e7a984c0bd26114e8609b8152a73f2d541cc8afea6bb1dd43c28680a67f158c390879903ba4bf41cc933e90af077c05d935d0b791da605d885710a22114437845b0ed24e229cec17b0e6e15629a0c79926814e6e3d38714a73302fc060802aa62701d498952b783ce1e8c95b539782c61c8c1b553958746486a9c9c58f0f460e8c3b153918dfa0d2a9c7c7990ac616ea9c6c1e30b854e2e3d38330a26b1ddc89a82c2a713077c24285bca5ef0e6c13692f6a70f0e6c1c98a92a70b15c40c453838fce1f6a9c0c57114d1496692c87508e9f0e4c3a7537f84ae093c70151af810e07dc8d7537d8ad615a45db529f83ba05942b2929f0b710db60ee836ca6f71c143849084a6f3189c53a49e38dce4dcc456887710b216f40d6851c93bb277455e856513c527762b1857113b94dde3138a7e979b14fc2998bc10ac62f329bac1410a594aee39092baa6e71b9c38540ff820603fc0ec5371877605bc0ec4ba382de0e0a4d6c9ad08f6121c5d149ad938611e44d6536f8ee61a129b6c12502a54dae5ed847717454da633780cf08e11b7e09786dea6234d4c89b52c3874a4c42392c725258520860b78ea2902b1a6c36d436d82c61c942b2882106d906ee09786ed0376205419a5367819608c416153658242049c0155363807602d29b0c4ab0a514d7e9af817505e5470633791c0a6bf20dc9af82f4a6af176c8ff415f82be4d5c5c4535f8d46156209cc13906854d5e4d080b326ad4d7622c935b908a21d29acc3430df20be29abc2d715414d5617191a2a6a703e41795351828214aa9a7c1370a554d062dc933fa4b21d32578c0bb01722bc295dc79925754cf693682c28c8b1914255877d0ab147ee1e883cf0aad470606782c2a32304cc09880af23f51b7e37683348c8b12ac2ab85290866456a261c46f24324a2a0afca011342057c39d8b1303b6) (ReplayFast.packedGroup 6 0x46d408d865303020e4c637939f16912be662983bb077a0efc179935305ea008c60785e90d360a3c63b8c4515f2301c1d683ab034e2fe4637874118e5301e63b8c53181e1e0c1dd877b0e762fe45fecc9907512fe61488c730c6e32d4449865295f30eec2f483bf051e311463b8c0f0012313c19082b119e9264e00483bb077a0efc5fc8c5f05e60bd49e880230bd2176c147899317fa30f466491ff1a6e0ac457c8d1504be10546054af9877e0c4c566499387760ef417a85db23fe2fe462f8c07077a0eec17a85db0bd20efc1798023051e2be466287830ef61d7c67c8993195533e600482b1063633d61df8acc998b00243c1877b077e30548ff875f18360c5467c4af987760ef417982f50bb617a41df8023051e301c62f8bf900121e0c3c6877b198a30548ff875f18361a043a182b10cf22be2662c3bb077a0bcc17a85db0bd20efc011828f27a2301c62f80090f061dec6628caf23fe1d7c67a8d1899f31d0c1588ad2998b47fc6624cf585620c843a18ad2998b1e0c3bd875f132633d412f8bf1882a2fc24c9c3211325301e62f8ddb17f2357461c8c071a220c6c6624ce1854e3102662c00907760ef41df82f50bd20f146708cc4980f4f4412f8415180d33861588acc99bf337c30185fd1ab9337e1dd83bd17fa17fc3e48dda80ff0b8403f86070c0a501266dc6370c9d33361ea91b70c9d32d6419919a9913035c89f4c5f87760ef43e44bfd85c250125fcc3bb077a4d4a5f1c24104091ed615882da878b0eec1df940280ff0eec1de935300fd067638386c080ff01fc0ce84111859067603f80390012090c0ce87b50fca20cc8cd80390012090c3da8c7d07760ef41e287c91b750f163f2883309b60f520cec07f007231f41dd83bd077e0c8c17982f5004617a434d828f199236ec26d819d01af32243f2407f85c20eec1de807f26a650141918c1e80ff31f46a583c90012185412181ed07760ef41df82f326a60bd40118c1f0d1617a401a828f0f6a32bc3ee887d0c6e3572004c07f2812002403f93d919b6035c1fd8cd481af2fe40048bfd078a035c2fd8be3087644fc6768cdf18331f8433c863504052fe61e2800901ae00e42248cd4878b002403f93d9078a502466d4bf3840246fc32743c5880201fc004940919c1002606b85fb03d600245f98be3008e1124221844d17f20f143098bfd227e1f743f091b5183210046c28da30c6a460443e87410d2236b46cb860909f2458260ccbf917e6112462f4bf997e6110c2248be30012035c2fd807f27b235fc6b68d690cee18d432788950fce44fc11f8253276e2fe25fec24f01ad2fce00480d70bf601fc5fe8c19196a2fcc9db823f227e1f848da8da6996b01fc9ec8d3a98332ff400480d70bf630648d880d70bf601fc9ec87e1236a10341fd8d6d087e509c8d04c1980fe4f641fd8d7e97fb035c03f93d9052232945fe829307f632d25fec07f2846035a004c00917c7035c14f8ccc80132f8c03f80d70bf62ff49db823f001208025fec0d7006200e403f93d917f92f8e06b8031007200b40fd82ff061a30645f18bf3278a302a60cc0d700fe1dec1de8789077e0164a05823d19f2306468a85d70bc6141438c86da8013035c01c87e1236a00246d3c0d70bf635748d086370c6a507a004c0d700fe00c401c93d90f06072c2248443089a156c0048bfd97fa2fe2004cda700fe4f641de83bf00b208f42f180090c6a35a42008d849b4f01fc9ec8d7f18bf10046d340098fc246d43ee807f01ae00c4a008035001217ec0f5887d0d1e1a448d08c391bb636dc27e923498b3093489f4bfd80fe4f64a0c8409080211245fe40d780fe4fcc62c8c73283601fca0b878d03aa1dec0e184490cfe369c0748c070cfa035c4cf4c59a7e601fc9ec81d503863164a0b942101d21124a0c4c59a7e601fc9ec8c5918a611242008c5ea84301fca0b878d0ef61a049ec8679133e506c22494211ada035c5fc542b85922baaa10c409080a300293ac1f524e950665f98d3b881234ea9f9c07f27b24fcca0b83fb18b14fce03f93d92831333603f8291194a0a4c6624c19a8124fcc60c830b19994fce18b942097c700d49f98be2a85307440e1815899431d1c65054278c6a35a2a12c5e9051d508e1488293194a32baa10c2ff2812305aa0fccaf27fe3502a0ec6390fe64802a0dd3d91a76505c2048bf2a8330fec20a8bf8994b0eec1de83bf05123294143541784b64edaa0ac2d115c5504e38994118e0e2c4aa07c5e90dad503634c80fb09fa4882a05c25d276d4f361de93cca8130eec1de83bf05ea0bcc2f19407803a08f2a02c3bb077a358c3e48cd4a807021c1475401a7b20ef41df86110c2608f402c8bf8a7ff0eec1df93fd8c82024c14753fb80624fba9fcc63710f94fde31c8426a7eb09648ed53f3806200bc60753f189e6170a9f6c5f7061e4fb29f7c605061a08128c6c0ef061646329f6c68f19094f9e3c181cb09f213fc2ac53d9877a0efc9e1c62300ca08f2652c5e1003608f2650c601040e46fc8c04c9d80b60fca647c0810c7210a2644c83307a9321638284e90d8131f61dd83bd18f7041435282fa98830eec1df93d8982701345f5c60d22c11f7e08c88a10d8101fe6448291193a01fc00187df18820eec1de82a70556328463d8c850c6e2fac609935318fa0d94139917511163202644c07f005a)))) (q (q (ReplayFast.packedGroup 6 0x2ffa621c4f7197130c630a8613188649bc62d4c25984a2ec25f2cbe5186130965da856514152f9620e840517ca35fc61252818a662f02925d24b0e0e1c14686524b9b9e1c2468b4c918b5a16bc30a8613192249bc6b54c8b8b5a16bc30a8613191649bc69f521d8b5a16bc64d926f1af547ce651926f1b01329e2d685af194e49bc6c14cc58b5a16ac66251e19b8610742028c051afe35f28d8c5ad0b5e18543098c9f24de35f28d3c609278d465e2a1839c9c031a6c6edc0f905f1374619b91489b77097c9524db78c1636b601f915e91431a3445091969b4f469c436484b8c6a212c4268839106210a4001886c9b470aac6884d9780b647826c2c6350a8610926bfc5ad0b5e32a26b6c1d30b5a1e1c2d7926f07da0d246b4c5e305ed358e27d8cb89aa3022421c4a0d8b5216ac5068bb30aca2eda6a5c385075934ee1af87189a4f1de43c387189a4316ac2d780930c8210e228bc75b0b39115e34d82f888ab146428b845708aa487268ac01b0169344630591ec99f30dbc1d54cf58b5a16ac65a4c8986de0ea25e1c0391911228645086c2974f16b42d585630ada2e9a5d6c5ad0b562eb42b08bc299e31e2c3bc868099db06b42de4cdf85ae2a62666c5a90b5a332429b853f16e53326601841b082a36842248d54998b03ec2634cb98b5a16ac65c4cc18d3248b265cc0fb098132d61e891d499570c8c1024ca980b60fba3a8c7990ea1164e3d185932719281e5068563140d326639b817b070532562ff8ccc98ef12549254c7383ea07cc13148af8b4215b435988af18df493c3854c6589f20f6a62fc7a50e31313e1ac834898970d8c1464c4780a60882622c81d06d530f661e830d061e378261ecde70646380261cd1f1022930ce3d28711184f1e1433f4c1f8e56155260dd301227d306619b823a982f0cdc17b4c158dfe4dd2603c27b02ee0df2567c0f3060a0ba4567820685bb088416e87ff0fd92f8e121800895a74a041ea4acb8a8210a210fc7e51066087601c860707a9035e4c9807f043a087c56580d715a60c141858c1a81af181c01c84c9182e334418e80d69597087c10e899300fe13245808acb15a7181c01c84c901ad2b2e5658c39061633b2565c60700720f5441a87e715a6305414c8aca95a70c2c5698ca885cb132408c421f843a264c03f8cd5183e0c2c01a821f180e18046ae421f99aa307c077830b006a13248f9421d9326087410f82e51aa12be6302868f040a0b9c567c8010fb91f6e1dd83a885cb01fc66a8c1f06160efc1728acf16020f1665782b100110b9660f84e909c6358c1e28d56843f08744c9807f043d035e00480d717c5087e57c821f182e13b42788ce9078a33c210fcaf9183200241218615043e0b9461987db078a30f23edc60700720f0c00481ed0d1e0c3410287dd10fa18e42228c2685cb137c616421f8012090c3038039061603bc27684f1040a1f948f8821f02fe044a10fc0090486181c01c82050fc246d43ee916322ea1f9c1e183bb0752002430a81ed052231146ed863705621f6c13782e5043d31161dd83c5075a374439d8c0e98332c0460a84ed09e233041e28cc895f32c0457c8c15160232a41858b0896030aa46204af995a630e4676860700720c2c06b8293040d0e76079839c9597181c01c8acb00112b4e14c8607007200241ea88350fce2b2e121913e878b0eec0d3875b07590e7634884a6843b264c03f821d19a2346460d80390c0e0c2c60387e5106634cc4368d330072181c6688c1b0616301c3f091b509b613c46938d370d320e7465593ff18820f1469082910bb232548c0439d983634cc01c860719a20c2c60387dd22ea00240f68299073a34841588860873b13b42228d2e843b264c03f8b01183e01fc66a830500120eec1df821d159632ba10ec0ef006a0c149ff83c51a82357431885d90bd20f1c3008c070fba1f9c400821d0e760e7210ec00903da0efc36e8d630d1e1d0c3ed82e7043a2b4a1cec035060a18041518c070fc61f8441291b5073a32bc57c83c4873b0d941ce4c0797c600225fcc0d7040d2c061dd8bf91832305c1828b0106ca301a60cc31d16112fe65fc8c1709ce3392607c6370ca52fe61828bf9180e13b427386070072303c6e282a31832081a607cc0f27fe362a607ccc1088a32e2603c6070072305462083c5052230e431885d90bd2081c3f091b51112194c64a8c3c97f30c145f3c00907760efc565499380fe311c6298c071326303c5f384e718d12f9e627830718a600241dd83bf17ce3114565c36515952f9e627830701de2fe24c9c07f18a6264c5f38c4a95970ac45654891912e22425fccc4105220f1463986310bfe2fe2603c07f18a60eec60383a9034231946074c079326312c6038be7181e00dc62f8c6e97cf31a40a6841317cd31966038c6511260eec6378c410756311439d8c730bfe18dc14b865298df224c1dd8291055231cc62285ff0c6e02cc1d6873b0ca5319601b8c5f906621b46394c0b861e180c01b8c0b106a0f52605c0ef0f960462603cc0b18ca13241dd8c0718de069c1d6875b18ee13c460780fb2259302e2668c68980f137c6344af98c62194a4c9cc471326303c57c8009065e0eec1de83bf05fa313c0d083a9055231141588ad495f3002419783bd15f5264e084834d27a501fe03f8cdf13262be25fcc03707760f5441a882f0f96) (ReplayFast.packedGroup 6 0x17ec10287e523e2487407884d102310b966cb8c8d00b206743c581d703a61e1c17082e7145a0d1c11d823d047e096c62d91790bf60bfc3098ca7186203bc01a82050fba1f948f882e5192e1a4457ccd211ad60f1c0f8808715f20aa440081f110fa0ba43188c4a9863323412d8c5b0bf608fc0f8819d17ca2bdc0438c970d222be40d082a900f64d8a57ccd211ad60f1c68f829d04021f7443e86351b01184e51687790f0e1aa4a0942e79b2e323464f8c8b05ce316c6968ca7061e3234170926b243a34b45898705194d0b9e64580ef065a32342fd830b006a093c1028af90fba1f94653880123e20b9c3488c9705cb0b94660461194ea11dc52d419d8c2218543098cc317da365c0ce8be5186231fc641814d145930c630886150c26330c5f68d97033a2f946488a2d197630ec6538505196648720cec6150c26330c5f6819d0c2232344028c3104b64a9469685db194e0c6c190830f145a333463f480586160c5c63f8805145934b612d93bc9a270714687cceb065d320e0ce82ff0602320a67bc01d05ed33ae0848152999b1e2c0eb8c8d1a3e0cdc17b82f5003a0dbc8bc823c99871074a044c7f8b5a16bc63f4c3b833a184c1978be518620bfc1888cdd1876347a65dc19d06320c6c641419d8c2618540ce921c995b09648fb42e7865a0cdc66e80ef05cd320e1978c30833b184c30a819d1906329a648cd7f191a201612e8059183106763098615033a325c66084f91965172636783b2833b32cc2e4819d0c2a184c20e8bec833b067430986150ba218446bf8c8d193e097402c8c19065a47dc66e8c3101e60b9c40291f11886322e0a68be4988700d408c45c98c2618542648c43194e33042e48c97099a322a621c6130c2a133c27084e9192e46c46218be48b93132430986151982325c2658cc2833b184c30a921d1976325c0ce84cb099a46c42268c8a833b18543098cbb192e28b4656832f186209445f28043243a17242e884111916110c64893c5194e067444e88a310921f9c1028005094e150c661c44d236132ee6568be50c2a184c90e8d63196710446454c7f99ba49bc63f4cad83a60714651c10902a9325e2d685af192e49bc6b94bfba826329a0cec5c90ba206725f6c5ad0b5e2fec9378bec99071aa430986150ef21e1c38893df243928b62d685af19fe49bc6414a2b8b5216ac5158a2d0aca2712129c25327f5327e12e922e990f090c1298bec986316b42d78c30987f021c1454c3b81f2308e0d0912c983b36842008d7a973b2e3c2b68b9c968f144c5e04af789fa32e2579c33705e92b762d585af1aa10cbe4d6832f089a112c9808c22935b0cbc56e89ad08964c043c58779089619fc2268add0b521e1c2d78d61191633f46a4867715e61c4c6b3870726d52bce2268c431a9e0f240d185a90b564c1428181a5054e167468e8cb328161cec9114add8bea17e42268d60935b0cbc0d180450b5a16bc4d68129089a00740a683ef15b6450c69f49ad865e310c28089ad1a9e10446da49ad865e112c2808add135a35c42068d3e935b0f243c58779089619fc3c385030e22075c2d681c50b5e0fb41f785d70c22016c8ff9303054e03a466689ad1b5636c4692937519752b76197850115b710141fd8d548d1707bc2fa93f8865f1e043bc832f0eba368c3b1432f983a1e2c3c081d70ef216a40e685ab0d160cbc61f8af7054e1a048bc83831ab637643058e0127ea2bcc6ea8ca31a6a331c67782b106ca2b6c2b18adc95e707343c0838303ae1e2c8bc8af319d634c46618c9f0cf20d941588ade95e7075c3c591790b5216ac3a38c8715e632b257bc049042e5062579c2b10cf22bcc2b18af6865f1e1c3bc8b470e320cba5a3c049042e30eca0c432f83a61e1c8f983490f161e043bc81cd05560a9c34083831ab637648a4832f1a2633bc6e48d35198e0d943848b52865f0cbc3a38d0f1b8619e43848b88865f074c3c3834919ee334c6438d2d065e19e43848b46a833356c6eccddf1bb21d1c69c51f3a3e649fc12d93d983a607140ac51f39ab6377c6ec8747187e34e26adcd5b0e821d1461f8d349ab737543a18d31187f0aac61dc1a107652bd617b83848d1730743c587790d022bd4602868b28323752602c5ab17011a2e14885ad0b56301433c867d23e636ac15582a7087e34d46638d91186e07bc1e383d123aa358c6628cef1ac21a2c1b285f9283930162d48bdd187615840928bba95eb1e2c3bc868100921e1c10b8af50e26301433c8ddf1a261c1c5c64c05a4962f8257ac04922f64c0c10885d90bb6183412f8cc515ea356c20a8c0498774f645114af583ae1e2c16185ab0b5e2bd46a89419186f36442a18db895eb2af45eb82cb15e9307661b8c3b183a30fc3a087810ef21d7461d878b0ef21a04a0c541ba7e6288a60ecd11186e30ec3c587810ef20aac60e87630d021d1ca0cc6791715505e62b841118d9502e6218781039a353c34686911ace33640d283831c01502630a861324391af63a086bca80b104490e53298c1a012499442dd85620b72a00c23f23ed47ce2d685af0c2a184c8f953ff89422e429e9d3d313c14fce5eb93d98aca2f729e9c5a90b562afc2b28abaa34318dc8d04beb8a022faa9e8c70715414e7e30a8051049608829bac68d0e86488a28bc5fb227d06960d285a90b56140c28b5301882a0fec2068d711afe)) (q (ReplayFast.packedGroup 6 0x3a0a557cf690c1a097c84584151cb52a4e15b823900360a2a4f0c77f06fe0e0415b8651811e0a2a15dc6510576278454982a123de3da24f0c65113c228bc33c8a93a3de3e4a4f0c2471f923c9c7d886790c162b1c3a18fca8ca31dfc3bb875f0ec64a54366860b0abe166c2c785851f263da433c82a113c22aec5578ac515162afc0b2879b022222da15dc5d90bae0aec11c8671257a0174032846d0886375215dc5d70efe1e2c3bb82b7057619441bf838317460cdc60c81bd010a22fc00880e90169194615b8fe1283a095c32880450076382a328c2b71fc2507412b8651284e2a4c33c82111f252a4e4f09387158d194671582b71fc20aec2ee878d0f160274a138651152538ae2ed85d7066e306400e82fa952750bc5498e2aa85f1e343c580590056053c09880ff285b05ac0834a939d0638e433c83651525509e1088f68a83b4e9ca0e4fe19fc20a8414a8ff49fc342b414b8fe0a83b27145178a31144e19e41c990aca74f02a4529896b05ae28a25f9c60117e52b3e3488acea70b0f1ca0e4935a76624d29bed213274d06ee2d281ba93c714d44f1536f8efe4dba98cc1f926310bbe2f682ee8d7b17f435e48af8f2a22ba2e7c24f0b9d4aee2b192ba8ed311ec3b4518d806a463242bc47f10ad370e0ee93848f9f0e343e748bfa76e22fa659c1dd1b852fe63038bf8986315946594bad806a30c25d3cba7175946ee2fa91baa54715949be5135819644d294ac59525454a3e23c9294a3ab15a4947413d827a4752627c135189d31963048c6489771bdc25d539787264e5a9c9c72d27254bf60ee92fca55b1614956542383ce4722430c1ef10c135ae2458d6a935b04244d653d589fa4f52249c0c5092545562d59154a843244c49c839311b5507e20b84011f05506647282c711d9504e0fc81f728170eaca04c3b302de0e12a02c60d23fd228626e88a0a6ff09549bf53fb8c6e09c29fcd2e9050d4f168bf8128a6eb00f49e253518dfe4d42457c53b115d160e2c19374866b1ba419a53df810e020c8bc53838b764d6c22d537589564daa9b6c79f0e314dae0b88558934f269c242847b1735269e4db8477134d2e7e0f0936c937b018c1f749a9935626a423d8487173d26a64d589a908f226f29a5c63b087126ae242848308ee26aa911c61b07e148763c687850b5a04fc29591f380be07628eac22b069146c68d88ec5060a3a828d8c31d060e3d326ead1b1081246c46ea84011ccd46c68d88dd51cc946c620a841b2181463e1fd840d21f1312e0778c4aa05318541104efb9df60c2c19190329df73c241868ec29bb33764186830b1df5376676083232051375620683fb1ce1374691591330475373e34f82f89b9316bc06281d89b8715942dc4c978a6a325a6cbc2e3064d35f634382650cc208f26b9c6670be135ae2bc842d269217140de81c10ab6356e3bf91769aa3028404a91569a6302ec240865908b52fe601c8bf8999b021c1464ccb8eee1dfc3ae4cc58f3e1c42661c1e511564c4c65dc5ab269532de8ab81509967059464d4ca783ba061a64dc1dd0311325e3cd9372914300d419188a0989336546908cca983b0c8c1878c48834b06942028c97034a0f742248c1c992f2b6c0d24c9181e203bc6714c8d8b5a16ac645c699098d3216454870a99071a6c60b4c7f8d361b5a625c035231e0812504d3c717c9281e5038a08987721444534c31862e08125fdc60b04b20852318c87d0c622b725f6c79b253d2cbe12d807c96532ca464d4a0f8ad6283a594c40503492bde1fd81a4945b176c10a478f89de138c6e744a389c6135c6da41a5834a2fb420e921c884304240e981c502a50b9e1d2876085cb03e409441a59afe06946b880e31afe06946b885a90b5e33c424e41a59afe069468f867d0ef211d43c58687191a0b9c17285e1033a34b462d85fb049e0a7456e8d6b08422f9418e8bfa88430f1c0f585ad0b5616bc57b8c970f1e2c6c5948b2f0402108425193828f1f0c141888c7f1ba228b20d2cd7f0cfa1de423a878b0d0e323417382e50bc216ac6968c5b049e1e3c5f28af7034a2b7464b8d7d1ad6150c5388b2f045a09748a48a2d05fe31fa3c7cd7f05ce32346968c5b0ef211d43c5868700b20b942f1878f03ae2fec185831718fe28b419b825d05ea0dbc1604bfb8cfa16a42d78b1b15f311dc5994805840e044e3f291f1022517960d0925e85cf0b942f28ca7100a35fc17348058b5a16ac346868f192e475463f42e785ce316c0f58c8d00b2329c2fb82e50bce17942f185e1033a2fec6188be5049e00f4662880515ba325c6b583c910fa18e465b8087005603ac07c8af918fd30c61738c5b194e0c8c01a85f7049e08143f1889718612fee2fb889d17f60c8c618cc8524392fee44e87dd191a17dc17285e30bae2f94127803d100a081401c8d3f029a28b438386c109924582402c30d063231fc516833722a10b9e64682e50bae096c95242e58ef21e1c6cb8c8d05ca31fc6488a2d05ce316c1978d2d194e1c4c309c31b28210b9e1728c7f192228b46cb8c8d05ce201418c8be5194e30c4a028d3e85cf0b9463f8c91145a365c3bc87870c2634fc1738be517f630c63bc87870c12141438c88148c270b9463f8c91145a09442fd8039040a1f9441980390bf60b9463f8cf5192e0f54266921c85cf0b9463f8cf5192e3244516803504a2) (q (ReplayFast.packedGroup 6 0x512e3838fa0a3bf125c8ef543983d217642eb91df28714a0e0f49282a8930dd404792e8a86f07940748d51286d511e3bb87850e2151161a88a8ea71b16449c65443839e455ca20c087057950fe0e0819f0caa0af2a1ec3df0a3d50ee51482cf15014c5e2c7875c9f633ec498b53d1817603629bdc40908b535462ee877f0f161ddc06193d126f63542a1cc0e9286f03143385317a62e2a7aa1ad3d1286719c4a18c0c524ed4f460619276a62f4f4498b48c78efe1ddc11288c726f7112c3ae53178c161e143bb871315424dec03b870722512bd6011808515e9231e15b877f0f161ddc3c283ab076605bc0cf9317118d2a1e5438ab30d6a2ac2a13c023016950762ca875ca7a34e9c5184d5187560ecc0cf8d5126e14e9e1af91eea62f08841c2520d95020b444b951b981520eca80ac25724193f8e3bb87850e313d9e1128c4e9c570b4c5294aa788fe2a9a564c97305b228a253dd24f0b79083606182bc800317640008ac90cf23ec41508297041a182c7a98f33010e095414582b704c6294a106cac900023ec414b82a10cf217643bf87770f0a1d7c389820d1ee23d4c79980870e0e09541458a7b056e098a106c7850eee1c4c14b82a10cf21834715820d1ece17742ec8b8916223a3c1a88fe71682021c66692d1027a4c5a7b3c7850eee1c4c1508679209a3a3e5c58b890d6a2c42715c6791c5609545294e2b852e0a8433c904d20823f4c5498fa7048e29f43a0840d2092112c8224ac9800217645648e2b0c12182c7be8f6f1ebe0a5412a8f3d010e0a2c15b826314a619f416b8f93082a25ac0718e109c572b243bb80010f0a1c4c7158f6f1ebe3e8414a82550e0e3cf452a8b8904c60adc5d24e2b8f0a1ddc389877f0ebe3a3c71593cb072e189c5c64f2d9ff60c54a084e8f8f0a1ddc38985dd0bb61dfc85f904b0e0e095452a820d16260c0c18d90151dc203e46ed82f7027a00ac0bb838305023a365c48ba585962bb2564c00115923d7c12a8a29153e09a433e8f93285e3e145d28609189b0fec7be4ba59ebe1ddc3c28fa10e264f42564c7850eee182c3898abb953e28c63138aa0945f2a144f0ca91071a2a8a314ca9f145218a4550473f8d761adc564422181fa0bda000c77f0eee000433e82210e7e27844e282a1081a3d8c30483d7089a1d7c7b88f6d0e822eec2708f6a93c3183412f89c50542103420d8e548e7f19f42ec85d70efe1ddc39f8f6f138a0a5479e8087051619bc15b8265081a3df4304844d08861d7c7d08f9f1f161d145d284531f0a1fb602d83f08e7f1dfc3bb860d0c16097c3af873f0e790886000822123de1fb415089c58cfa2a7a3f6c5d9138a1fb42268443284d271633e85d7145e091c12b8f231c0a2a4c95e8f33055e18dc640888b22ea21847b384430fdb10347b142218cfa08847b787ed052a3cf45498f2d048e4e9c4e9839514791fb67b78a2f048e095c4f08f2c844319f43bf87770c161d7c110873f9c562a7a174c68f01de0ba215dc10105ed0886306840d212500062ec82bb138a088451882a1052e00047998449010e3d8c145866f056e1fb41324001847e1834305825904be112c33c85d90be610fc39f80011caa425484890891fbe1d0431a80870c960a2c44582af22c64e7a000c6790bb217cc20a8e631cb2397c55d8e2509d618d4043864b0516222c44982af22c620cc000886c94630aec11089c50bb228c47b78449052a3df479e808705160adc6264a31889628c2715cb8b072e2c42518c60d04be1cf414a877f0eee182c3af85d9146243a48768fef0e8a021c666828b05722c543c6878b06120c848118ef106f2460a70bc66f2445088611089c498a3123c3384a31882a104474448f788be488a110cfb10efe1ddc22587630892088447b8f7d1462313613283fb285e3e12557c4c90db128c612e8aae91f710247c248f78bb6182c12f8449089623ec20a8e8d1d1e2a3419083091bf223dc71f48fba1d243b43a28a8d06420c24778902311ef0d648a847ed84460fec7b2473f9f5e105470b473da83a424a110c23f069a17cc3bf87770cae112c224843f0ec650c433c88fb11ee2b1c1108c4d18a23db47b18f670e821cf439f86351902222c44687ad082a381412e8f230c2a38ac43e4221847e1764305825904be2aec518861500a246e47f1808705160abc11087ed236a10546408635211146e630a82b10c6e08848dc8c80a863424c7b7825f283b105473049c5a83a2712a17c45f04452a4e2ec85d7152550762ec877f0eee112c21f876323de509c15082951e7a021c14582b71e5a091c9d3941ca84f1dfc3bb87631eda3dbc33c82971e66021c666828b056e3c8c12393a714fa274c2b592c514e1507652b839b13953f8e7f187411fcd4e1e02482109d1b3a3c3a28e8c9f973df4557c4151c2127862ec85d71c22016495e8c19056e27847a78f3d06ca2a424e2c77f0eee112c3b189c5155e47bc7e58679145e2b1c12387471e553f2e796824714512abe8f78f6f1e4619e41238a2e94633ed43a08fb8938b1dfc3bb844b0ec6176c2ec85d7155e27144f08a27866e33dc60c49c5953e18ac9d38a31144e0e4c4e24aaf9f622aba55dce630e82397a557d1ef1edd0aee15d8aaf1f960a8455d4fcb95763ec633c8a9e9c5718bc37184111102229c3854ac5a1b210547424abb9f26183412f90d7082a) (ReplayFast.packedGroup 6 0x431c20390e486db0ff420990fc85ab10247f8418d831a37fc0008ac92896184416a836d03fa2c421b6c001159206346ff944b0c220b54149829f053a274c0f28a75018617743c6878b01320294a4780a5013217743c6877f0f161ddc54988bf00b2456401581d9197605cc538836d14892a4e07484491bf50b563378293053e0b54a2181e5018617743c6878b013202945498219291d2a4e70f80e31fea2a4c7e44e1f8186175c07484491bf6387ca298fc107fa3f126fdc5d71526117c7178fef07fa3fc2308cdff0cde0a4c14f829d1fca2a4c7db82411bf629d44e986110efe1ddc3b190bb0ae229f2308c44b0c2242b26fdd44314a2272c856844b0efe1ddc3b190bb0ae2295a61ec1fb187a37ec1858e40a52f4a5c61843b18762156aa25c0a915910636000824f1451062e0c581ab031950fe01a913ea85f058c92ec11124b94b2619192c8a39b15c497e91cd03194b262788bf8959338ac5648a9e9f632e2c5c18b1113fe2d4479ac7990f9d3cc627b93e89c2f49bc8e982bc918f0fc406582bc88c750e40328e1681c3263c1a8898280030384463807b00023ec423188c701c23cc479a4f3785ae265a79ad42b04c60adc964942f1e6a3cda9c6c2d713413cd61fd84491e694b26a158263056e016433785d90bae51dc1f884011e6d3cc603d860d0c16096ca158f31007650fc337877729053cc69c6866f0bb21dfc3c28f31039e0ae4063834926c651d40d3843919964dac96483aa9e631e343c5938d007650fc914866f0bba17643bf82bd010e1954a3a802b034e10e407f855881c300047d88463118e4a1401d85dd0f1a1e2c7158dff01c6036c0708f31291a17645499477289618242068f34a8971ddc3c2871319be512c383947a9e6300ec2ee878d0f163d7c14b8f311526521aa47d38d22cd52361069487a71a021c8b3546992e225b46a8c47d12dd231e2318fb10002231c6a8542ba8560b5c165897e918f1e143bb82690c161c4c13385db0bb2175ca4388c70ce251a4247942aa8d317642eb867105ae123ca3454878f0a1ddc134860b0e26183413385d90bae50d4a43548b8cfa19e483854879baa0194911866f285651f616b9468a887292423e8a50a4d32e0c7c3c9ff17da2df26a8cfb11c5637fc06180010bba1e343c5928503ca03a4a3e938d03b20294a214cdf94aa0b545c444639aa2337c03d84629e8f0c3c7484e9b9f0e3a6c1878f4688c73544000846324d13cd679a8f7c9e6f3cdc14b8f8488c71e343c587770076053c0a3948308c60764a2ac08528a9520e24e844b0b8549a66a88cdf000249a47d85475a6c6069c227544fa3660d2a934c25d28925144a15938d0cde51243c6878b0eee00eca1f814703b2171c15c89a91e71337e6a88cdf01c63ec4715ce2b24d20b5c4b54cdfa89e00046a88fb11bfe030c33794490bb2038466f805928ee488ca0f544f9aa25124a288e2b1f61512612f91e69e6b0a5c79a4dffa8ea0b2c16a8a329aa3513c6a88fb11bfe09942ec85d72892117ca418c3f11f5520e2eb8265290651262ec85d7289250caa42c17b070937fe7d8948528ea513c061866f290a35447d880010bba1e343c58dff271a521c0f281d9008e510aa3ad47514a550e603282389bfb091c6fe4dff8bae2a4c6ff85d9287251dca44cb5f08ee2e0aa42d44f1aa23ec4a428000867b018419e5485a8a20b541658a3328fa5214a43c5d7289a0794a29548588925142a40ce0d048a3ca2a27cd51289e3ec2a3fcf9b052e3ceaa35c6791f35513ea27946b0bae51fc132845f290250aaa41c45f29030adc47d547fa89e38aaa3ec5d7152637fe22f88fb9bfe23ec14b84091e6d513ea3585d705aa0b5c4b5826508be513aa3dc2971e7d20264048810a883031ca204dff9c220a5c6ff5479987a384aa3bcf39056e30fa79ccf93052e3ce2a35d451285638aca24c66f04ca089c15b922311f60a5c79c841b1bfd31be35a8c6f0b7922be37488aea86f2e0c5af8b8903be02ec23f879b08b64d6c2de5143a28639a29c6c1c928920af25f0ce7907f639ba0afc15f17c10ec60bd817107614c5e1b882f89aa33544000860b0eee4c5c9c683b2a50f2dac5be856717153546a1b80011f621834a3591ef250e17642eb8c510c1a47bc6a89286a86f00047d8860d0c1651ac8f792870bb2175ca1b47d190161f42943d287093a19bca15d42b133d4a1e1af899f0cae0b245c48b8315d61e6c29f8dd5090a19bc9c483dd16be21bc05d9286a8eb0b1c5754e2b9c5649a44b854738afe12ac28354718cf24462a37c67921ad519e33e9466a62f1dfc3bb9316a8db19e488854538cde514aa35d3a700023ec416b94691aa22e963138ba49aa3182c6a854698c4e2682a33c6791e0d51963ca86b50e15518e3bb92829a2b004468a4fb19f622a7aa30c44901d1517e7ca83031e915176a228aa0989b31347c2545ba88a1c64550545986de333278fc30f1e3d51560ca80b4a8a7488c1f6801b0196487497483750579337e3c6878b041a051c0ec808f28aa08324bbccdf12ed0cf619e823aa8a319e433e8f92a89b5134a288e0707f23822a28c40708263dca7d8cfb128a2514aa2bc1470a55514e33c945288bf117c03283f0a8ab0dd497454539c2210747cd54518cf219f47c9942f1f0a10147cd544f8cf223ee47d8e10a89b38347bc83fd1f05))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1442a88130a3952ae1908f9ca9530c3c7a65491a91e2b042998ab6a91f14fc29b8ab495532aa429b853115612aa6554853d156d4e1655a85391551483623d80bb25d93fd60fb81f504193ce68ad852a8a3b147436f849f05c21a9a70fc6990db53136256920891d71d6c36c4857a5d6524a194c7850fda0fb41f892092742007490e84f7032604a2163cff51e71000600092eb000219941638329259e1d464ce82c915d10ca600082c7259e2a72169c53725d90b1e00086650ea20ca416982c68ff31fb4626432980024bac3a88329000219943bb878529221fe41648d3b13411fe63bb87851a762bb2163d2eb058d1d4619480010cca2a842c1948f0dc74bac4b945b587ba0f7c2da45838eee1e1469d432980024bac2c183290002199456682c9130516d69a78a988b072a14194c3290002199411f948f29560b1a1f0c35904d10ca6a558e1f0f36000433186650efe1ddc32b878529220f841648995017a14fc23b858313464a544cb86b70b6a1fe440688ad0dc60d341a8898f189e4b4410c82e1056609ac14a829304da0ca44c8811125862582371c6e30e161ba44c745b590ee211c2da924d261215844b0841f0b12266a371c35900ed160e1648995017a1e6c3c6877f0f16195c3c286b5072e160c1a68351131e04d4627813d04321b8c2af85710ac625844cd81e102e244c438fc0d103b11b8e2da886f10e21fd444f82b3052e1d422c1c6b50f361b8c2af85710ac6160c4b0899b13324dac24f89e28dc71ad43cd94a888bf07744b043e180021994a488e1f266a00043cd87030cc6176c2eb877f0eee195c3c283e10d064a54371834d28ba2a544b98c4f25a2077c29f845f10ae16f420f886f107e4b7c1ef8a99182a46cc08284c502f61b962c2855a8dc70f843bf87770002198c94a85f30f36195c3c28a9512e623ac54b80bd03be14fc35b86e487c31e6c38180010cc617cc32b8785241a0d34a2e8a9512e62a8c4758c4f25a204f405e81df0d6a14fc10c82e12446215c2de887310de1fd441f82b325be0f841ef8a99182a127c8d98363270a1c7c3718692a41b000433185f30f36195c3c28a9512e62a8c47580bd03be1ad429f86e590ae16f4439886f11521fd441f870b192e4b7c37486e30dca2a641ee8a8f182a0d6462792d1236608641b193850565387e00092eb0f36000433186650cae4cd429f8ae112fe02ec9c4886f107e116c2048e1e917722a490648b9917222ec45488470e16101496f51cf916606ac8e754aba5d60002534c6b70d6a29a2a54c76d0b6925d623b89748edb21cc43888a9113e1c2c3b69216a5a74b4c2db54758a5651d429254a781160a2aa52cc3f1fed528e86983fb21e551fe2ae81c70a593fd614f8ff49fef3fdca3f54a1817a4bb609792ec990b1ba464248bd8e9a22f40c3549f8d762c4a7facff505263e4aa4ec6b50d6628e26bec0e9018235f2976c3df0dda4bb27fbc293053e3fdaa4dd2010565526622f87ed04c9463e8c7840121913c9e12782471e4d525e306860b21d9160e2b8856d0ac625844cb8583133518463bb87850c2116262c492b4a92b1e6c2de5493a91e5244163c973058e25faa48c96b291f523c16982cd1501523e51482c9146552360a0834aa90f0e648e65483825e147292cc57125fa0e6492c5441a8824ba2908c55b2421496e92d85baa8f31224a3c547b844a098aa3cc47d12e93bee77d8f951d3a0c3c7a44c3d987a51e2a3bc05b08d94bb6976845aa8eb04ec26254639dda0fec77b545b9eca0fec7b14a8389062a0c33784791549514e8c790d8a887095c1278e0aa87700441f854338ab615540ba9220a42348d49044e9b8f3a16f26eccdd91d35483635b870aa28716342e14c51836e116a16ad21122850ae6a15920d153d06366ff943b153d00062ef818d057201ec2ef8001031a0b5462881fb04ca0a7c14982b7286550d601c83d49bf737ec74154338bae38bc204841b1fe2117c7fa543188f22d7298bc62715d90b562ef82b9031a01ec16a525182020762863c405218d459e3a3874321050b5654f916708ea177c16a4cb78bbe177465b4c518bb2459c2eb85df18a20ae28b3c5df22ce0ae28b9c17b02e6131216ac001031a0b5415c51678bb2175ca1a42d58bb2175c16a82af0ce243c6247943085ab07ec132823f0bb2175c8b38c510bae117c15b8679087e17cc16a8e7707f6112473642d5806244fc3ee917521e2218416a50f1881243c28b3c5d90bae50cc0fd82650cde089c91186791c8145760a08348a1fb120c4bc50f780720812720ce83081243da71fc98d08f62c6a6fcc4850f36387a327c6370c9e32ee445889522ea1f9c8b9913e85731ddc65d942b0cde37e42ee8001031a32ec720942b053a0a7c14980731c7e19bc3bb82b913523f260f385c69c8350ac149829f03f63f24149829f03f6390413282b7083638ba15cc03b0f1a1e2c8568ff5010e0ae441491669f93112413282b71f8b38bc20a8fee9c833fd415b82649bf7435c1fe90f699772a7c0c687770f0a48343378cbb1ece37e46fd4e3f8076021492893629c3f077c29f85bd188f457406c46198c32311a6fdc7770f0a522ca2d8a849bf312740f3948299770d7c5184a93890e11e44ba4a4582024c5a308c6d10e210fe66fc830b1c7d0636564946303190db61b68e891cee0fe4736436d86da) (ReplayFast.packedGroup 6 0xd9c36b93a1173e3fec98183b31461210619382cb05122e0c144832705962d0403d8b11108235f487886709afb04dc03d81e50efe1ddc3c2836724124e849b084f727aa1d72338c2af0f0a19c430d934e908301ec87887f785120c9c1658b8916ea14d432b924d16bd0d9e31e85e905122e24193800116d61b6c35b8ffb052e0a7c8f68f3e85130c9c3c286651afa1fdca609217294a313c1ac80010cbe19843c28135068e23fc170939b0cca0c9c331877f0eee195c144890312fe2b8457285f108f602ec373853707be0bb434d845b159a2b6442188410712215440e943d234606c4573836b0e462bbc2bd915507521d82144c785026a0d1c9cd832700020d9c14454a5a42e19943318657294a25fc56a8ae115ca11ec05d82d2a94b079c33187770cae0b244ca898f133202f429b92ed23a311d42e348c992762464490891d11ba24543ca86b30b4e1b9c8e847f7a74a35f21b3c65f0cc21e1496888ff05c20864331878d0efe1e2c32b82c9132a234405e88c905da260c4c8838904da0acc3fb881d23460d9c4cd816322aa25826bec65f0cca0c9c0008d7d29821d448f6853f29490a2632f86610cca0c9c00082c9134623444c185f1072e1ad434d82ed05120eac4c8826d1fcd35f60008d7d1015533614f8fe49afb1ddc000866503ca0d6403d849923da35f2a65c53f1a754cb60de932ca993142428886990dad531e1e883cb0a0d531647f850ca90b07dc0fc8923290a244aa60caed059226827fdc32700023feaa5dc2e3276a201c192476d8d6a1e6c3b648c58aca05944624ffb9ff60a4c8f68fa0851318f414454b78036032c974548f872e260a3e8c1630d6e04446cb87d10305514e8138ef706163e0aa22c0450ca93f4e7e982a1052a3f6a7e9cfd3052e412a518c29f12eb0a5c79948f58efe1ddc3af4651925a0b5c4674583925e0b5c4684327864e160c32848578f0a04f48d28141244623fc29645b588ee0f7ca2285bc864f2a8419387770b6a0cc60f383308b6b28c49758a310cc2198c000832728761e1432f88f50b6a195c54e8a990f3625d45408a9512e60f7c42b9445a6b64b7a4bac48512e950ee33086630f0a313409b94b10a5649549d5c01f07e1493605e847725d9473e09a83592975463e03d813506b2487a47ac53f291e313447a432795420c9c29e8a96864f473c1938a310936463c03d9277039e079c2da93ab00021ddc3c291ed1afa0d64968815101f24fa28e7c5b5064e28c43318657242e473c518918f064e1e1432b85b50cc62a5c54286b7242e49349cd92d10cc20fb400088ef152a2a644b9925507be11ec34d849521f149361ac91cea42f079c33086630eee1e149a785c3065350ec19451cf952a25cc23d8a81152a2a64a508a8ea31f0c9c51885b5274a524a89cd18f28a5202e03d94b6864f2a8454b853d064d1b8e0fa81f304c10c9e54e8a85064e28c454b86610cbe00043c286e3069a51149cd92d111de0b842f882ed0d36530c54886b7154627842b68723242e473c9a046e38ca228c454b832700021adc3cd8663152a202c54786e90e1622b443b86e310af077c23f85bc901723b4330865f11de17c43c2813506b20d1c34d82ed29865302328ca310b6a215a193ca31152e16d400094c5150a198432f877f0f0a0c9c1a6944525a24e6c09e88ef13b6313c2f88651227249740b18a90864f0c9c40589da990b0e1c3b1480b8d6e1e6c642924c864f198432f877f0f0a04d41ac834727360b844ed86b70f360444926887311de202c2f88651064d5316542879b0d6e531451489db249a531c642c873190a2a3aa63c6b70f36197c2da80010efe0444926887311da23bc40592550ca2093c19554c586aa28a2126c24d1c3528c65188a9ea987166c6654651870e0e2c3288a90a9830eac4f0904c8ca30bb41bf8651070152fe365877f0eee5072a5cc1cf01d122f62b988bc9a771e54a5c4a318b6a19cc0c687770f0a34ec51854bd8a7e2a72a5dc151260609a2a5cc1dd250552de8f68268a9671dfc3bb8599295f1b2c3ae54ad896210b42aa539b83ea07e41a253858c7a30fa941c3990ae21ad43b6c76d0b7147469da872307263c3e459874c9ae716948ea872110ba226a4bbc0bd251d23f63358d728a3b16f428e88728b6b16d43328a9e91e352c42f845b5946216d447894af0cd219b40008785295a1b241af939a91e316d43bb928311fa52bc2da8a310cda19bc3c28a970a620d7c478897695273c3c2668ef091fb16d43bb9283295e16d4518866d0cde195c3c28a9515263d9c1af8a8f11e223f44b94e9b8732276a55bc6791e292a0e8ab91d091fb02ec9768a9891e34d3c3f694228a3b22a428e86a926e516d62da8a9c90a3089c03345b5a95e19a433680010eee1e142da8ff510a214e429f853311fa52cc9c288f106be52dc90948fd956223f46268ab690a316d41578a83295e28c43c2866f152a3d9ca598a8f01522a644ed92d903ba21444378e9a8b6b52bc334866d00021ddc3c294ad0b6a14e429f8a9715420d7ca5bc6c90e2916d63378a950f3a1e144b9938910de20fc2da8d30a96b47b413254b3826e01ec1af921ea95b23b4a56413f8a52149409f83f0a9630f441e6852491ff07e41e886a50be123f647e88ff0be123d647988f50be152be3328a9f0c5628a2a56c8ef0be11476376812f0efe)) (q (ReplayFast.packedGroup 6 0x9ac155950d1f62535c747857126821c8464c8b7c9687526414494f329fa53fc0ef87bf0f3616f443a87c12a1250745a1950b2a2a01a406c80b915d554563c292d105121dfc13482ab054e5452a7ec5b1174a53f2a8ad2510d365452a8bc20b04d1545689791f90706376aa7fc6270f7d53ce3df85b1174a0a241a6835929325424a8594fd283b02cc24286e903be1ddc3cd877f0b7a21cc454870b0d521adc3138b43283a2daa5a1c1df168552663df8ba50c4e267a928c77f0eee0aac3af4b61871a2d425a1c79b2a224a0ca8647bf851202cc3df4af18f0a04f496880d124a200aa3dfc289174a489449b86630cc21dfc3c28b610d0611d421f8b4318e626840ef8af1140250cc1348bb100d201cc01d92d101b20bbca7387bf013e112c15691cb00560e1c61881010ab62dfaa19c77f0eee0aac984c44b0ec52ec6134826300e608f25a1cba516c20d644d08a01174a1ddc912866315e224cc1448683087e11d449b86610efe1e1404f80b10896455c3b182ab29324c242b78565168653fc9a785db252a50cc5d84b438cae1e145a18b6d16fe12ac296530985121ddc3bf876307460e1c0ef8785261253fc9a79295173d4c26a798b5296c32e949128b130cc61dfc32b933514022e3451892fd073204444378871107e472c6188dc316fe05745768b6116da4b7c984841f0aba12ac1ef8b76988f311c2dd42efa736027c05882eeaa2704142624843934225fc4ca899d133202f423b879b1085542ea858b4081c303844d0551193fe543e16889e4aa1b2e2c1688aeeaa170b4456a53838f324e0a457cb15161e22bc584550996220b4456655078b86541622585c6aa07540c4cc54fba9f62672a81cae505a22dd2a7dd4fb170553fe29c853316da50ec5bb54fda44a53f4a7f95018a7e2e0aa7fc2d10a7e2ba2a7ec53f133948964d09225171153ee1688ae8880738342018f82a9f303ec283439f8e8e0e7aa57c77f0eee52baa7bc69923e951fe3bf878528fd53d61ef90faa9e7058c96954f18f2a2e1a8ded1bd20c149463c6878b01fa4942a77c34704ba0d2aa76c9fd169e0e4c5c343f58c360fd2a75c679215953a6752830f1e9d539e99194b90c793a0e33e86791d05539634d82f6a9c7031423654e196222d441c589fea9bf0c3476354d38182019aa35c67920f92adea358ab70616534a879c4af0a5139ce879841b080239ca879ce7f081243caa36c67d28d953768718e8707fa43eaa6dd0e7061a407aa6cc411083a3952a6bcb8b073227faa6ad08f082a3972a69c679207118f631e828ea9a32da4a67c56916f5531673f841521a552e601182f8a96b15945ea54b38c360fb2805c307201552965c589ff07262d42a43d04d1d960c3c7fe547d80ca488aa2bc13d05dd3ce6a588f38a86f242449b86b512754ea60df94b8a7131a6ca6249f593ca4b7c4fa52ed960e4b7c5664ba581560a225cfcb9f0a6e2e924a6c537129a252c29e9365175128462998a10929b14dc4a6510381f2440a94bc53316ed47360ee91cca4ef2e1c5018bed1701477e153920323e9473e5878b0d17da27a2881d103273145563698cca96f30d445a28a3113e10b4e32b8b79239e0b4c8aa8afaa39f27944fa924d13e145561698d3b168938ae49d8e2b1255440e2f682f696872ddc5b092ed16853fee3c6877f0f161ddc7fd47f78f1a1dfc3c587770fed43c687583fb22053fee134826506b21fda5bccb7913f234ec5854ff18f36248448c88438dce210a676c69b23e9210e1ef845b108620fc42a886f19da50f2715c8dd1a7624226bec8bb167123ee3c6878b0ca3021404181d885131944144832711f619947154cdf808e02d24b6c96f08ee25b2628c10106e20bca5e5c05f07e123ee1448651292522ee37383df18a2147a420d2eb0319194614486510ce60c9c3138cde901712f42ac4651a5d60a241938a530c5a337a28ec8fb05260a7c7f884091c5d0d9e53b853314d90ca63f6945685a71e6c0ee851c85130c9c1b3947d0ca20c9c144836728561e147b38b891682267ca15866f16be02ec0f38657065211ec1698b748ca30c9c1b3947d0f0a0a24193836728563d9c33786510002195c5c48b8316822c444cf8b5f0f3614fc3748351286e4e241ef88731176202a194c7770f0a4d3c19485c286cf0d9c03d91df10812e962988b6c973f2ddc29e8b649083000403d81e506ce473c24b88408653186c19448418f1a1dfc3c5877723da03a413280c10fef48ac11e46718a7e14cc5e5436780f60a2419383670ce2030c93b87f717122c4c5c68649072e2102518c1dd290d21065c68b8501520ecc500844b0ae242ea3fbc28910820d9c29f87f690171e144978b6b16ea313490947f780020a24054880b069a189c5888b8b1a7627fa1b3c36700021fdc49b8aed1266030c03d927724261ddc3bf80a9296a112c04c80a5056e089c3b1802b259a0ea23fbc7f7051221063138b828fef000433880c323da01ec93b884108ea3fd43fb879b0efe1ddc29d853516ca24849d4921319961d7ca59855f0b020e1c4fc8b7103ba4a5a420c07b018649dc336866f0f0a52649a747f7800201ec8f68327296a0adc7fb467186ce0c9c1448ba515d50d9e03d81e50002473c144832705962e0c420807b21e20a2419382cb17162c441cb8e8f00022d0403d81e50fee04dc33885e90c7a) (q (ReplayFast.packedGroup 6 0x178c5e554e7a74226f40a954d980fa015402d8470a89731dc059944aa41b196490654d780b601f2532ca670c4e2992177c3a70ec906ae0d681ab05dd5356395899aa9a316543b2544f82824d448c98821289d52fe3bf87730d0152ee09a834aa937079c08ec7a70b8d045e08e8005022d526605980a90fd1522631a829f190143fe20490fea8670f34a19547d9396295c1c98a4293f715bc2b089fa94372f3c5ee856b143550ee53c856b13a138ae7158a50a873104482948a18c0a22828a1c1e722854b7e32e92de8b131cac2c44c4d8dee31328aec6ff22b920863119438897704ec25d4645874a208222ac5a708a914562d185148c3b47ec32244638c3a118aa19c61b0be150c63cd85b89e5709241288f2a9f5b3eb41218f5ca83b3edc1218f6ea183104420290c0a82b023c1bc810102f94fde206908ea75f016c911537b9162499c27384cd1e213ece7d982431ed54cd65b489f70aca2d9a976c0591d5d219e433882e812302442a9817ca58b3ee41218f70a52b22542e5528396e614dc5c25277848e3eaa8efc61d046d1fce31c87f310c13f5631a86371fa94766836841b1c99473ea6c94d4a24713ac1ea4bb98c5a18ac5dc4ffb81024fda786c4d109c644823d9c4e909c2133c786405380a61eca7f8c1f703e60ab26fec257049e37f27d8c2cf12013b467668ed709b23b42757c61d047125464a884f109b641e24a8d05d09ba41524a3c68d0d85250e4a189470a6225424a1c5370a7a250a747c1dd25a538ae5c182cf15d135f69d4932d01d237245e5436786ce14dc29f8a6a994f329c72a840d1cb5329e20d8415211531be8ab8158988b311487290ed099e437a622cc45099a13948914c45a252136488e4ba58d4a544a5bcc7850c3604fca594b639e1a13647774b5d82ca15946534957a912120ca1848df91be15944ab4b458dd20cca5a1c1050a192cf613a816f07420e0a59cc0fb0d4d2bc697e91d925e929ee35a86b716dd27d6104807904d10aee1c182bb06fd23c662688f091f71e6c63748b98f3614d453d8c96904754341cc951085df0bbc19a4817876a1ba41a882e30ee2205c41181b1866a06c41b548af8b021d7242bc6b30a7615b49a047f58a5a24823e7c9a30732260a31ec96107262642177cc4510210acea85898e827b04f40598288827b1fd49678ba50fea198c31e835918e61e1409e87cf056624ac42b81bd05124b44330877f0d0610fc17782ab04d205243f6934f013e1124225802b0ab6041428489fd16ba2dcca688b9f29e90bbe14487f5056624ac31e878506b204f43e78c7325a20bbca73925504160ab242bc13506b223ec578463d8fea1a0c24a863c90873abc1588eb68fa30e2c1c68a028c7b1fd4341843f08ea1ddc33182b305121dfc5c2892b124e210c59f8b0f0dd20d4431e83870896215c1d189fd169e076c3e88b69297e4a5492a4857870e2c3c3bf865729e20eb496289fd16ba2ba45c3885716f518f63bb87f50d061dfc98482b305121fd45878b85167e0d4437486830cc6195ca78863d03f627f45ae8b870b4e0e6435a88af29762d3a457c2b3170e27f414482a71932477c5bd856b089642f231ed4f1161e2cfc1a886e90d0610fc23a86630efe195c15680870c7a112c96289fd16ba2ba45c38b7b0732215e35a88b90e4215ac3a64843974a0acc4ce457d8afa4ad23facba50eee0acca7d81e72a0d1f3e02280791ff51efe18e8f088e1750545b542df8e0a41ca169d06d0e0e444a159c28901661efc29f82891686198c16f9335056631cc0ef86610cbe1efc3cd86570f0a16f443a87c10e1603640348269108608241058683013e112416987cf28ae215c7f892548f9f077c3cd85bd10de20fc43988550cc6195c3e7835116f227c46be8111167a50ec59d47cf8cc6195c20492ec8edb2c541a88b4485a7077c3cd85bd10de20fc33186610cbe16c432b87851c5617c4a2b82d328761b64457876d0d6a105482e470b8cc602ec05c8ae085670b7c5a187bf051202cc29f8359069a077c331879b0efe1ddc32b85bd10e621bc43a88a9107e1f04159868308961d74354870b0dd22ce405d845b08120362159c1df0f3616f443a87c110de20fc3fa8359069a198c330865f0b62195c71587cf0172036403482b303e6082c2f882d328761db44579283081227d2457c8af15f51db69bd8b6285670d343e7879b0b621dfc32b8683087e112c1328219056609ac1568387075a4b148e792770eda4a0c2b189fa8f9f1e6c4f28aef25062b3216fcb43266a0b7a194cecb1ffa0c2c7a942df8f7e14fc14480b305be31cc5a186610cbe1efc5d282890f0a0ca4105868328661e6c7d880e125a225844688983134617c43e782ed1321210e5a1828928661a0a194c2df04c62d0c331826928fa00ec1448ba50b6231cc32b8785013e3ce442142df96864cd43df853f051202cc1ac834d16861efc5d282891f621a0c194943305bd0ca633186610f0a0ca47474fb188be1e6c4d189612506260a747c6630b62195c42142df8f36117c2de886f107e1fd443988130cc619cc148823f0cae099410c898312fe0b7c4ca898f0ff602f422c93af22ea526a5a1c2890166526424294fd2932077ca7987bf0f3616c414486570f0a16f4a7f886f10ea1fd43e0950916860d444ff8aeb2a1602e462780d9043201a415982692a2a) (ReplayFast.packedGroup 6 0x2ebcaa78c4d08d2553c33385a30b420fdc375895312aa11d447e8471039e10bc6ad43f787ee3732375c4690cce168c23285a1175e553c62684690cce1ccc2d085a312a6255447e86ea8e67373423a8609089d1bae2d0866708d2168c23a952122ed199eaa78dcd08ea10b49a286eb07a21a6425583e50cce4d1c39995508ccf373433394332a6d553eaa7846508d216842d28ba90b462efc6e68475085a4d1427c844eaa9f11a42d285a108ca2ea42d1857f177d11a623a8fc888cb11d423285bf08d2163c23244699b9a132423487030db147460bd8737070111a6234846588ca16942d08b7288d335ac23285a30b4a11d4aa7446588d211948e885a30b42548606289b7090e462c5e751d188ca07048e8454f8efa1484aa9446988ca07542cf8dcd08d254540e781c9099211d421692ad08d60f341f295210de61e4429487330a9e5546a19844eaa43132436c8dcc88d311940e7878508d214aa1fbc60907ed50ce3049161002e17c2479c66b07ca11c2232cdcd08ca23cc3c2943328eb1a6490454338f0a199c2648dcd28ea54dc3049161002e50ca479c4c91b9a167c23a917708e223cc1f29537079e18248b080172a95119623a84652aa923cea8a86990d2a07442944465920a373423a84650d321e14a5886670cd623cc2f849059b9a1824a9b44658f0a554429484650ab923ce33786630b4235ac4ac8905090e235405582cb11e506fe0df85c0896f178c2f383e51af110c60ba802a827f1cbc09f85f10862155209fc4b70dee04fa6bcc8fd08d611c421a81cf1ab754842f843f79ab6354c1fb8d789ab70ffc2058d3c8abb071c0e78d5b0ab955562169176aaa70724233855caaa3149c29281cf0f0a11c2aa7d49b178148560f39214aa9b162ca92554b885e17c2aa4c1e51af91bae235846d0efe1baa9a2c5550aae1dfc9a252dd82f64b72aa0c5850aa925162bf8944a8ff51fc235472f8e5e1ccc2f849478c0a13543a2831f128d54fe3d086849b9b105c2068d532a7e3734aa0840d1aa619dc2fb87412a7a110c6c65547808a02d26e0c4eb1b8155163d385be8c730c7c5fc442b8b4e168c04086390855550e15793c2aa83105c6e3553f889a3702a9ec635084a45a43254865884a21942ba55098f4a5422a9dc467179554e631b92aaa46b13dc91a45758b4616842ba5537881a105c6a95535811200aaa99c087005515d63a08574aa63020ca97c08922ed10962d385a30c6a1092a96c251175954ae2d185a501e21292432c00710c94c8607d802a9b9b105c6e642ef8b360bba260c551098a130437b934ea57b01bc90f44298c6a10a28b7c04d22dd147e990851e8fe74a942eb92bc83df07bc3f94b2f807e016459755298d8e1b3447e5527877a1bd43c8552380ca548aa92c1e70b8154763798712a26744cc11e4fe9aa3a0c8c1868ebe9c4f3fa42048e26aa47188c1f84dd9880a3762a90c6fb0a55547e1e884af24d9547674c830f1e895466a8c82beaa371a7c17a493192624bd29dfc605277d527e359949e8d3b1a8434e8790aa33031c1464687892a1a1aa8ac6970d2a1e42a89c60b0db952b639794ac9a1b1cb41c247498e42159c3a44d099a1a34240ec55118de21bbc2f85075a0ea41fc26c9056a89f1bfca27550b86ba230aa84c6f30e2153fe1af8262a9e71bd47b34f478f3a3d1a21bc43708e5539e3cf875c9e8f077c24485bc9e5f3d1c79754c78d8e3312a4cc6f30a55514e2eb85db027e51d4262801d07e14ba69748a52a897489429e870b8e16265aa1ec3ed296638fe30f879094d329a471f541384be47da9d5c35105654e3624585c0a5df54244c152e994660b444b55287a6760b0c33794b2a29b1e9c2e1416d8246047c1df926d03b205b49784d759aea2c4a79bd3b3005649b402c82c29c7f2c4c53386bb14fd35d631686271479322e0fa82c4803f005c00f807c930b38fc243847913092146039885096eb14446458508952b0e345a442058a7a159c8934113806a044c10249438bc61b6a2c9c3cf0796113a2c1c699097d15f654b914d1611078e54b8f3716d5057ea2580b301520274057859118ee078c2d485c30b82164c3ba87730ef61e9c2458449087e15f40af83cd11d2250c2eb85e30b0632a402d9209005612bc36a94fd152a2a6431386b70a7a4a1c8934a9995424e345c44a9596da189c5b54583879a027405788e922ae539c2c1805f25e1250e1e6809d015e23a48ab87ed1796160a474c5e72755057e3ba934f0ef61e4c0af894311d2177c01385ef098e1b5c16a8507173d23a605980a9013a02bc8ab81530b06047c936942b11d1250e2ee85ed0dae0b54a6389428b070274a4c815282bf1dd49a7877b0ee61e4c05980a9013a057c05980a911d202cc054809d015e2a540e394f32826160c8ab4a95816602a404e949926e2055412e92e9285525f63738537287923a6474897d01762a524bec97b0c4e25f2474ca99153e2a5454d8aa31542169437383df0a6e196494787211aea4bba0afc7750eee4d3c03981c9039e03447b393b311d2053412e825f03520afc1c383ab06de53f40af8a99153e2dd4550415f8eea4d3c0af899f133226845bac537156d057e16b8b7502be2d7c1ef853728a553f654294f596220b5c4c148e982aa068408f812525e21b642ee85ed23da0bdc89b858311d153ce8ce81a8a9e3)))) (q (q (ReplayFast.packedGroup 6 0x9bc196800908923674327c2990c020904158867b0c9d18e6137832d0a9a5014695454d8a9a0e1c3c1877b0c721d8a2a6c26f065a11342a68c2d070e0eec0e181cb1b7e06a40c087eb93d21f444f9454d84de0cb4025854d18d22fac1dd83bd26a633943f58dcb0612153463483870f061dec6df87610e8a2c141b28ce1197d1fae137832d0a9a4ca4634454d84de0cb42a6826f065a1fac282860907760ef49a98ce5060a1e0c3bd81c30396157c2e188030fe21d1c6e24803870e1e0c3bd87628fe3157c36e8b25166a1a642b0855916611fae6e583bb077a4d4c67283050f061dec3f586391b7d1fae1c3855f0e8a1d8458a463984de1134196454d889a36fa137c26f1b890e7e27e912c84df0eec1de86391b9609bc3e48ce484df18e46e5800903a207540e181cb100632fc13787f10fd60e7c634860b008a368c695854d05fa0854684825f18020ac49cf454d9b462f9c695439f84de45d43ee8803197e17fc01c8299101e081a137c803197e18e46e5839f18d2182c40b863700120a6c1b282b104dd0e7e4018cbf0bfe0f4c0fd80390532035c40782070fc620942a6817f0342068c6958dbf06ca0e7a2a6c803197e0a642ff8039101e081c3f091b507a607ec06b86391b96303c14c873b0d1634ac1b28747159e48046df8db31b1615349ea480f87a607ec06b8803197e0a6401c85ff07760c1469581a1075a2f8c39d9539227d200e401803919c231a2401cb011a560efc1dd93fd1b1618d40048ce1188231a41488305194236fc1208bf30cf6112c6ce468b87760eb231cc63909b236cc2788c2d01f613ac6df84c927d118e63458cbf18822c0467082911a5618e4634468b90061a2c4078db2900730b41e9807f18163392345cc7d19ca1a3c31b85ff078600240f683bb102631a430a868b0baa20ac40183d522e234ac1558c92901f204c63485ff0012127c407885d07aa0ac48be91751116214a42ec82f236a214e31b82971112205e8ff8d2a90270eec1de829917f20c8c1868c2d26a63392407c1d10f1214a42eb841518020fec64e8d76900f0b8c7fe47df8b5a4c2a3e2d13716251a1e3d4868689371ea424d86848f871a3407887de8f7b05d425985568e9b00f4990454b8b764c7c2a5474b9822307463c47338bae178c36e412d871a04b2375c6f50e311b564a88ed08d2b527451f46938bf6080233ac78525da0d22333d08b0802421a319c1fb1fd240941858ef28c3b07dc64545c1a326454a1e2d351104245721b5c3bf0f5219943c843698f4a0d6c38c43358dea0d1a199d2550d010cb603f8cd5065a0f146ae83bb0f1a1dec1de83bf0d0219e456f8ad705c62b42196c009065a0a9c62982411602346403f8cd5060a0a446ae860104021f848da83bf07764ff46a0863517e6194c33d87471a8a112c6ab432d9882357465783c5052e0efc5404193807a4f140c9919c864b0c9478a90e509b64472192ca9309ce134486f42038cba5282029c1ed00a506e68da8cda836f1b3c66241b18d1a129a0b3c175020d04b61a882e30dd21c8c3ca86b50362201c45388b31b2e0c94a32874d0e9600d427185f5025a207c9cb836b06d206d40b386370532205c33a811504061f120d5cc390fc904b635a87230f2a0b8c1a881b111661d2c3a6855f0dd2229c2fa88071b2e51942718325021206ac3de832d0e06204c19983350dbe090c30a81b7025606e409688170cae19d4319853f0b8218740f5803516d22e0c4948b730d021dd49049361093e2dec349856b10fa1f0c08a461d83ce54942e1815308ea1ea4034807b01b2267a2e0ca5106c2167e0f3815483570d4417181aa8363203c40d81b08af7208406795228abb2174429454f8da21b242f8413f877e19b43c8411d827e373423a9537023a15e42ae86090b8216fc0de87a70a9e06fe34c84f90da904766e695370c1204fc0df85a70b46169423a8b970af613fc2c781e70b8e04743ba94750da915ee23a9525027d15763d1857b0b7d153e2ac87730b7d10c60bc8430896f00eca9a413faa6e24149f085a1037e169c482893f127a16945cc85a31736373427f84ab07b204fc30e86fb038e4d8221ac1e102a50fde99b874c837f241423a83f7037e10d46e693490eae15fc36e446988ea55320dfc1bf0b4616845bd41bf8b4616945b883f70f4611a438184350eea373423a89050daa54dc27c84ff037e14a2234c43507ee11d425b854f08d112de1fb84b7086a1ddc2d185a108ea25544a98bd10f4a2f3c4828487136e0314479954b22ed153e1a684b70eea04dc0f3952502aa48d4904446987ee12dc21a87751b9a11d4234949b2a4a1e8c90484f5120a1b5225bc5a30b4a16845df87a7178111a61fb8dcd0b4616845e8870f082e342a232c58b03d307a42e04435886a168c2d28b7107ee373434c8775241110d66e6869907ee1ddc3b98475085a11acaa9917687ef373423a846508d2553c1fb86990d2a12dc21a855d0a5110d62d185a1086912de1fb954f08d211942d185a1085a10d66268bae87ef241423a954f0cce12dc1fb846908ca167c2d08945086912de1e883cf079a51fa21ac8fd096e35e439785f1086a45dc0ea854f0f21199e1fb846908ca37342d185a1175e13fca9b43f7aa9e11a423285a30b42199c4aa8baf12a61bac1fb83e5189a2414aa543f78b4611942d084690cce) (q (ReplayFast.packedGroup 6 0x23bc05988dd0ffa24ec3a4857110e2472c0c493b10d5d1ff640d83cf07a21cec3fe8565268d1ff623f81df017616dc43a87c101b201ac44f82db0b961ff444648578052191c495864d11a2009400c8291016a215c49f893a90af44ac492881b2402246423f81df01760f2c1e887990ac61c846238069276224dc44f82a1223a4d0442b81a10d52143c48e489f87960f3488083fd21d11d2697e938f2445193632680292762166c49d8647125623440ef9201123211fc2c38925271e21c444f87210f32165c48e89370d66215c3a480b3054223ba326c55f2402246446880290c8e24ac23f81df11ba112c326931d0f2624eca0785baa51f52c4490481b87a214fc29989370f9b2a4c490474f8abe4bf42db893b0a72165448e46af922a4b744928909286e4cfa323c7a925c5164e24a85928bdb079c9c545dd82221aec45e4029a6562344976892f05ae23bc9008919017602cc014893b0f4607be9c98915228623749008919125e24740b183b50b4e0f341e88909071604440c187cd107e1edc947812b0a4e2482014c92f11a20b5c47780b311ba4cac014844b25da480448c82af079e0f4439d879703de245496e92cb124a24240e081650ad61c841cc83f7286e1aec9c5891c83df1cec46e892f11a217b42ee83c107960f440f7891d0a0e4c8436b41ef8726058c39183b50f2e196424080bb0b4e15cc0c4874f07ee1f3432381ee805324bc900891909020f2c1e7844f0b22163c2c5802911b907be40d883f11021abc97a92b11a62185c0f74029923a24ec2f680290bba24249f486dd26854cae49788d124022464240892b03be4cac46e934927fa24ec97e940f90e2472c99bc571079e0f4499b53fd925e1e74900891909020f2c1e7844f0abe16142ca8925123a059445b935b822224229a4d20109394d1e60f8924a68b04ac3fa53378312245496e892512120e64618532f87322422995c92f26530b5c05988eea643079c8a6530b8de652c2976c1db02be237296cc3cf07a21cacaa052018cde480291ac9150e424b744925223924a44ac46e476987be4b642998768a4030f341e780cf08e547f60a6871689b3446c87184d9224d47a61e683d1235b04dc293517d8f421d8c3bf8680a2e3198c235512b82e247ea862c409218944761e583cd2122426c1fe8e5ea1e7234447782c912054156246846a8ecf033c3b35029863e3d32659c457236604048c248a98bae178c199487382c607743cd8535196621cc43788711152206c8e591a3030e0c0418793729e1f1c848ea87950d66216c7874ffd9e3240f4187912a9fd30d749954f51a2a647027a3c1e126e1356e246952294cf299c53b853d14c5299e29f853914cd05060a08eef1ab53c868398f95062242ba777d5231b9b12343414d5b8282356c9318dbe8e734cec8e08ca88af71e9493c41419ab637341df8d7f00b605048e08ec919520fc491181c90382073c06185d70bc2178c30f82bf2522005401e857b04ea0be44828d2b1e4204fc7778a930e223d1c39c93610db93d1e39581b709893c8677787a7093a26a477d870f02a93bbe1b081548af7016c6ad8ec901862b220a0c05b1b664cec8a98d5b2a464a2c231857b1afe0f340a04ee19dc23dbc19190be9da33b4418f88169da33b4475383091d253b4618383211ea1372e9fb90a8828305046e591929d93470491182c29b9b479c95285d70fda0a9c9454dcb877e079403a81d901fe023c79b4dc58a7e2c8a6dfc05b1b651ce68f48739193a1a84549469d8d3a13126adc05b1ab636ce01d807c9b3b187c37f8c9c9b2f434c88984f11e05362e0ee856524b5356e6ad882125d602ac6ab4d5b81c6356a6bcc7a70e222f9c38c4d778c3e1bcc64e4b3184aa2cc2213c451084d356e6ad87a50d0a357633193ae8c673fa43194d5b815606326abcd5703191c7e328871e9aaf2b241448ace9a5734ac5884d458d321b726a0cf171d420c347624d2b93060b6451b4aa792f62a9c55f4d198bb2503a52dca5b08fe29d2685c10523251fbe66d87ef10c13396257850899c31bcc8794cd58bf617e42fa8f7c998b1b1c36685f0997f19f4a374caf8e0e3e72649d3df26c5322e217917698d331a452a4c7d83c205b40aa4c6997120b644d04c53a2a60b0a61cd32f18723b642728ee29873139c2749094985b0b645254c2787322d5260ec67d29d530463b9838298174154267905c98033bcc2708eee97f30a94a244beb97d63c542728f1c97d7139c278912880170a5c005427183ee016c1e6803b2a65002e15886372052002c1384be784be4ef25f1cae3059e2daa5e7cae3059a265a479c5e911e5226644c8aeb059a267a5e0d1ad1f55084e12d82129663093c1238f20960b1c147b04b018cca04f256fc08705592b5e3ba8c2695a346cc8d24acf81860b0a549c13712ab1bcc2944953817614cc947935b1e8d11561dc845525bd25461a98afa928b077ca4a493f8f4249e2494c3270d01241637f948c8c6718cc7bf48f384f223022c6c58d0f46170a2e0c5c124dd217622e952290a7182436e4825861a0c7c1918ebc902f205c185831d202d205e77183051d91204e85e84f12121203e37a950a8ca70a6c32987ef240106260b183930311200e2ec85e90db918e631c8a568fe319e4892463985b2268a2a6d1fd0dad09be6e2863918d215346958b01197e) (ReplayFast.packedGroup 6 0x42620c4c5a50b4612a20c3c607178506161fd8f828257438c1fd90fa821f0c7c18e8f1681db4014186907e817b46642aa40298dea0da2012d48104820932010c607227d006678b84db223d003e00780ab11de00a44818019001e1264165892e8033006449583cd001e0f3ca71891908ee00a448180bd0cba206c2d0802112760ee41e583d125b20094054892511ba15940ee85b710de20fc3db845b08b204ac1ef89210a5a1b8437989370f3618b444088e70a8e01ec73e83fd21a10096010893b25b224940078165035900660078021252624ea007c029227a2344010893b003200940c3859b08d22474339844b016a06241488919004224ec2c7892b03de161449285a30b3623740b281db0abe161c014890301720ee446583c107960f343a7886f10e221d441f87b723961f0422d8459030a03641f1842301da043c034800f252a37ea0c3c469123a008449d85870052240c46880b907720f2c1e683cf07a2061c2c9844f124a24ac23a848d0b46077c2b0891908aa206c46e85b702ca4b4c4378387107e1edc987845b02560f7c3fa4469804224ec3d088d107960f3c2ca81870b26113c492892b08ea077c40d845511ba05942b292d3070e1d8c39689150716242222ac02908a907be23a848908fe24bc0c489188043008446e802903de115605990f283df00840d6c0a911b906261e683cf22e100862dc802912060ee428d893703121e542c38597125606b422a889b103a4bdc477802103b602ac4684021835a146c49b87950b72161c0148903077206242cb892b08aa226c40e939705c21dc40b185bb079e0f443eb812b03de2484097891108d224942bc85550efa4b441a58359004111a601489030772146c49b81890f2a16e42c38597125611543b881ad02c616ec3eb846903de2484442882706c605fc39d83cd0ad6152428a88c90a32162c87d44698b2e24ac0f78921035a0e4c28d8937079a0f3c6b5848b124a11ac2b58f0f0eee0cc448e44558b46169c4928d6b123106b60d691e9124106b622a81ad0922146c49b87950b0e00a448183b90b7206241e883cf122a4b7449285a3110621544be4455892216e41e883cf122a4b74492856b02ca146c49b8795031200a448183b90b0e168c44288270a924abc42387710b2e24ac2dd87d703de24846b9845508d224720f7c12b03dd12461e780291206165c49583cd12321244245892f29c60b4446845b9879e0f4439192348b2f161c28d89370f2a0624014890307720f3c1e885a103ba15c440d85b910de21dc44293b52469161e0148903079a0f3c32b865b0cba24bc82a89188a3716ec2c3892b0f3215c42cb89250e42206c0b2930b124207742d0802912060ee42dc88c510de04bc42d89110a921bd4a85851b004222041b4865b125d16ee0148903079a0f3c05c80bd11a2246424794e28b2f165c2c3892b079a0f3c1e892dd0afe15548fd877f039211cc48c8915072615c40bf873b079a0f3c48483ad1e6a426c22990a28b2f161c49581dd0f320f3c1e8891d0b2e4b7448a816307261c8c2ee89088b2f24742c3892b07a224943e6857103ba1e6429791d5263e16e22c3c02912060f341e7849b125e4c2c49085ed123a165c492858723aa234442f8497108a538c4bb89188b2f15e48fd81bd2299161e014913a89371254a4d4491879a0f3c331849108d500a64849201123200a449584770b0e16ec46e83d1079e165c96e892502ca24ec390802912561e641cc81dd0bba24742b5925b267e04243549244805300a424d80ab0bd5126e332849a8bd700a42c385bb076623bc1e788dd12760e649008919079a19222cbc587005216ec46e893b0732480448c80250bd60f341e783ad0c8e165c477828d253a19264978649213a429422984972159191e01485870b76245449d88dd2402246401285eb12563cd423e892f253a02ac14645bb80524a4c2cb88ef0b0e237449581dd07960f3c2dd891d0b2a061c227892508ea15940b286468b7724ac2c388dd0ade165c01483cb079e16ec227858711ba161449281650ade23bc0ee9201123211dc323c81b25a60e5448445bb92560f2c1e680e30896206ca6e4597815600a22c3c0a900510fde412881683df0f341e88526830f0f3c1e88c1e82d34b5497e402987a20f3c014877f02d21554492818711ba2344332892f05ae23bc3bb8587125607bc49d856b0e421e5c0b281db079624241cc85dd07ee2474354850683df23740ed86650eee480448c80bb03dd161e1e883cf0aaa24940b281db125e480448c84810f3a15942dd88712396161c64d8c851275161e497879d0aca076c9008919090205942dd887123964cbc6e1418780521994497932911a105a60148665125e234416b88ef0efe1e1490089190176169c1e683d10abe061c49581df23ca21bc43d885b0c8e23742c38597167a249448e8915076a05a444793450fad191e0148665125e23442af8785030e24ac8f288712396077c323893b0b0a1654492891d02ca4d6c0c2464791a2157c0148665125e1e140c3892b23ca21c48e581df266d061e2bc89250b1e24ec390859111ba05942c5891d25da157c497932f030e4754947418787960f44431885b0faa22cc0c3920b0212499a0c4c3cd07a21ba43738911182a2482014c0290ce623449008919055e0f3c1e886471256077c23f864d10ae))) (q (ReplayFast.packedGroup 6 0x149a1a2c9ed0ad62cb200fc7a90661005e48385df03e607d400f8933119e0b2448786e9102e1f5c00b8663068a4854493434583be121429f88fb261a24e2164c1f903ea0d64929410d86463aea085c1f303ea099200bc017119e11ec48b4053981e45a46474017802e0d1424d88cf0216249c46d81df0b4211f405c824d070e0ee44668917122619742dd86e1124624e448381650aca4bf43cc871d00a64aea085c2c9119d014e9c1933f10de152c6c5863511021ae435888d108460434085861700a5126e1a2801711b6249c0b188cf102e245c24d81691271126e24d81df08fa09341c382af0f42241c357813d12661a143cd925d0a7e112c21f83d1253e246c48f92b312451abe0f981f529fd0b2623e82c911d90d1600b824d08fa07cc0fa86af119e126c48b88ed124e169c32e83a1074e244c49c89070e461e641a2890f025a53fc499434588fa0ee40fc81f5120a0d1448f89330a6a1b9c9198944802f205c95c80168bbf126c467401782be005a24dc47d059a239200bc9070bbe17bc00b849b0dad007e13281f303ea53fc00f401783f207cc00b84951df5005e3d48027002e0cc40944c0b86322c4a5e1c8d502a52cf603191f28127024c320828a95a707840d44a839ee20c3c7a149e3819a00aa4bec46f2a45152e0b281dd0a9525de2408d508def14949a886f705ed213e427889284072b345838afb04062c2a4bad39d088a4b724adc7850eee1c4a4acc61b1c7d15762ae8514801f003c63e494f801e3312454c00f1151252e007933c91e7003c479474d801e1d322a7c00f0a9d12de00784b68e5f003c3974333801e0cca218c00f086125060078f36927b003c98a493b801e54420b6c00f02d924de00792e0926b003ca94492f801e31ba496c00f264523f600788fc9257003c6614925801e4c4a490c00f1269247600793989233003c9be4915801e4bc2488c00f26c9243600791ae9217003c9094909801e4642481c00f26312406007933091df003c96d48e7801e48fa45ac00f1169237600792549183003c46048d9801e478a3ddc00f0f751c9e007872691af003c8ac48d5801e455a469c00f22b500ae007802a8be3003c2f847fd801e0efc9ef8a8326c515263a085ca8927177c2f786d703e607d46fe835d121e08fc23e82cd02821ff4467874f09264e9448f89170a92249a468c1f903e607d41918f1e90af215c29f8533129d215e4ad85371295165e2ed8856899f1384267407180e2165a1e0c4d30781232e1c38ed0915f1cac457485181962142413c5ef104d152629985488feb0a643fa402180720082372c72b0dc923262fd952c917704cc95e47f384b61fca1b5c5a906d522ce37794c6916315fca56411d823a30a244fc11d1a8d226e08e8da4911f0474630488d823a36a2442c11d1b0d220e08e8d9890f704746d74877823a35ba439c11d1b3d218e00782af08fa49b242fc1df188d215e2f19388908b14dc45d48278df2515a412c1f922050f4629983d090371e6492c47f58c0232ea0ddc3b703751f563cd89e28ee313a4786464ba516385a136c5ff0c9509360fb81f30faa11f4126877104da1fd240bc47d119e0b4449640c5818a45da3eac24d1fe223b41c48906849b07e40fb824d1eee244a1a1c35906851dc67f888ec8d5f11f416488ce849b07dc12686af03e607d43ea824d0d5e07cc0fb87710feb53347994771856211f2126c9390d5e0a440fc81f707361dc412688da8e3b1c74390872329091abe3fa86af18e60d7c40b434583f207d41ad8344902f241c49c847d0bde177c0fa81f712661b5c35a8fb905623f9a357c8ed102e23b449c86af11b60e644834817816650823fec92d08fa0abc7d847f583e607dc156941908f91f567d18f2305323eda23ec90103ea07dc106847c8e9f04dca4c461d9d4a0c047a7447d920218743a7847d0faa127223ec47d11ca24040fa81f723ba24b4639835f0c4e24ca3ebc34d18e51f560fa81f723b911f648081f503ee477423e47cd9a1a0ea223ec9010c3a3fd43e687d508fa235c23f89408fab07cc0fa8f268f9b24047fa874f12b20b6446a447d8e9e240430e87cd08fa23523e6c74f12021874244848112791ede7a48f5906023a7223ec47d11a51dc647689390722244a30ec0cf0cde18723a7c901276607d40fb82bd03821ddc3a785c28abb1574447474f92024ecc0fa81f7057a07043bb95048e9325d47b746e183f207dc1d18f768307058c0c146af83f207dc1d0824c8b7705ec2dd42dd852e0b7233acd9d1185196e33286748033499c458937b0031195e020807c8c9b236448685651215133e27284cf21b9192627084df099643822b4c5690ae615bc5e9464787262c522f5c5331f6517760ee81db133916ee0fc81f70e6e0e122dcc89925d116d65b58c2d132d16661fd84091ca9165e11394d28b27003c36486d126f9161e204904e8a931974926454787f6391228ac6ed0a29146e0f3858f229914663bf87608a2b1284a4144db8f523f22254ce6b07f639d224cc7a3228512463d0847796021a02234c5990a1d116e1c5856510e511662ca844e88ab3a44758830d1d710f8e03d925687a319742da43cf88961a0a1e6cc0b09ca133483c43cb838e05521e0c0390c0e2b4c8cb43698c0e43da1a2c6f5068909360b7837c848317e433c87ee83df1034a5141ad87f6) (q (ReplayFast.packedGroup 6 0x1ba2356c1bb02362f942828adb0ba61054208847f88fe300a2e9cadb0b5a16bc6aa8d3f083a32a45fb45a9829a09922c1c563139d06c6214800d036114562d685ab19de32d46dc44a3863e0a8c10087e30fc2225c8da86c30ba622221b4d43525ce0da2250cc790abe1e2c3c087790b5216ac2d7844918c61d7433f8c7513521d0433b80a9283506ee67881fd0946160ca0b8b290946160c0dd82470b5216bc24e80ab0152038c1328a2b053e128460441bb8abe16a42d7844f1a4206ec4d4867d015602a49e9851518ea0a4c66345838abe1e043bc85a90b5633c4224875d0a8a318c6d5829f0cf21d045638bdd17ae02cc2b28a228a8b11240eb85a9038a16bc4d4867d01d202ac0548d7f27a614542008d808a2b1de43c0855f0eba16a42d5829f0e824fcc2af87810ef21d7463a86790e82288a251c6b118f2128c6b38cf10b5216bc2248db11bbe26a433e829f015602a49e944a3849e046c2649435106a1f9c010829f1bbd128620a8d60873b259c4b1856312c907f60e981fd04be344a0fec11b0abe16b42d589ad03fa182c8fb8215002a2dd21adc6270c562752125c5f9006e0f520fec55f135a046c8fb851083774c046a4411b823606940dd835b0432074c0e28153135a09920ddc1d3038a343c125411b873a046c0dd81fd119a2b6c23fcd7f1af50e760d282470ef21e1c38c835f06b5087e10f8368823707f408d85a90b5630920ddc1d3038a0e740a993db03750d6e0fe811b0b5216ac1ad439da34e06ea125c219190e092c5f4435b939a298c2b28a6083fb06ec1ad860903fa135c504435b83fa134c2658d5483fb06ec66081fd1a9e137c6da41fd8376330430481fd278e30aa0fec1bb1982128a0ddc1bb0abe1e043bc875c8377046c0dd88d1141906ee2d485ab0ad206ec2b08567143d06ee2d585a90ad228642b68a12823706ec1ce811b1b2a0d6c2af878b0f021de43ae8d910d021d0433c8bba82370e741ad81bb0e9602bc250829102fe348456e84430bb217a48af922d08fe07f408d80f1197a0a646dc41fd8abe02bc250829115ba17648af839d0ef21e043ae843f06b602a463187d703f9046e01b8607286a20d43e5811b0646312414c8dde88ff359c6a78d6118ae1d04450439d83761d2c660839d09ae13b46c484431a9d0e7666080a9094216bc0fe88cf073a0a7c61b843f1b56265c23f8b58873b0e746d181bb18ba10fc2218c63081a315a0fec5a916d106ee0dd85150a8a07f446745458b0606ec28a855f073a1e043bc85ab0d5a151459085630eba2c92356c1bb0a2a107c356871d119d1ab60dd85150b561ab42a18b668d5b157c1ce91ff033a4a1411f85f30ef21e043ae9405037614541e3874b015212846de8db91a9e1d0431a919b12922c944da882d10661f643d686ad05ae18ba2c1c1bb0a2a107c2af839d0f021de42d485ab16462ebc2a181fd0a8a36f461b875d0e822eda2a2c5ad0b5612fc9ab85828a2b1d2c1ce84d706b633046d18c6686b71e3c3a541fd8376107c1ce8cc11b461c720ddc5a90b5606ec0fe856d0ace2dea0fec74b0376138c26b84a1073a16a41ad8b87070e074c2d485ad0f0e16ac1d28b4f16f62dcc5878317061607f48d18a51103e215428a8b3f06b20d1c65a8d0686b706ec05485ab0ac2266c2b085ab0b5e2d6c23f85610e96135c27784a10b5a16ac586831703fa2dc452787d516fe0d7c46d41bb919e1d2c05484a10b52150c2a28b690b5a16bc5b28b591612265c1918317061607f40ef80bb08fe06ec52588b916762db41ad88db9a2e330468348d18b522da42d5856316cd1d2e3a58be4919f16ac5b348cd8b5216b429f884b8a6e2ea2250c4a10b5202cc54e474b83420e72250c4a1073a16ac2b6856117020e9c54d44a18b5612840598aaa894312843a580b315651d2e1ce83a7152d12862d4856301662ab21cec5ab01661d2c250839d0e46205e559856315551c8e2b6856115790e763a584a1073a15b42b08c04873b07342af81c503521d2c46684a1174e0e74391856316dd1c8e2d58bb3072e2c821ceccb90b5616bc6948d25089210fc68e8d231a6a134c2a1884b171e2ecc1ce874119a634e407c91490db20d746b683df1a3d128646680b30b5216ac46784a1102e3494224843f1a3a1c8c69144a18b5216b42d58ab51572128455648178e96233c40b85a9072e23442b38b2291a316a42d58b2c919f23343a5855f038a07340d48cb9016616a46948d9b11b6112421f8d4f186e1d1c5618bb7054613ac63393051b7923363a5855f038a07340d48cb9016602a42d487d7119a34a446d88d1155a233c5db48db8b5216ac55c8bd3072e2cb2468c5a90b5e159c5d0847b13812336054874b0fae16a42d685ab0b5e23345cd93ff173123363a580a90fae16a4466847b1361233e1cb8b22919b1f5c40b85a90b5616bc2b389a6902f16a42d685ab17922f4c2508bb68faf16bc3eb85610ac62e5423f89b48faf16ac2d787d708fe2e723ebc9af0ada26ea3a5c55f0f021de43b147238a86134c5d7471d98ba150c63345838b5a16ac65c8cf50b061d2a37bc01b00f91ba6673830b18d91b862d685ab0a862d1a35cc34516691ac62fb85fb18f11abe3c293b08d0b165436792468c2f53a419194de8bbf20849a845bb8552067c32a454b81920334488449b8c1a4c0a211c6f70276) (ReplayFast.packedGroup 6 0x3da43f68b1b88023d9258cca6105223dbc14b8f33187e178415c8683091a11243f6945a95f30a541508f3c95ef10547024add829e051c3284adb829e2b1e0a380a0957b3da455ac41b1c092aae24683ec94c30a7c14e8a611556038c559ce61089210548494aab94c20a7c149829d05223f9461f85e10892424c14882b9082a398424684490fda424c1fd909c94c30a7c14e8291155629840499385187e42b406285e10836100473087ed21392aae1488a838d060ae2530c29f05260a747f24a59866e4f0a515c485161d288e18d8f7080531e949078029084208f2506c93d0141282607c802a93df0154a3b49eb8c1213e46a249cf9eae10147ad49b5815602a42e449b18cf244524d7c017134e02d24d6d111053e3e3a4d3c8d522c926661a88b3e93135174542496d886215624b3d34f2921259615f82b892c71cbc2aa4959862e0c6c7ce45d58baa31ea4a4c1810e8e27ba4a2c131020d24e630093c09267489429b9502924f0c5c18d8f9492471d1c3a29118923f0b3456645498c0a00d465545138a26150c21444a5a37e1522214c007109210a400684a49237234c293490d921a2c4a48bc3231db5244e19190b88c6318c417b490f921e11e457c490f9636120c58c487f8c7e10e2329c6370ca520e61a28b148bab4aa465a41b18bfa18d41e385430d1a21fc2ea8839109a06c2486c53f0a6e2c9a345c0a70eba1a2a483cd4106460c2c81d490192020c5c17f8ec292033b3c1859002886710cc2ab48fb86160c5c80248ed82ee1c560b9802a8ddf1c5437782f691cb14cc58548db92da11ec2428a5891b34304a5142058e061cec36c8b23165a527c10248d18e0626244c3898b0ac6527c29d9126919f070497248cd877a04d405048bfa8120dfa375c7a70dd522861df813703c205b440c815100f224f2444c1e5018602821fbc3f715063a5a42ac28102ee4be48bc45c38f46163c2e1483383ce20b609b8154903f218c16247fd80c2017405047e9820a1a9460b47e5854e34423ecc44921591f5e356818f01411f5628193e88f5b1eb43ea8f1109d63baa3eac4d309aa3bca3d6cb631e351e461af81568f1f1804100478b948228da08cc11916791e1e08c89588f030464a8d477982321ff238fc1190e3d1a7608c869c8e9704647a3400f8232003a09fc119027d064e08c81928e5304646e7416d823205b2328c1190ca11c7608c95148dd30464a1e46e1823244ca361c11925211ac608c95268d5b04649e2469f82324672344c1191ba118c608c869e8ba704649b845af8232243207fc11901fd16b608c89008b5704649834545823248a228ac1190fd1128608c87288843046491543c3823222fa1e0c11911b10da608c919e865f04648c141fd82321a220ecc11922fd029e08c8790814304640ec40958232028404a88d5014e07841df80c303b23d1c49e82272881075e1668998838b046459e83f0823316bc2d681c51952075c08c83d315b635ea0ebc411023304648f0844d0ba5074e2448a58839b14cc5d541c5999204648f0841d08222fdc223841717fd06ee1538c3f0bb247b20d2c2a723dd067627f93da8237099c8fb41198376074c0e28ca303ae06ec3c381d3039a069410c8349023217ec0f5819d023613242d68be50a0a50348a48cfd1a0e333c1e1943507821a4441586311a01075e0dd878703a607340d2821906920464121811b03ae2f943588505229210843848b1305fe104466c41d783761e1c0e981cd034a08641a48119048617ec08d84c9175a0c5c9e087e501d647c46468c910d361ab20e6c1fd039a046408d855f0b5a16ac197831905fe075c679432f823207f412881cd0f0e06ec3bc87130bf6046c26483692822359a0fec1cd023217ec0dd811b099233f468b8039286a20d43f381fd199e093c9f741fd8236157c2d685ab03af32d428341cd823207ec0e681bb1a2e1e2c3bc84491a0a19fc2a241cd839a2f9408d81fd1afe04642fd84c904a20c5c464918d27821f8c0788897065e1c1c36287410a2907360fe8d7f0f0e06ec3bc87130232492c589878703761de43898d632496073418c832e839b06ec0eb81d3038a073467f8d071a12110c3708d0083fb1e1c0dd87790e2604640fe8bef181a0c64a084119823226b40e281bb03a60552197cd83089210046d841198232315c250811b0376074c0e2850502a904660fe8119006e0cbc361411983fa0464361cbe91afe0fec62d411995ee0cbc4d685f9023613241ea88350f960f4c0dd855f04321b0c2878cf5247635fc08c83fb19b904660dd811b099203bc08c8301061e345a361c1bb0f0e074c1a4832f0bf2046c26483d5106a1f2c1e981fd0d86060438e86e901de04641fd830117de35fc67f471d935a046c2af85ad0b5632d428446e99b46334a361c11501d603bc0788c8d29ca338a0fec06903f91ac60dd8d26868b0d142b8856313d51ab662180eb05ee3242303c299181d11fe05480b30571108608d84c91aaa339c30382ff06d107f69ec81bb837608640d241bb83fa1084636842103fa06ec6bf840518b506ee0fe84210376046c0e981c50d5a11fc62b46ad83fa1084636841317d111fe282815288431ab4358847f082e10142108d7f089235c223fc47f0892368223fc41b080211fa358c6ad034a090c0fe81090bf6046c264855f0a12174c67a83690822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebe1ba8195075d282e5da8bbd0ae2282a5caca250ada28725c7c4f109de438a5c0c4e709d2138c87549ad8f0e0fc23bcc779082a0fec6f647799bd6102477246fd8dfa1be42f84619855e11f41df828106ea235405042d78862156a163c2af08fa19b4334854f288d025616b8619012a0abc23e8093052200ec4d68263044e2e040d3819f26420b1c7f187788c7f18fc0534b81855e11f4049829119260004485895b0d8e0eca4d6c35f05ad26ae78a829f1d410b5e14882890c320254157847d012600ec64993df1282067c00e89ad04c6057c3bc82c785ae033c15a89ab093a0b1a4d6c61905220a2404a8c93153209748e0815f05ae12744d4853f13591866134835f0c32099404a82af08fa0efc049829105124f7c5c0819503422dd415a881926762f0c0238b4697030efc0498291016a0ea40238b75168e0ad41ba881926751866134835f05220254049819f038206f413283bf070e0a2454c91790b76186402394f507660ea40f3836f168e548c95682d70a7e2adc7c342d785ae2e0a04ac07b01292dee185900896eb4a2ca91851c968f513414f836c964f2fac8724a618bb2333204ac09504d20a444bac35f051123fe386870f014d025604992a727be0abc23e8291012a0ea41ba80a516e9221e157847d056a0a043fc4707830a3de2333ce0d082a3de216bc2d71339154e0838862852b0dd41d4409381260a4414a91ee854312341f8429581260a448f68d110bb200042a98c3f0cce3f4c44388a1052a530438390bf052e3f9a14ac29505423cb2450d3b10571221e148809323da17642a98c3f22de228444388ff081a038c7f048a1852a0a847f7840d082a3f840718e2e8ccf0a4404991ed0bb2154c61f916f04be23fc14a82a11f89154e4508291012647b400093df16f6175c8b7897504b6470416187ed0aa6199a4bac29116f6024c8f6800127be011405a916f0bae22844ba83bf049a099c47f8599044e0ad45a383f292eb096412f91c105862f2c2cc48a18522024c8f6800127be2dec2eb916f05422284341848d12ea298412d855305852986133952306d925d612c825f170122861508291012601148f6800127be2dec05a85d71a2245bc5c788a104b625048e082c302d61fb459385530b36298489c8975062a2c42450c29116f6024c8f6800127be011405a8b8f0bae45bc126826706da089ca9183f3019e22825c7c291012647b400085d722de096412f91c117030b0c5e5836c96f70a4404991ed00024f7c2ec8045049a2b3c9538227199a00ac0b98b75877e23544444b73838607540744b7181d207546be4b63811603425afd0410822411a55ecabd0e0e1c2485c4b5b8ef61e3434048ff91fe10544434b59882210148434b3f97e20cb2333c667081a0fec84b4b1b882a38b258cce2707f610547144af995f22c6472d4af995f22c66200841b1cad16662cc8b3f210d2be62049096957b4134382904694c3416c206907092eb0b5ca4789a291ff398414b8e24910f3f7c14b90928e93021405a441392b64ec214ec79f0ebd0a4e0b980a081270a4404982930e92021c14e8887082623fc15084491ec6470457b83fb0aa63d949d782c28aa707245b8936288270a4414e8749110e112404382930126093415a82b712ea3d8c5ac8e050826154a4bac2a111ff0a4c14e84491efa10442a94887853a0a4c0718449110e0a8457b8f62910f0a7422480e305263f2a14ec749010e024c1488975110e23fc8e0829d26c6057c4bec6831351114e00e8940853b024c47f91c1110e25d414980c305864ebc58d8293052223fc04980c305860004931866d0e92021c443945123821dfc14e93af12ea0a845af8f8508a63e2a47fc09312ea0a4c4be82a1081a100447f497d881a10047be897d1f0925d61498f6905423e4a443c293110d23fe7b1897d1ec9221e58c82a115791f660e481c1035119063be87730e25154e1498f9b05423daa14ec64108720a742a9864124320a7447f83808e930a4c57c87488c33021c530925e8987249c74e429d810e190490c897508710a4e14f829d01260abc148824f0bf6130c8e08fb70c2a0a4c06182c305121c0c30c9163110e18bc5ad867d0fb2424a30cd39f0c3239849d7909c8527024c26191c1053a0a7c1498fe5010e0a445b1844921260fec20a909d1cc24ebc1389363058605ac5b8c44b164d2d8e8568417216d130e14e829f05263f9404982b5056e130c5ad909308922d6c84990ad08024274a91844322ed2d6e2068415215a038c730497d888625f25acc03b00b24d8c0f0877889870a7c14e82931fca024c15a8087077e093414884c30892424c1fd8415213a3984032933b00764d8c5a3c93d167929860438515033201842d744c3853e0a741498fe501260ad4043824d052242b4200841b213a3984a918a6109852cfe20a8e56967b078440c4b29a09a0c8c76542f185e217c248bc917215d2c9e01d81c110c62c8608f81a894c300ec9b187f991aa1d2a214c4291115024e53080930ff20a8459084491f952c8653087f90542024c58cce1108363e4a3fcca61012638143fc8449082a3d8a3fcca61157a024e5308b19052a0a8479e8291187e17849c280930ff2038c0628f930fda10047c247f9852230fc2f082b90d06123422487f8963329841488f6f052e3ccc61f85e1270a024c58c80e3018a) (ReplayFast.packedGroup 6 0x1e9438887890f4a1c44a84877d0dd11e2e3c58951162526be1cd838f16a9249e1ca8397140522fe1af82688f27371458944c38986249c18c8f088ea30dbc17a85e91999179632185f08b77023c146451d8086055a232cb811e350a4e50089e906a227c2130c2b704c10a26a0d85710ac6285210bc49708c9039668591a4812b1df445f409391aa0a4a000c001012a0a44a498001012a4bac6ff400180020254049829115a21e4c01d868316b601cc10b80e51fee2d1c3a840e5802e021c2dd88d501c9085e148809300022b443c9803b04be085c20982890bca027428e45e58bca26ba072c48d01c91d463c98ad1012a0a441448750968f0d7c014c26300b200a23a8d4c10a7e1a1c3a8402984c6317c3c4802895a3000404a829100f60ae245fc6430df91e4e03d80008cc31df432142978de208f2072d4550e3d000614880e50f26005c34180010f421a0414486610cbe253c143c44b19950006072809305222b4414387a50d0200048ff428795a203943418793012a0a44a49828704ce45bc45f8d5b052d22fe1488b46850f1e4c04a80e505220a2434094930ee62b443418093075645bc5ba88bf052e12341ac828696eb0a445688b4781260254573cc3f0bb247fa568c0950f260a4407294930d060994246952308922d1a414d1a526751e4e97580e48a3b1a043d083b288c72b448c943e182320fca1e1c02301a10dd638e86db0bae1c02165c7fd04690a1e143915f002200546b483f0850f175c2ed8cf707e10576008801b264a457a072c093050e501404982871b4601141e1809528560a448af800101ca05740de81c7265a065423a83a92526112c396817b248e1a2c3c9879f19d60b2c746950108c50b2e0498387059620a45748d8b15cd0396148809307860a1c6d18095285601141f0915f0bb230fc14b85d701ca0dd21f0c77b07761e0c5fe40e581ca123c0e24375850e0254a1580450522457c2ec8c3f052e175c5b99548850f0254a158dff04ca0f8410c8009012a024c14893c30a3a021c61f82870bc20dd40f286e087870a4404a83c3012526ae41b90de9333501c17b482985962792231c093070e49a474643c388fe0eca106cca5038208321d7c0e501ba0282106d4a70bc21b8204ac095075e118c1068665253a07fc6d9420d812a118c1d782af08fa024c1488ac9254e08343bb877f00020a241e1890b116620a2231c463075e47741d7928b012a0a44a91899888c70ebc04a829115924a9c106846313332dd48f58296906b1bf4053482987560bb445f47df877e0afc8bc805d07611f2e02e823a83ff006c0ff46858d0a06da39ccf611e820c3c74a47379222054a211c11907dd0ebe21192790f421a0c3328095077e024c1488087075e1f2c39c87368f97038c41487c780761b0a39bc2910126108c043866525d6179439b92c105851ce69b38449250a1a0c0498291091a2d1c1f883ef2a461784a2c89048e6f02542118093250a1a0c2249153168d18667af8b7b1da9108e1488095159202a4049842305220ea2229c79f0d61108e0f280c3014a18621d8c421047507760ee81db12dd0dde19f80a6853f20dc211420589da1eb205bc7ad09e2492204ac095127e025405b91dd044a08a4946805d039e4a7433282af08fa0a441028c9f001e324a102c095016e4a348ee805d018e0abc23e809305220ecc48a88cf04b22dd205bc095127e02da0ffc01108a506163ef86fb0be102de39b80950cca0abc23e8093052202dc01f825b04be252c8c38023003a07040e783b3122a055208bc999170904566fc885f0ac62dfa05bc737012a199411f82af08fa024c14883b307560dbc140837500e601e40f088d5122a221c4a0861929fe03ac08380b72a3e1ce4264817f0d0e1a0c2248117022a061414f90c721c906164ba8f78822b061414f81ff043a20d43e581151e2a101477c418592ea061208bccd5121a26ac08b81130f8e3de4418824a816f0a4404983ab07661cdc03c888729fe1b640f08619016e01cc14082af08fa24541bb836f173a01a404a8665034e1a1c3418449087e0ec410289078c661044468cd41120e52a47ce42058db22c5458982051bf223425d0c4171ee925d620884051ee51cde04a893f0e6e0254157847d01260a4493c83b3075607841408375226a24540ab809305220ecc157847d012a49e40f09135122a096495f91868e6f025449f826501260a441d983ab110e024c14880af07650256148809517422eac5d482af08fa024c39b82670452089c5d68bb722f21dfc000895b121625d434d940a976f233c06382af08fa24525d6c291051245e40e080c7012601148ff81a1196d0a5e58c829706d92eae01f825b057e00048af4ba9852202545d0809307661cdc133822912ea4a9c8bc80c72a8d25d6157847d051219a44a7895a8e6f0a4404a8ba104b225d415f4735a59a0e1439a85f0897f4b341c28737097d2e9e1df878723a52e8604a809305222e9c5d08ba9174e0a4404a82af08fa024c1d582811756099c01f807311aa003a5d5c28117522e9c04a82af08fa096c113891502ad2ea65d381e105220254157847d01262fe412c835f05120b0c0e780cb02da054a5d3cba70522511404a4ba7812a024c14880c3173a2e841d481e5008a18625d0c3a514c329848ff4b9d81260a448dc4b9b81fe48825ccc4492751)) (q (ReplayFast.packedGroup 6 0xc430084a5227d334e21087fc937b548c4de4c2399a6400a28ac04b0d590b061608157034233c2160c15705821c5c28a921f026233c42e48c2299e314540f2824d080f02642034a6b883a399228ac51515910b0628a8a6b15921454a148b851176487c09a82c11aad29ae28a8cf1159114560ab8b8525d61454946949294bf297c535853114c5297e299853914bd33c60fb8157243e010c04388d48a2b07dc02180871882235428a4b85838249c21a9c3530a7214f45c24bd397a62a124ded15d07da26f430f834899c319bc6704cef8de60fca675d4c5083610347344ce7a5d634541504ce39c1a10247c14ce1819e0b12362d2ff0be11afe28685110afe32d21bcc37902f9173636285cd0d7d337618f904491f723ec7694cd99fae41c414c8f5899a741cc1868f58936f15ac4db4ccf8de6317a664c10107052ca65948f52998f23f4235451d8ad215b428e4b5394022d4c1c98b8c984f309c58440ef81de03c481a4cc399863bb24f6c30b2019115622a89ed06160c8c7e84cc39ef20c2c80f4cbba06e3c4c1858f9899734e7465d446588ca2e0259ac41727ed28667cd8f15061640e2465c8cb14312cb6807830b1db51efe18f87be922f245c7b44acfa3660fda4bac243040123e67bd90eb061a4082465c023198602821fbc8cb07ed0fd633783f48b8b11342e245518a22154428642cf80020b3a470d2eb031a0c9c567473582e61cd2425c19f032a028204ac78501291eb62eb927a859f11f447082cf11f1081607e884a816f02dc3d684ef04091c1e4ba870696071e9c3d186d893db3cbc79f4931965a2cd44f68b0302ca24c49394c91997228da646cc911919331664991bc99870d2c0bb845699834aa48d94cbda9ca1a6c501c10101fa280c17a45518aa2131a65dd36b075932e658882cf15991c4e3cf8712996f1a6c36e4ad18a9e253c2ce463fa54a182c38b463b8c7618fa51ecad111a125a64b48a3d091228ea25cc4b912a921fe43f934b0d6132ae6548c9d0cd60312652c6cf0e2d0e6e1cd8b1499471b341e04b4381f22d0a649c4050822413a648c62d191f31bc5c44c8d98de294a41ac3bd1069321e7a8936898db31b44ff4c85a4420062640c379284a0bea5f1cbe3149531f602d88f698f71df43b9871092c71e143bf86a711f9134e269911e896312c44b1435b86b6288431689d294b7095493b497784aa47120e9d46914b651a44bb81d298f3242c1614c75a0860fec8204c73a6ce2482637c62b0c4e2952636c9cb059e2792633d3b700b24e8c06182c098c71bf449b4c61a1723b7427790b497df2084311864a95a3132456842898b620a222c9cc490b250906000824082db07840b647b580021ed2493c92717dd2e3e2748b8e95cf0aac573475185521d42530c2a914c1083615a820c8c0f1804303494ba766252a494c001125123ce2ec88f28b2f17a42cb4c5d8002320248ccc491231230662488c085b7000416d4a2d809228b21b9c6a306e510ce153944482f305e42194855818e2152444c3bf1111316e240929890a304cc4284c5782763382624cff5002d311e1b785db054a1764a5c828c884308642104c378b4a4d323e1c4dd0f851fbe2ff87ee8983040c260492d83f224b2193c001064d300618e831f1dad0bc60b982f088cb137c2324b81986e2e046004c438136269a61fceb709e23fe261bd0e321ce13bc7764c2d9d560c2c7d2464f8c9e43922f2d2eb002e17921a9cb3b06a62db2045c08b011e1a7a232c4e508c9193e7bc8fbf21a6193c7f64bcf979e292a615c4c3275930a610f90d28def004c37b4be58d362f925c3cc29170d300e60183990a7e2e321a3c3472736235a516ca2d1bb5081626b820521c130a6587839913f9309e5b7839913ed24de9cd8936976b0a946a542f1849a0bc41c1484b8202028216ec84b17690146028861505b930961238fa6969f27f4587838b169d30568d88edd1ed60c2c8084c0d9bb22342604d44706c1301651d8a7907322742178c27d05e20e02323c64715fd1f463e88c26980714fc5004bff91a614a25fec2a72406544a2f2c8dd0bc922a6047828e816f492405b92610f59073629c853f03991286379936c81cf31cc3d08b5b26ba22a420984a1129d037e07380df014106160c280a697f32fbc5424bf78f4a22a25f8c91d10312fbe74d8aa297d31e843b14be58d32041a5eed44d0ef20c742cc4bd780021e944944bd386aa2a821b9c37305e91ff63fe8238975b0e4c5484ac1975a14e429e8ac096f7100473c42519cba106c854424984a23d4c1248f2284a309445bd4bcb89e2137484644c581fe13125ddc17312491f363e683b2976f45545db4237843208dc210c00908412edea5788dc975b2ac429f8aac975326f45d44bab8f0e0f825d4c82127220fb25cec67f23124d2a2efc5df12092dfe2b38ab8812700ec049802a96f7090c7d34b758862155a4e6d38113992d1e49389e8871f0e3c4f44ad1a4ca0062520c38302e618c41bf4a19877a235c01580a102020d2a50ac56f0ada275a46cd2830a7e4a5a0f7c8d9082e07bc20090c2897b12f48c24a03877602823c5ca410f1527c6126894f0ebd158602186ac8a3b158450c44199c82100420d8e76880f147449743ff87fe3e047c784071c15100e46a802b03b205521ffc40308320ffc70449af935e27cc1c88a0292a3) (q (ReplayFast.packedGroup 6 0x6c23ebc0430fad128e2fe84a293bf0edc61b456784aa309225fc79f13e1040e08184be8a3b281c28e85668ad72b0c55c856b13bd1ec63d88a1d144a158c50b4979954e51e44bc848115490e261ca838913e5276654689d90ae22a221cdcbf907362d1a1cbc389072e2d523d8c7b10ae215945ec4cc985ee332417a439b87362fe26e8c32712c9337617b82f50202486a1c7caff071e2a12600c863121645e249bd36704621e1449b4b2985a22642511cb291ba230045118e9698030c541898ea696532ca46008f6106423a525f0c77517c1291e0ef8982871b3374790831506323da216fc38d148e0e2c4eb42d385a61c2416f46b38d6631a266ecf2119ba3d6222fc1df08bd374618b831106323b8a6e7cb130d8b1b14a4342f185ee0bc417a481f8f0a207a6e4c6471b8b2af45894b4d82ca058c5a6491380921ab2087c913021e52ac7504dc3882e0942595c345165536f632390aa9b733b7c7b68323217936d68558db11415244e76e89131ed536ce8bb846d0cd60fca352c6a5020a26926d2cda509de1354780465780b2195a6d8d0a90e0a42ba69ac1e7040926ce8a987671a6903362378821019926964f188fd22ed11e64d98479134936be77d841b187936ae26884e921652e2e8a0802a8c7318e45c54da99b4a442c26e8f048abb2bfc5868afb0aba2c2a6d2cf09221a135c88b4da19e26449c26e911a9b3f152c8bb4d9d81f2348a11ac2b50469366e96683ac9b3343fc74542b7844e0ada490c22712413656a91846f1ac53066490823c96b30dc41d641ad96b206b48474c17802a305c2f18c189aab13bc6aa4a13a1360fec848415b942617e40ad421fa122087c7b64b3393c611c24c6ced9064642524c5c98b131a1214599498b890e120c4c54d9187760bca6c5c27717bd30a66148f8e9b1300ac4f1952e8c37186c64e4d8793c612dc23644239b92108a6c1c647239d35be46393c29753433c1fd90ee958b24145d445078a0e35bc26347eb958a10343f54d81aa1a268a463d28b118d35fe94380cb019e0fba6bec8c1259a2f7a6bdc22702d9356e77484151be1231e6ad95230bae231a6b9ce6f061a38ca6b6cd6d0aa51a8e17986a3070535c602f80d09adf53e4288453ba9f6489429d870a965b2cb418e83051d85285650a89cc9ad335a485c8f17060e40ea6b6c8c1096a2f7a25dc8c109762f7e43182bc856f0adc49047b18f622f7a5cac227005529de12382571c41275653f8a770ae22752505ca0b172a15bc2b98bde9ad7095c1278e0e9ad335a4190830f202135a676283091db91cde0f387368787465435683c30251208e97788230f9d359e1ae9152815b026c05681e1122a2f0a6b1d33b23264f0a6b0c26506b24f0a5a4cb0916920e2c4fb40cd88da11ac0668eae8c7b5294a3e863905b218f26add28b2a462304a7882bc9aaf01249fa8b38984f309c32384d9016d35562758ed89aa33b8c27690949a9f08941324553857a07240e785529a930b1c15f4b39857e230415e87850efe218c07c8b389a8f093c12b8e129a8b0b1c43191789a8348243c4818499d733ac20b8411083a399a69fc3bb0c8d0e361cc838c9a7329fc1cc89d489ef13dc90447eb883639ba3e8c3071d39191e32387d10fd534d6410823523be017423946478c8e1faa4e4d149106e14221c6c38d139134a61cc8a5692e31214241897093c703244f14d27a7721732692c05d08e105ce7bb939502e6539228cc7770a31348ea5d83608a4b149416a8d2185ba073429e8bc78a622f1a54ac32d082209ba531c31d063e3bca50fd35322a21a8c5d14a138bf2475a48bce5f082a4242269d37714f9133e26984ce8c932a545b744d38c92134c275891689a7192426990e6939b273453146a19526464c1b04185826e14a43ba818489b332645d286a0899f136426790eb099a4482350c37f06fa1a848b9481390263b7a2b3ca1f0ace284a0c2c77d0f0a061268fd15105ee04c40a940918206024268ec4111741345e68b8d1d061240a268ed03b060a3e7268bd0b920220c347b54be18efa1e143c481849407280c17b42dd839a0b7248bc4d521b51efe48b87bf1f2a0c8474e4bd397a628a25b6cbe1082a10248644a69a97e490a34aca690d2a2c4a3b6c76d171928d65848b3b06a22db24e8c57313a10dae133836a822f045c58746c58d8a0c6c1818ebc8d8b3b8c18090168b5716ac51a86c49a2709d48ee4d0f806e00cc6f44d0b823202840e280c900551bf637e88c29a13235491346c58b561b123c7c5cb237e1e3a683c015284d3416328925e9a031bcc38c458793ee2d9c2b58b6e8a8f161c20a8546945728ac4c14cef8de233ba67fc44b03511d168b390850e8a4202436cdf509e23a2a136c26d10d933f618f905c8f9f1f3c4b045878b0e390a67bc6371929334e39683a897a30c241908eba84db46dc13647b18ad62f422c1c5710b050dae1b5935d0d061ec467b933b05a90daea5f935d0f62086400491f906d64d7462f86830f6233dc46c436b8f52079c1b58cd299ef356c9a747b1a6ba317c461878b18061ec47264cf58d961b4c2f84b1b96363fb2601c411083a390a1e6c3cd20e92e1e4868c03170d0d4e1a98a6699e719946394a3f9e8a0c0c7bf4a3b9ffe3d54186905c946b09f42f849c7947628fc4e38af1146909fe044827f0c8533c6332894a894b) (ReplayFast.packedGroup 6 0x49c0f287db03fa0a54090837907661cb41af8217028a03bc074843f0ebe09940fa802b00e208bc48e82d50c9a24322cbc3a9076603bc0f292050b2e34340fb80a5178524966bf8d60923b33d409e86428ebf4cec13244f78ebe13dc3b24901993a3312420c07b1081207e40f88c28f6f24043db490f83ee1f32482c405203123ee538816711c1238e548838b13b522ee20e8e068ebf1dd43be930f0a061d7a455d33b058a3384a59459782a604d42cb8d1e90af072c0e4820529c90e261c4838e81df02ac07746a391aa24440aa40efa5d603bc351807b059e01bc42b80991221215e975807b00ea079404c8155059e235241cc7890ef61e343c1868a811f0ef44668205011d1bee65487ed0df64822351c1e501de2e640ac464d8c9a1a8a395ce4f0812418a077c0a901de049c09081e5029a1124074891d049a07dc05f80c1140e4cb405587cc8d4736641d8830d1c7a10248134379877607e41b8891d065d023e04783788c9b101420e83b11c6a0c3473c462ba5d6471c0c644b38d46347a1d8cce3083a101470440ef83ca03bc960946086b71cb4a734179814208144f040ef889a03ba0b3c07b274648bc63388890bc216ea077c167049a01ec0bc80ef0a16051c1b093cd09660d6c1d844b380f601d40f284af26a22474492881902ee023c463944e876303bc285824d096601ec8fb83b107ee085c41c862a82cf059c03d817901de142c03a814706c24f341ad84ad095e19342ef8905111207d4492809702ee0ea2326c1e503f20be41b88bf086b707942c6807b23ee03bc28592eb076218ac6ba83b100f64bac46888570e5612cc1ad462ba3ee4bac315864c8bdf050460643b183f212cc65a417981de142c0a38179049a01bc0f293c90966036c04c8ac7076203fc0be44b383ca12cc45589248763036c328809282f303bc63d94e702cf02ac1d940ef8152141407784ff09f217bc0b3815700ea07940aa824d11aa05e410b8135026e04c403d92eb277a53943c58d7517b230541ad872a82cf17bc304850501de085c0f28155026a04dc09881d1038e055c03d807511764bac9de94e50f16059c3ac875507622eac6ba89cf16620d9c47d4167826204d4a7286d70d2e059a2f7c50501de055c0f28155026a04c403a86cf29ca17bc126809911a917be907807502cf071c1d983ad070a07dc13d88d481df02a407784f90a0a07942f7835f0d920d7454991f7142201bc0b388e3049a112406d80ab088602644938cab01260bd460a84170fa3101484b456b93ba15aa249cb2d1e921f447b44167942201bc0a385ef06be13fc99084f915260d7407781e525d6124c4da81671072112406d8443013236cc049890f1b79059e27f84f9273a4d7c0b34a7182ee2eea508c50511c6093453848e3936a17ba249c49311c5059e27c850527ce07944558167124917be2828a1101de182436b8c4d09fe13e4282821723ee4bac30486d70d2e17bc63f8bc500de01d44b68cbb0c570d9c395862b0ce1283e3d88bcd0a6e2f245078bbe997719343d88cbb0c5a4de265dc62705112f1630486d70bde29c2077c0a90a0a03bc508c07b25822842538c1e5008e37ea508c07b03ca5182395c3670c56232a326ccbb1ae903be8fb86cf0e5603bc0f2858d09f214141b086a1026a054c03780750c9a02ac46f464d86c24bac5878a1103f20cdc19d864d018638aa508d2eb156e29d43168bda91972f1429b8bda8e5713fc27c872b0aab110c2aa40ef83ca163436586cf09fe13e428284c907b203ba1adc53f142103be30481e525d603bc0a38dbb00de01ec35088cb1aea0d6c65d8671127319e46ef48cb86c207e419b833b01b619361de88ca86b70d6c326853f156d19365088ab686b737b4316835b0aca29c2077c60903ca4b049028153119a04c409982f706c208fc6ec80ab0c9a37a465d8f131f32449407789389bd307949d088df80025242326c1e511be37a43268dfa91bf079497588df1bf702645e14deda96a28826f4c1e5015618240a98131026637640008de894234a042b28a109bd307949d09491156d377e7cf8f19061640f26ecc1f311de457a6c8c1cf020e278a48fc91f1305340684a900d061e3b6267ec0450429325e3cc85bc9903095c1238e1c98f3008c2578bfe853f4d4414f4c3b80022a8261bc2252381309668b9151021d301e19382b9077e029a5fed2d71876325a1cdc927073524f600b802b127a02d2318cd910c612e9e5d382c297f3020c0684a79a0ba0c347ff4a159d1638f41868e0c93a328544e88a7897ef0b34576413f929e24ec09f4bd9a0923d7418290069717108411e4b63820e06f40aa4b55849e3d4a523ca47161d1c561be8c070e292d2e169838d1625247e48f8a368117022c4884b47856a2d8a121cfb504863db255cd0b92162137476e4aa79eda404c17f904893f327e41c58b4a954b0bac5c54a89a1ea1024740493d927a041a4f8c31119f909164f88d1080a3091402844a38e86128a005c247001523c65f088f0944b4c4451149758bf625d24f0c08f19011cd66248c78897b009c39a4103a4ca040a1cbc39713c105d60ba84bc846b017411a4a1d8f4e340250bc50311d512e609d84b8841b07241064a098bce2fda479cc4911e5281e0fc8a08822b1e6408a40938776024a1bac77506e927c61558bfc80a319e402841b189aa)))) (q (q (ReplayFast.packedGroup 6 0x210608f942c869f0d3c525482594c607a23f1c6c706651f6e3b28763014a182c393478190ce0f52303c7f50c0d1a769c5849c8a5714ac29387750efa156c34e475f807a05523a8cf2b1f591cfe3848b048e3701cc48a46e387362af2360c5db0bae289a350c837273a4d7a342c3271141190610c800903ea328a315d3210eb61c5a314c1e70b85185e1718cd084831b643aa82408be7122ca4d40d781ae0eca2f7c60504021f8c44b86c127ba1a3481545cd9a4e15222e4c32d030e264a2e3d14b20b241dc266907a8b7727444e645978036004c03ec03300f915f60d08043010e0aa401980b48ac3029c19d878089ef14c45bb449783ee2354146828b10c61d2a174c30f05d10f869e18d2504790ebe00a801d00f9015602a80d0871f07246c8438987ca23c21bcc405083a39e21bbc7410b9a22448c04353a38219bc1bb42dd90422b12167ce63082a4252162c59b0ec90a561c09402842f31ec14e41e9931a3d8a0f2c5d70bb62662049c9fb0125063620d8b7a82cf3a1420490f882b336946d4410b8ea235ba06fc2a91add035e1548d9a81a7142c223850c81870e24471838e815342d420e8e5e812f2eb455140538a86014a048cbb5076501ee0c881fc806702a4019407582823312038c53d162500ce03881e501221dec2e3826f077a00cc04b807b00ea4f5c1a984171a0501d604b807b00ea0244019814d01864f249dd93db01ad030e03881e501221dec2e3826f006602ac06f409780e22dcc048c0d3015601ec048803325d6042c9ed8096812302ac069814700f601c4019818d055e030c444847d14e205641ae809103de0f6c2eb85d90c1248bca2385bb05890566069818d055e11f40a3888914e2030c055807b23ce0534038803325d651040278167066e0f6c30485ef1ae90246157847d028e222453880c300f601c40ac846f2432024435088aa831b034c055884082b31fb42eb8ca90fda23a42f085e3075e0612085c071042e034e085807103ca034a085c0ab02160794038862a821702ac038803306be042c0ac93e1089a18240f487650736370c6da415980e233aa085d18f015600cc0f28159052a042c0a2856111120834573826482b300cc085912d01f203dc3e6410b80e207949d4815281a74ea40ac4071a5d601c41df80ab01a602ac03883bf25d6063403881e503a20564055826f00660d7c24b80df80022b02069c07b0319025e38b80010c5101c6071809701560b040f2807081331c5c9b686dc812f112406980970132051c06f814d03ca00041678fe902150b3e975862882174bac16788fa81bb1e1c1f940a39166347a04cc0dd006607942b080d3012e07940a992eb059e026204bc0e301a600cc0f292eb01ba025c051856117864e8490285e718920f841bc40d38892125c0f2803301ba1584085807b231e0b749d0892506be034a16ec561240a4e840f98d1123da01142ed8bc31a3e2e6c04380190f9a0df42be91ce821701ec0f28153026604c408588ee839b0b540e682dd129a2f1a262c259054e0af2247c64105390d3e584834f16750de65f18c6d06f23242211c6470b31101e18a82fd20490f8e5dc8a64875f00cc0f2892b09890de6088877886eb527c39f8a8c86b7185c81f8fa106163c72164c1f500ca00aa120c375014d03be3ae8cd30ec9036e1a78a8e814b175c4a14093a99e27f2037c69b19b900ce05480ef0066038c10b4033815601bc97582cf00de02940f28033026a0ef4328809312210296037803303ca04d49d083bd01de238499d91ef25d637540008327031a03741d79179052a2f745424093a5d62384118818c80df00cc09a81e5077a19441ac83e3059224441158266806702ac05280db00ea01bc019824d03ca0d6c043809311aa09021adc0a500f6319c470424182ce4fe210bc07b009d029605580a482f717e42fa85f721d905ce133933b0b3102fe05f8ef0818305cc90186d6817f0c8487640a5806609340f28407017e00cc0778361239e1a141cd40998132029446a40bf806602fc68880ef03ca03049d084f7024f0e6c8e740c181de079406040e993da3d8a05fc217017e0d7c01980ef01d21e2413788df241213f427b8d3f167d03a605f814506be00cc12680ef03ca194448880e9047e13241328065235a13f4a26836d239e128c5b640e98ebe034e46f82d4817f0d7c01980ef03ca4e8405f40c1808a457c2eb80c116e23752060c04522be175c688848f29a20fb41cd8598817f4bac132933b17ba00045898627151500ce019807b01c603bc0274033815600cc16081e5006601c6371840680db3a14705830d1c71013e0a081ee806702ac01981c9017e03040278127104a243c488404f806607540e781e501b64e840e4842301ba03bc6ea4033806601ec1d98595009d00ce04c81e5006603a4225804f86c20ecc1d485c906b500ce2cb82170242049c07784c903ca08fc1af83b307521f6c2ca81fd052a05ec03881f31a224c0c8bd802b01d2013c21f85f301a60de40198411163639ec70d8e8905620902019c03307aa1c6c036437980024bac0698379083a39b47358e6f0cf21c146f68abe86f32c6c73490e500a23efa038c59707661654038837903ca1f6c0fe82951ade09921bcd34f235a13f492340718b2e0ea40f287db03fa05ec1d9859501de01c468893030bb6141a038c5970752) (ReplayFast.packedGroup 6 0x6168fc82ab01f20a9c02194bf07060be41798185145907460b9831516d905f6a5f8683054e0aac0a6806724fe476c48f8a2d23ee490c2ed86c119322e8c8a8835d259e112c45591cf02fa34e43d88c8082fb1ad43168d2913ad019e021801701f2051403f814b0ca200ac0a6935d0d060a9c155825906b2454425988370bc607242948aab00cd014615382ab03f604242dc92ef00a20b8407c817d069a097c1af83590296489409e82b326a645242598837143e0cec40a920929a2540c6c088230dbe1ad4404832a82fb01442dc817d0347010c039818b813e281a0bec0f90b72082c15382ab002e010c8fc817d05f20bcc0c2c09f104d05f61c187c70e624542028c17d00a206142dc820b054e0aac0c58443002e068c49293eb0eca1d146c041a3812a4b420c5c17d00a202cc0c285b904160a9c2dc8043031610fc04f85b9002e101c4928cc51ade099c039874d1222171c385417d80a202cc0c285b904160a9c155801726421c5c9078fe327d6062c21f8643013e24ec9b6882302f9062e00b807f008633ac0f780730292027c22788e70806119c1e1417d9b0253ec2dc8017021211d421f8449093a47340be418393fe543c4b0417d80fe010c8e7807302921d34201891116ea118428e8a1280a302cc0c2805129f64c8400b817d104654942dc825f055611248e7417d85561e8c24c87da80a316e412f8259069a02cc0c2820b054e0aac0fd807f008604240a2835f06b2052c912865103060cb435681d903fa01447bb876502fa13f42828c1f087e0742028c2b3244a4bbc6c0882303461ad433e80c11fce473485f8fb91cc6543c0284183a5de060c6c088230d6a0cac40687d313fe15c40c541838b623ddc3b294e10d520cac40687d313fe2d442ee8182865b16c42dc804305560614059835905660d7c91282a703920df4105810903464c3c3b2832d0db61c2c094853b02ea27ec3f8432d8b720d7c09e8259010607040e4820b054e005c03f89110232189467a85050e4e074421f864283474bbc6c08823025a19f48e689f2830b16e410582a70556005c02181a3089a072c0c287d50a06008c00e871508960cb2203c095068d0cb63858017065a540c298946d29c2372a196ca930f7507461de85b8830b16e40e5844d03464bbc15382ab002e010c0c291950e2a112c0e8832d077b097c675432da28a0cb420394e10cf6416a196d041201a0c0c84a41d18b721a24977870b244a1adc62281d12166133485c41d1a5de1c2c91286b71046538495b867b0a76444a0c2c1a305560614a688822830b0aac15385b90416162c0e5844525de01fc0e8818529a236020c2c5b9027a489400b86b52172086409b81850cc214a20e8c5b9089a0aac38b825f239d01fe03f877b0386541a03fc07f16b6214c0e88789077e072c13785292792086601994fb2a0614d491241cb81f63cc203fc07f0342214c41c407f90a608646eb807f03960004345832d0b9213941374219877e2d6c0e5832d0d1601fc4c9877b10a61e0c3b08033000253ec6c0856d030d01fe0e5807f16b6214c3c183bb0ef60ef41df82190ec200cc15c82b329f6360497788b30ae21e340598d3f0c2e257a459cdd719d20c24697478d87760efc2b8878d16c234dc3a08d328f1b02cca874219839601fc15582188d1708fc2e2cb5b077e075601985b8839700cc5ad83bf0b721dec0e185c504de0754429878303961e24021868b22c234842ed8443089a4842345c26f03a21e0c3c6877b03961e2427d85010a521d742ac81251a7e1a2c5078d2e83ab0d7c42993cf03aa1dec0e185c5889217120eac8b30f061e340ea81cb0f124f84224826f08861134690855b22ee514a459cb5b03a21e241df84fb04de14a4019893290a74fac54a47cd96b616e210ccc41039606843e640098012086413147458e8a4134824874120951c8e3918b7f158520561dd81bd039205bc48947c786fa4ccc17685f1045a1bf23a5c0491c02140c30582e501462052344c35f0e2d0e461cb8b150e7628bc1c88afe814707843a580a311660552322c7a526ba1c42056c4ff10a5028e051835f006607840b783bb0f8d028e0f0874b1fd202b40518644815b02b40f0874b1fd210d44e789cd02660d7c4da8733047637f2056c74b015a0d7c0198ac918f6273c4e6874b06be07847f4816f07761e943448dfc939f1d2c05693a6939b1d2c056835f000228a2056c435026600cc00b80ac936b00cc00b892a916700cc00b89088e9700cc08f812311660d7c0a2874b10c602cca4948b38246047c0b783bb03c216b445989b503c20eec0b7811f024616b48a38717241e481c57a49b583c20eec0b7811f0246021c2d6c033002e16b449746efa2921bba4ccc03306be2b2226ed0df21da1374778477594462c4a318c8ed24350cee3ba833b0c61229698d88a4931b07bc3f68cea87c34cec9b483e0929b07044a1c1cf02a924ae09289090869136e26d8d20924f0004a5e8c3a924b48949d592ee923b1c142e748e191c240cc20b903a921f00cca6b48e191c21124812490d80b223ee01d807c91df016403e48e98066047c68348e388921a0a470c411207522ce041869e9157228473784111d15228620a841d21cd225e4e58399146d22463d08ac88f774c9c36d87bb0d322ffa444cbd120163b5a392caff0e4a2c32433c2b50559)) (q (ReplayFast.packedGroup 6 0x4392325c595264d16ce29a94308aef16cc2bb43778bfa0dda277cbcb24810b86170877109de135c88f44c18066535c26086c28c63272c3168a008c2f16d46788bce8bff2e045c7846509da449a2f3cc6109d2138c85e45e5a9ae06b2196cd5b08360cb22e4c3650ca5171e02088ee8b8700cc59745b1803a005403e45af8efe1114405934a840f16d43598638800b00141034273a2ea0d8c139407f80fe1f5a2d5c24d0c6116362ff91aa8adb005463c456780fe16ba1b4c07f06d10cee3c2833a8a7704c4420452b837a215a283c05d168d117e019845e89770e1c6134115890a0452259c6b9126112c601d8d86892f09342d543bb8776290223bcc49180110f60fc86a4886f01fc68244238b1e1d92209c94f29cd0a5e3d387190dd60a5a203d4bf25d6005c3d0875d0d960cca1f6c1871985063602584fb24f9059e0c6816687d3225c52b433f8a52149c30f83f0865b10346f5432b80760d7c03e418589923212064d54d07b5031633580c508de2a0c33580c508de032434185b881931a0c3359177019211ac1f283e9018a11bc1f683dd0c46187c19f81c10bc6175c1958265029a24cc97781850e161b6c1ed8a3c830b24cc2f185d7030a1aa436b858d189e0cb20c2d2ef244a24cc2f188d1021e06141d18d81189e553435a832c8657097c19543ed8cd645dc062846b0c46073c0e0826300a2055219fc1c10bce178c1af826326da1c5c4739512865b540ca7d9225056624945fe432b84ce0cac1af8932865751b410485e7054e0aac0598251104618c4a7042e18ee236820fecf1703fa104477941fd889207f478442939116225400387e722da145a144c2af1ac508c6020807c83fb105c78b41d983fe01f20e8c05904b601f20e6c43d0ecd072e17f88e083471ea423b418586b20bd20bec26308422ec20b9c64704ea4bba093c2891435032e2b889b680cf00ac08c88d3243a14aa028c051260617640338433010e010c474849680cf032c02891ef002e019c077c09d0e35019e065809d00a206640c7806722de005c03f891502320b52065c06700a24c0c2ed85d723de45bc982801700fe010c3a48d0724be3454094808301120cbc34f80cb024e05cca3980ef0e2e0ecc1cd90b5157a1ec2093c04300a245bc03f925f0e92020c34f818480cf014498185db0bae47bc8b79305002e01fc02180670e92341c92f8d150252020c044832f0d3e1c5c06581270396112c46f91ad026e14a41f887852a61049e982916f2606176c09380ef81de534492387730f420ea457a8f670571049e1d9812682e745bc22780170a0e0fcc16b87730efe1a0421b849c8197162ca1183310a0e1dcc16b4067813a06640c7805123de01fc02188e90b5a057c1af892680a3019c028817302ee032c12f825904160a9c1558d57057e05f42268185889633aa0bed23106be1b620b9c177019609640b940cb813e019c0288177054e005c021817d0196072407b8b95057905f600b817700ce0144153928b04160aac02181c10292079c15e91791232089c3c2877f0cd23f8c488802b140e03ec6a086a724de1b64918844d0399032e00b817700ce01440be804311aa0a9c0b0928b04160aac03f80a110c603e409080cb118e061412d8229002e304c0d18dd50c8e112c24e87270ec62c0c3b24185854e05dc03380510086005c46a807f0142231c155886301f2032c090817d02c24a2c105810916720afc25d8fe30db248c42e1855f089616144d48d2120da038408b8185022e0a4c4d48b4d1d1d0616a70879d09120a4c5a688b682fb01fc0c781990136245408c885082ef0a9c155807f008605dc8ed814d028a052c8fb85d70ca205f43eb81c9030a0d740e880b3116a1b0402e833f0ffa03ec1be92090c96108c2e181cc83a305dc0c2835d00fe052c0a2817d0fae019c153804300a20afc43187851b39061603f8177029605140be87d723b6175c93f82a70f96061460482be830b019c028417d82ee0a9c021812102fa05cc93a8d4506c105ce021812100ce0a9c0b9417d8086048403382a702e605dc03f814b028a194400b891100ce08c4028417780ce0a9c155804302fa03e45168cfd0bb60bdc0bb83830efe31cc0284177830a05f402180f9145a33f42ed82f700ce05dc4818050830b05f402180f9054e33f42ed82f700ce207c028417da4fe1c5c0be40cb8e2a032c452417d82fa0aac93f8067054e47e45c2837d00a231a48bc8abd016623d431e417d965e019c1538043075e05ce5ef805080cf0a9c155804300ce061434194bf26ba0dfc0b9927f0826490c0598449092a112c0be8b2f29ae4d3c0e88567157a27541b3812a83a351f45a994ed0a7e296a0b9c20b0d06061403382a70556005c059809f0892125421f844b091a05cc0e8891100e608bc13341d185560a9c033818501661a0c224844b091a52fc1bf8be90c8e4d74968807f0086068c0a48b2f23ba0f0a0d1c2671ade16620b9d4bf06fe2fa4323935d008617940d1817318be1b620b9c647122231340398172834752fc5f4935d08261a9c07d812900562af462684b100e62c4c3d883ed03a241220c2c14d02fb0aac03382a7297e0dfc34180b3089611245f48d8280cf0a9c02180f9030a019c8ed86c117be05f20c2c2a70556010c0c281a30d0602cc225927f145a47dc67e82e529ae32642ed829f0a0d) (q (ReplayFast.packedGroup 6 0x200e3b98dab1571179e2f387728c93192458447e5a53610d23edc03510091f1e01992150f5249e406847b3880a3b923d1c033002e01e403987c685ab0b54208840514d513de51a853d09ed19864b08661130516d601985b48d5f1abc62f475f826e07843e3875f23911e1e30092ab227d1d463d192888e73016413144c1864e45e415c42e189820b843d981fc8e5346d48dd471f84521f6a086c739021a07f438ac30b11c10436186810c88f31c5423c471d93b6076c4b944c185c236840fe84d51e150dce19b83728013002426046e980122b72370c00915b5019e00480668b5b00242d64241801209022b0c0090ac1037600480dc86a700241a9407b801201ea28ac0090a2905e600481788117002404543c380120f0a361c0091a15081600482048d5b0024425463b801218ea201c00908051a7e00489ac8ca3002447f42cb80120b2a2cec0091679071600481c48233002408c456980121e1a2b3c0090e3d064e00481928a8b0024394451d80121942283c0090e3912e600486e889670024370449f80121b0a1f0c0090d590f060048818865f002434f40ff801203fa17dc0090a890a5600483c08477002419740a78012029a050c009014108d636c821f8a3a087c02182e504760aa41538033046a09a40a48073241e159c2838294846b147410f804305ca08ec10f823505520bec907829485f7087c28e9194852b010c04381f7005603dc4018294846b147410f823b05520a9c14882750af6380493582fb034a4dfc11a80590292159a17dc109006651f417d8445089611bca4d8c1d03a6274c53a91cd14f90bee38193210b762a9c7b690bb0bf64f9210fc157010e07dc01d88d50b3e08ec15382a905f6200c39986d924d600ec28e803303ee4f6c10f827523a22ec4568828b29ae48bc3a883e91425087e11d82a90db20bec153880303ee021c01d88d50a3a09aca01864727b61ccc935803b02aa3f8c0de81c103b22504161823f020e127c10f859d089612e41f0898c843f15a41458aa7216a087c29c84b28ad312e464e81ac85f71b6411d82a700660bec13a856905d60ebc3998bb08ad300ec04381f70056016440794e485f71a6c01d86d9010e07dc2b4802b05f6016440745698db200cc1d788030f9253cca014507819e141a28ec0b30475141e00481c90a0e098c361428b8a3a4a8c2b48bb30ae22eba11dc033010e1b6439988030fca1f4c666828b01464b1c68a9363119e09a411d832705851d862768760903f044435b81fc902b0bfc18b8ebf07f63b02406c2ff062e3afa0bac023264e1b6c0ba843890170c640fe480987161dca400c97112de121c53a47fd99ba3dda3f8c99926d91f6ea8c87348faf00cc15c47d386ba1bd462f87d28fab0ecc05183aa812f26bc04b47d380662b24a7982b88f9b10b43b347c386ba1baa04bc09713b50c26183830903f918be60d862e8027004c3e147cb84b2082c104871a8f8f00240f08a0c8f87008c6c547bb9242252a3d8c01505d60d1a3c6c041121d1e26323837d073517e639386428ba700cc00b8c4289cf00cc48f424b89ca139c0fe42478ba652da0d2c247049e095411f817702820694123824f047e3ca47e183fb23ee3efa0d2c40508223c947d494131f7505de1258dfd047e069412b817709e201149dd8a768497095c6fe823f048e47dc70c41a584ae06940bbcdfd047e091c0bb8de2834b095c0008dfd047e17e4123824b105e46d40d290152342385213dc1f7005609ec8af478391ba4ec23a5c2590d82085223bccbf08ee368c84546a580664bba23bd27f260a01243058387049a1e243c1869b1bb6452407c874b21aa1a947f5847719324f548688683001209345758b7d05623ef42a18341045a08ac86585f1154a18ea352c92d04561a923c4cbe719d51e0e80d905305fa1a0c58847738f063b6c3b984491db11e0e20b8edc8ef745d48b1800a8ee7104476e477186d616e214cc29919b51d8627581fc8e7f43f44bd473186220bf41898e9282a301cc0a8471b84ea35f238ac47b090e2e4a36fc033179d1afe35f84752a9a121c5b546bf88ea5534359c033132d1a9e019870a8d4b09f413d8c6286fb09d41be81c911491a2e0048d348cd71cfc6578f5a8b8b01cc03c88ec877f089c5ef433181ca0b22137d0e3082a3a1a0e1c43b08e5002601983bf0f9a070c0048033077e0d7c1378b5b2895070e0048033152a1dec0e18789077e17141af826f16b64894499853f24124fc4a7d400980660efc3e68009152a19ac5ad86a5182600cc1df877b0f120cc438c94fb0d164892352c35f00660efc9128a95182600cc1df877b066253ec345c53f04dd19ae8fb8a948cc30e2c4c844dd806612721b2c07300f200aa174c033124902b634d80ac82f72f845ff40bf89f2387a017c03300a100b63458fef0cd6424c01780bf005a408c1b28afe805b00bc05f86a51de219848d982e921da05ec26e802c817f1a9477886610cd6424c18380bf20460ba69dd801508ad00be330802f292e33f2017c68b0cd60d8c3528ef121261aa42fb83210d4e0ba4811802d805a00bc38290e4805f2c4c3e1835d135500b63528ef10cc200b401782151cda1b040a08fc1053e091c35f8a3885d30ba4400889d27da4392353c4c909b21372352c66102ef4e1c01981768d1719840d2466ba50a198612f8e6d083a) (ReplayFast.packedGroup 6 0x12720bac69b05f20ebc00e877101cf108411c40d18d360bd4068893f06b2039c09e930c81a3025434d82f905ea00740118da302ea0d0411280a50342122c068868a834307e424e8935027905d61ac8262812b003c34d82f91a0e0aa417a875903f205d43048443012a02940b688dd03420d6438c813c834318240b685b882eb368c007869b05f2341c154875b089e1d646598023173a1a6c17c80230eb632cc17a87590eaa07e40d481a7043a05d40d089350d61068634d82f50eb21d5409e81a1014905d6011843910fe17640ba421d82c20d4c9a58560835300741d781a9251616e20d4c69f1ba9069e34d82f900461d6c65982f50eb21d540fc86d3034e23f42178834834f10e49a5863b034315841a08262832b4bac00b88dc82db0abc23e890a82d724240aa400f801e08720afd239246e03fe3ec87a2816f05140b6406780ce2202052c7590eaa029a007c0b703c202940ca800f0166344407f87590a0e1d54053815f01420e940d08033261a05ac96081e10a3a0d643e4835f0342005c12e807900e600ac49e84af264e33344b2416b801e1d642838755014e0e941ac835f016600cc12087010da6178438f82b882bf0d7c1ac8147026e1c04310826481ff02940d081e112860e7c052c59b261e03fc918930d031e048c08f8125001e02cc68881e10fe202940af835900fe01ec43184b282bf16b413481430a3903fe2cd81e10fb248dc3d18152816f02cc193407b84ca051c0a687d90f460992007c2ef0066003c1c982b8801f01ec1c9800e80f707842cd807b043a0e9c4fa85190f7605ac590400f8b3601ec10e8033002e332c05b82bf22f2089c0e7800e816f087403d859b02be1d940f092190b12068466685d90bd247b405b882d098e098c8a780fe816f00cc03d859b02be1d940d08ccd050a069c23480b703c5069e00b8047134d057e0f0859b0066005c0b792c3074a0a040af81a9226a24520afc72d05cd05669378ba6819f1cfc2428487157d01ee03d803302be0e4c16283a7074a069c1e083572366000415c80cf12f2142c0f180b7089205621abc3c1058a0e9c1c9835700f600cc0af8001057253f40678979093a3bea1e0c2c5073f00cc00b89090d590d5e1ab83938f42530c3404357858a0e942cd8ccb043a096453082bf08fd01ee162819b0b36332c1778033023e048c03d8863261a0ae206dcbd3150a1f4c06d8a28843b02cc0198ac9112224a20dacd551aa106be2328b810bfe1d847894189867e0fba03fc145029601fa0bcc7a50d9a4bac00b87e282e344e43f687ea81e74d7487180f318be1e943888be7083a39aa079d2eb00a252fc874800101e633f430591c302e103ce975805121d2000458086810f4203cc2a68171a1c6144423290eb0e0a2ac45de82ab0e864242079d0e30c16082c2888465150e43aa033c06701e504764148d6e80cf019c439843f1b1a371c0008679100903ce03388730892354a033c411035e135c033817901e6227c20e8bf50076038ca6b823f0002047441e87b90fce05c462a8da317ce346c67d83130e120d5a0b8c23f006a145a08ec393113d03ce0338449089a226c2d38443036a22344428d8522d60872033c411023a1044033819902e2008c0c48179073e03ca0b8c199008605e4019814903ce052c00b8171005603ec9f580f282e305e49f584eb00ca05e444f80f306d61a6427e8f9707ce1272033c41109d600cc00b83c100ce063c08c891480cf1044019801700860f0446a805109d605e421b82910856062444f8c5501e610fc1c9869909fa3e5c9ea80fb07aa350c0038d5f00ce00ac445860123020f9c0b840f38856010c44f8d4d072620ec42680f319ae1094172442b889a112c44f43c182f2020c0448085119a0f048a4940d0aae11342158d4d09ca335a2abc5a70b4616942d08557172e4e345df44eb835e135e69e844910ed0f56021817909fa00cc00b80fb09ae00aa031c063003a010c0c781990d850e4e21f83d51abd06d60bc860927c2112427c8882835f10140d7844910e506be20283fb1aa504766108449023905c62d085a7172205e434c86a90ede06d40d7876b02e245cc502839316ad13968b580f289af057c8ca4393872622f2212c1791c0245242d385a30b4a168427e939d23262efc2458b96843b135ca954189a7d605e2079c69101e606220bcc179089208721eac4251a8505e61ea821d02f213946af8d5909d6219421f8d4289d713941ea8d5902f213846a944e587aa05e4417803307aa08742758dd30aea30d40288c71007213922bac3d51ba6087401b84e589ca15d2275c78102f200dc27584111b8d1e0601984110f0200e46358051185d1e060bc84eb1b8d15d621f8d8e89d7180c3c0857488570224043842a89cb369c21243d5889608760bc83d5043a227c2728872843b113410e43d5843a0f54226889e87ab08740bc888d0bfa20c4447803909d60f52418c21d02f22234017811d233613ae4158007084a1114442421d82f2223444d84eb1072227c2ba8869106208748cd888f005e047241cc89b09d622340bc844310ca2212275c88d02f21d042fe84eb113e110c44286792a7910ae658842b1a8520be2728dc0904f093c0c3481994a20b3457441799bba21ec2248d65000219e40bc8805884a45a42c6422b800231620bcc43f1b250186030822b02f1))))) (q (q (q (ReplayFast.packedGroup 6 0x90c14fc7d12151090e0d380090d0655344ab41a7889200241268243034e0f5c0208443089a23f44f7829f0a1612d425689e31b650a7e22189ef0f0a13ec4b1920901f2186c25841a7848600241268041089a110c4f78d9f08d6362428584af034d090e0048041049a4fac632860909fe110c4f78199018a32749048785049a54c46c48bff02f6315c9878d18819f00cc06741a7818a32720ccccc708da1a6434d838e80f72af438b8774801300cc03d86570aea155c0cc93db182600242f3824307ee043c14f8d21034e12541f142438eca28e459292c504861d04a0e4009808201ec03e85750a8a053c0a3855703324f6c6098447088200244f785271006069c5898987162e11ec6d841a7821e1efc26d86bf1a4101ee2ba8545029e155c0cc804122c2176c9ed825d00e611341ac8c130bce01ec58483f7184a158414f82f50002069c55445758a8a053c0cc804122c2176c2eb93db18261e3402d87ed04ba0d648e0844d0bce01ec58485618bce1d941fb8db90d420bdc501870b0516008c3e345578a8a155c1af878c8aaf11342a2804122c2175c1ae8c9f03324f6c60985db0a960bdc1fb835f0e9e4c842f38a39163e17ac591454b86be0eba2a2d3db0e2e304c0cc93db144637120ccc04127b6304c0cc814d157a1c5c094853b81f21f120ccc24d0332063c04e82fb12290806000820086531dcc194831706023d0a0e1c9e3038513c60ab824d0076269a275c54b1299117e93f93bd02ad02f63de80bc880314049e340bf8c1202fa024c0fb0d320122110c60b19f904d609a822084db117c2ee89fc8427002c20b943883a31b64a4f81fc80ef0c5418981fc80eb3bec589400b80ea112403b84eb1c9a002c0e882131eb601d482b907d000225dca3583fb004241843f0885d236a16348334213807e084a0e8c1d10016098c1f541d189d6393400580771b5901d603a91a920ad038e01b83ee80eb1a0c019906d001613ac726807700020324067400b8066074482b91a900163d6c0e8905720fa0a444bb80210fc246d403a80e3291213c203ac0750016098a03ac1d109d601d472641d18892002c7ad907d0c02005c14884eb1c9a01dc8368977013e110c8339489112a10043f39061287e016c1ed891107dd038e830840120da1124662400b89d6393401f81d101c641b433e800b080246a48309057089a02ac15580b3054e014483d90471782231c1f7818113cd038e83e84eb1c9a51ac0718449055610fc22582a700a2415c8238fd520f60fbc3a3803709da09b2005d07d0d061124005843f20cd002e82b82910ce61634445916322ea4bac2758e4d165e3eac153800b1fb1146601e81288a0f526c4d444f190ba419a275c4eb082a112482b44eb80d247621e6c3cd030d13963e6849c833705b48bc41918322066c05044d7806602cca7e40d3906e034a0c4c4610311131e33194d889670c7418f81fc894f00d4151831d1941042e19b810a83970c640e5447f8e46205c556447d8c0a17f47cf4469a2223e3c251911288cb42b43a090aa876f14f48894015802a041c29d88ed07590ed61db83b5166d10e612785fb0c5d10ae20b90468843171c0d243ef87de108476643ef87de112476744258066005a210c4111da50fbe20b8ed287d700cc1f5423183fe08c21f5c3eb064e4ec456443eb80022a843168a2887cf1c3405286c70d9a242a1eac24b187d0f2e88a8743222d0f1e3a98757014d0f068aa8406873f06f41e5433590322672195c635078e17dc30a81ed10fa1eac3ee86bb12e901260249513001e04a2002c31f0c0a1a344a38543113a228c42487e7000a129a0e6c1cd0939018e5eb864500c60d7c3574063a5d6005c50487a50d02197c2a7844b297e104c9ae857b013e02c405984950892018c19591df034a16ec79c8a5f02550cae975801714121e94340865f0a9e112ca5f8413013e02c405984950892018c46b835d066a196c34d82e52a264dfc2dd8a37289a1cac18b877884df01745fc4177803a1512031c3c102f20f54975832b002e018c224844b091a12540bb83d507ce548c0bc87a5073e0caca89802504ca16ec13743e78f4a0e7c97580170da20cca1eac48d2a4611241ea432b80b60caa031c1e11256242404e81530e66018c48a4177891a548c24a84490f4a4bac1e0839f07aa0d7c3868dbf297e548c3d292eb002e029c46e86650c2205dc5e7853914a10f5662f8d7706d50f062468950874f104445d43a58efa1bcc06e439f8a0e1a643318b78873b187c1f5856d00550e4e4798c6286af3a842788f9c86a71404282875c80e301c43c942f981a231fa177c761030d0b9e153916e81970e7406589bb0aca2702162c0e1090a045a140c3171015018602e80608483180c8914239810e4d8a10ecbf714a907e61c381a902ea538416c866083532b242dc81a784ea0ab20d0d2ef04ea53f20baca3713960e2c52140d18066025606880950eb20e8c49440d1801e02541d18d070d360bdc3ac875501a20d0460340d187460dbc6e840959b461a6c3ad87590eaa003c39d8e0105f2007468382a9012a11240688175092a122c34f849905f20ebc8d981a126fe2bcc6fe41a194963a7c2dc8b1906da0abc303417581a2003c34d82f9012a10fc2248d0705521a6c17c801d0eb21d541d781a102ea158447b82d483431d64463876724f2) (ReplayFast.packedGroup 6 0xcc3068dbb09fe002c1a48717182601340f9954d0b86069404d83ab0d0626a42388785189e0b12238c4eb2a9a00cc23886750589026e2e184ff013618867f98fc7038a444227fc09b069218346dd804d0d0600cc2e184ff0c420af459c894c89ff01343068dbb06921a0c0198717182655342e181a509fe026c0f989a919c213ac32d82190cbf31341c488fd1915196e38b813d08e1026e8b782a50c1a36ec04d834900660024341804d0b86304ca6886578c8e1c6c41144ff87560b4c63443498c1a01348b08d2d0c1a14148b78dbb073e02cc1a4920f0d923294407809122de50141538cc886931834952916f1b7614141cf80b31a5a13e427f804d03e6195c04f9405054e0d9446a930f128a0d2403746578c1a31fc36b8697012307c404883808cab092c74c84e91efd192e1d68647035907c61d681f08c832b645948b508c3b18747af463b862e0bfc763462f82ae00cc02882688c431c5c1699224848f1c5c16982471625186e6cb85d921b213a477443099a020c2447083211d7d0f5e1eb83d88c2318440fe831f1bc1184618e83211c250c0e7a683031f39021e0438cd8852b24d414a40ab8156112c9904607a9f6489445c95028c0b272c16689608c0737ac1858e32815702ac24e4133a32a04ca052c0a5075917fe1d38250831b02dc0c641f18c8e00220f5c1eb03e23d222ecc24b1b2d171e02d80dc83a31cec0e8406d9c163a14191806d22a237c22d9c1e72741094672d841d04a115d68ca83e1025203ec0c4447f88fe12d22b1c0331315026e05b809b09e115163058cb68a6b36ec1ae85d7193d131e05b851888d7110c224846a88db19a44ad866d0a9d119696585b8822705fc0894437808610d605b82e488331ba49b143e3816e10d21c9c67900022a7a0b0c16104ee0e4a1d5c4751002131c46d4391a252104420b90ed0892446218dc71714a90c0667880271afd0a363a58011182d0a1e665930c848f308c236945e821b04341808319063508ae11586c4843702dc56941c58c6e31743bd888a837700cc0a58145086d069e019816b816e078400b816a833f1194857418f86f20ffc20c84a315f105763d28c330cfe1b2436881948257444c7c7831f215104960318682824714d49b9924f0b65047e4b5821b12fd046643185b881df1e2c00540b7816602dc1f540e3a6b2230a05bc03301c602cc05b40e381c61234077814d023e048c0f08033031e08ec4318bf90892046416a40e38d0602cc01980b7857203bc0a2811f02460784019801710c602dc071824681e715d41a440ef81de04940f0826904ce304c8e4854481df00cc00b80ee81c700cc00b8d7a812f025c1f58327008a4bac00b809d0256038c01581c502b9038e47186830896018c0cf80f302564d7404b809d091a003c1f58001008a4bac21f80510ce600748af8d110376175c2ec83f1051a2ea487881a70992143c25781051ece221c4c48a8507c63ff4a24863501c632520e2c02b044e252a0cfc09718ee1a0c225843f297e4ad400783908257025c341844b087e52fc95a8c77001e0e44000809718ee1a0c031935d091a0a1c0b794bf0706067c022915f0bae07144b3844b11c604aa143c0970d06112c975843f297e4ad400788e300a20eac143439180020e441c7428798ee003c00092370fb20e3c14383918b8e158c5514287801e0fac3d18391122d025e000868300c601149758655016a1d242258495050e52fc1c7892722620ecc4ee8383012e42d2143d4bf0d061e8498693091b460a1a09fc79f027d00a6014826881db072c0764299802224da0a8c601053104ce0998150877f00441df45eb8de21c62115c077111100c6018822a8adb008c3d84027804e15b2024c4fd009117a66b08268805315ec01445e7839629e2027c04f19d5174633888ca86f30de46cc45c780022a6a1d3c4751b8507de1d38666811707dc045431b86060c6c749430183fa2384180810c885b47042dc43d98196121c09343d7802e11d44d4842d07b20f5c22743d9885a1ef445889a507b2113a2d3c8150e0d169605983ea8b472edca9f43a98756003c1d445a18e521f822cdc31b06323a922c6c6410e2516262428b828aeb494c37c8dda86a32b54566835115d915865a08b1106a22e222abd35d1a45151699d82d4827f1b3409f44db806634aa25acf13224e3e6496490e289632c9c5f58ef109d243b2236c1cb184510e62eb85e30de202620e1c01703861272198d15d06623ce21f1c3eb04ca45bc6bf82d487bf003c12143a580660fac1d2835f15310e960008627153d0e3e0008a9c86eb192c987429f8f3e4cec1d286412a39090e0008aa2834f0dd45434009806611240d38243001213e437d954d05ea0a7a121c38f029a090a1c7c03300120e3c224954c871f090ca0981a70012132417a84490ee630747b490af0f7e36c401a8001087217449df42f588ea25f2121c0330485092685b90b50cf2049a121c2430e2e002427f9321034e090c12486af0939092600481a704861c5c27f9545049200cc4d48ad718bd09261218009034e1c5c27c86fb053d090e121802f0012090c28085050eca069c55e84fb0082093417a801b00b6016439c891b0492297453f8a6d07be427c84e874121350bd60048243008201f4126807306d22442121c243034e26f437d8c65157a20dc6e742438892)) (q (ReplayFast.packedGroup 6 0x6bc51a43ab83c24bac00b89090acd08066bb8c5e833f08040cf4367802e0b5c95a8d1486af46ac883434b816e0da49b14313862639ca1a4c60905f106c62fd81b0868b00fca6b428d84b20a3219fc635084d0ca6254841521890c4e20e84051ce10bce00b86fc85cb123465441ed8652046639883ef063a0c1c7a040cb802a052c0f6401580ae113400a93eb02321d940c6814d016e0d7c8fb932107a600cc63d84490aaa032c08d411980ae005405b844d27d631eca73818d197205341af91f726420f4c01980cb0892046a065c80107b235aa00ac03300ae0d7c2269321002a127408c926b087626cc21640158196015c1af91f7023249ac0198017008e16e464383191a560fac77d82a925e60f9c4f58d45003a04c400a40cb80ae0d7c8fb811924d600cc22480cb190e16e2065c0330632124c69540578892015c025804102ad015e17280cb02321134019801709921c5c7f1850502aa055c02b8131009a01f46c4823f06323e44817918d1e09032e08c926b089a4c84019801705ca329438b8fe3241e27ac2828a9302aa0e7c0ab890907ae015c0988559009a362406587b7068a2cac35c8afd0ed22c72172d2f30e2d046619f804b016e0b9408c833f0a0a1c5a08cc33f01f20d74179804b06be47dc0198119062606a219fc44d067e3fa41a4871706be20dc28582e10b690d267f48cbc867f0cfc1af894c867f00cc0e492c10082127a130c033016e052c1e14209803a01cc3dd8261077d0586104820b044a058219ec85f0366326a195c4ef0ee5092e1258e6f1bd613a473442cb849e0b2a18cc4750a0d092e125886c859719541ab8f78832334747c740a1814206445ac834a84a30eb43238772848f06bc2da4217937a4f0a0fac5412876160c2b289d6836f19e4840418f85aa483c25c413b803a04ec19f411b80da026c12a811a82575224850411b823605340958033031e0144132412b831e4fac8fb81b703ea295410b8a671b6204ac7e391131f1e444425182a30e861aac3c7832b0ce6441426984410ec9085e52a93eb099214043b2821708d202dc29f8c04842f36c452a420192460f2a0fad3eb03ea002412841f598f60a7405b83e8836f526c52a93eb1b6254942c8862907d1063e08d81b7029a4fac27d84c9195a110c6ca818e836f046c656804b22c2175c0db811b009645842eb81f504024cec9f58217029a02dc2268a892a8a16ea100c33d031a25520fac11b03ea1a0c529946d089a549453341f5809645842eb8cad036f00cc05b912d232a01fc683835910ce08f208dd3eb0e2e4fac0178b4a80db026c12a811b00da4fac0db800b222607d4264850109f6443c884868d05a6444435e88a30fce501488991110bfa3e3c18c820083eb01b49f59113036e002c60982d30e2e0ef20dbc06d222205340c68683072639cc0b3c3491ac501b605b806d0e06012c9f582d3029606340b391610a2a175c0db91ad1a421134a9241b7aa7636520b3c04b0242059c8d6920923260194311878515ae30641d2416782421404a9281f500960d9c34183ab044e218c0158085047501b69f581f50066059c52a81b7195a09741ac868316262a64912822700da176c9e3809f122101b620e806c836f059c52a862f00b205249f58143009a012c123851d140d059e9f591fd27d61c5ca4d80b727d6012c656814502960d7c1ae818d12aa297c8a984c90a0204840db83ff07660a4416583130c9a17bc0b342cb8392218c16541b7a48e06da129c72f12d907b69f587168237095404d811b280a4fac20e81ed029a1a0c1328e8314a507b638b82d304c629520f5c5a904c506c62fa8f928237026c08d93eb2225046e04d811b280a07b40f5818d1f8e40b47c79109222217dc30a868f079206c40a68e7f04a61f7443e8635088244120d8c1b1221107b67e3861503da44440c69109009602dc17285010363443c0d884432209046e354809b02361c5c169800b077b302c7c7411b809a046a1d5c219173e1404a92431384760d74628425581365004a21823f0842026a0c5c0331131044e0218a0681eb0504410877081371a0c0c581ef0136435c65f85f501ea095418982a704ea0aa47ba908b19d609c4075823f029a3ba4a70831d02250c4e0f788c703150b6e3fa815084ab07bc0a08a5304ae399a07ac09b197e414c07a82ab21160c4c58840f5a0a609540c58cbf055e3dd407a8ee911921f843ff82da86930aa446340f59eea414c12a818b01ea0c6417f90d920361a6c8a88cbf28f6294a07ac0431eea414c12a818b03de00cc00b80010d261f748ba83ab069209a4131805b04520b243a690d301ea03dc3848b1312aa474c1974349a0a609541a4418b80660ef47ba818b211611c427f905288e30ef40c5908b1eea00cc2388ee9063a4bba238c3bd0136062c56f908b08e200cc9778f7503de00cc00b83052036296407c836504c9062e1de90d708e207bc0c5860d04ba17a2306c09b05523fac0e28fbc8317435c04d82a91fd618dc1de8f75197e11c411f81ef0002414c134805b17e600ec18b82ff1dd2062c80d44778f6a1dec3fd43bd81360ef4155908a877b11c401992ef06260ef48294313862a0c4c86c84771dd113fe18892ee88e307bc41081a506910eae157809b000209dc0448feb10c2432a1a4ccbf14a50b1601994fc8137435c3418392809b) (q (ReplayFast.packedGroup 6 0x36042ee86ed025e14cc0048b350a3e325a014c0e5002e1c5c05a802f1066128454980290e9d005e08b80e5005e25341cf803f0b8600cc03b860b1b6e034c00b9225011220cc8ae94fb05d214fc00540898b8600fc01780e5073e253408b80770c1636dc00b809101a602d4019808911860dd417940178066005c39a801311aa2f941b2409181a600bc072803f016a01dc6db85d30c16045c039839f0b8600cc00b86d91a321eb48fa8ced0cae23c41f98697012206b2069c1170922045ca5f802f01ca00fc03b8db70ba60e7c676809101ad01de08b80b501ca00bc1cf85c3006600040b9807702d64b3c53494bf0d064d7407088c3269e2364005898901ae304c069809082e7045c03980b501ca00bc4a6803f0b863b2415e82c3064e23d42e9827503e2192a03bd22525de2af403b800b126614fc41994fa822f02d4072802f129a170c0d2803f00661bdc108845f022a13c41f4817514d223d423240e58b8600bc01f803304be2f9c6dd9413029e045c1a283af0bb6127c1b0935101c9045e2e1802f007e00cc12f8be71b76504c0a781470a960d142ed849f293203960c285510c2d02d605a82ab289102261748933001501ee0a0803302be03840448a230eca4bbca7e88c702e601ea044c14104c6548c31181f30282036c0449231049a039422e8117095e1b4c67a82710bf1045ea91814101b607cc1cf8089255a188c98792310b1a04dc0708ba529de07b41208b130016189c2b040e58066050403c815f03e6319466a80db0112188c98792310b1a548c41980e1047e016c1268d8901d6041425780e51a0e07b414882411316002c6148f8f221e3c0c08b856f0fb507ce0a080db01124c3c90440898282036c044824d04c6548c0f984eb0a121824224865e83e7050406d808915261b6206dd33b04c50226419802980b600a436c87ad09ea09241f8402998ca1a6402d824d005236dc31f860b2a26483c7f18ccf09ea12bc1b2821f04fe0e22014c05b03e600a43e98088805300cc005800101b600a43e9883703da53f2124c5210a464d84257805b049a53dc47d827b007609c44f1875f01c20ab41cd824884f7016ca7b8089234a118c493803b125a0ab210fc033093a12dc227408980b60224a91826311f5022641b808900b6087c36c84af11f6098c1388d6e843f148441b808903da319410f86d304820f1c3a9875718fa19bc0be804e84831d44038421f849a1a6441b808907ca016c36d85f1095e23ec1318bb106ca0a146b74089894228746678fe3241e319434c805b0066093410f8db7007e182ca8984f5095e00ac13f8389093a0224227421f8942333c02d803303da53f40f9c24d00762b7c156802b095e087a0dbc4fd04f501460db805108923952028c0511c0a093c0008e61036e00843f091b5087e522472c40519cc2000433c80511c4a0a9c04b8a9e80a300cc0288e610cf200043b981b70896112472f8e5509da343c67b41b7874e396a0bbc68314a5039e9f591ce81c74bac19a4095879e0a1c0f992eb012a0ebc0bb8241051e243437b803b002e2354071800f127e06dc3c5930d176e247c28c83ef179e04443184095a2fa1d54975809502ee24fc0f987a105720dac07382370022006c9ae834685734bac00b80470892168c97941778572238c0bb42b9836e003c0f992eb075e1064486828f08ae155a147c3a30e5a2fa20bbc1f3036e0d843d0918b127e0a3c2eb82b924622fa439682d507e205dc16e42b98f42462c975809506c20b7416a428f836e1e848c5893f03e64bac00b917d012a1a0c24a840706660d849ae869905ba1492120d2eb02d61bdc9b141f3a61a2c040dbc06302f24dbca734139a64e1b64751828e816b0aac8b7803300a2025c6d180b507de000454f948b089610fc0db82b903e60e4c82d9069006e09044159175061e04e47ed430f855600cc1ef843285730e4c84241f380660aac05a809700022a7ca45844b22de011421f81b700a20fbc3a0905b20d200dc120882b22ea04e47ed83c929fa0c3c80441398002218415782b8816b0aac01980450272003c05a413983e60e141558327000247bc12d8097008a00cc6e882b913120f2409c894a870b0aac3ea41f3855600cc022805103e60e141d9809d1a110e1601982ab001e011405ac0b5010610cc04b84c086a300044e2409381264cd218dc4c301a21eda17bc4491ed2002455a42bb87a6473a13dc0fb098d080e00482018066179208acabd0635035e03992eb002e01e404f802b0d06112c21f848d26ba52fc23a80e102d64b3c9a78b010d0204543838cc50c9623b42b6820101ae0aa41c285d522a2142436c83bc8403192c0d692fb170e0c44101411580a210cc155864b073e0e0a070c0e11b9a26f2070c683091a088c07087ed0bc6178465495231aba01e4039816b25d6005c98694bf04c636b417b82010c8e23b415d827b070203e408a420180122d7a070c48d0fda178c2f08ca9026e088ca9182011aba01e4039800102d64b3c97580691312045c9868263297e1db417b80e1022a05240458574822b548c6ae930d0fda32a41008115129a461a08ac7ad297e187c09b807900e605ac3d78529106e0e041158dc881c34bac07080170896231c21f835105ae02e408a42f7802e0eb415288ed070a2bd417b810502f505ae975816a8793311c8af43bd8a22) (ReplayFast.packedGroup 6 0x19e12483eb00ce038c1d1817281c7007c00981d500ce05d41aa838701c605cc3d0827b03ea047c1718b45102220749aa83a7046e0692071c01303aa007c0ba80ef070e0eb413d816301c61b7c92e86290669038e13d944f0932075c19a930d08b60f042c080e480cf004c0ba80ef01c61e5435a801f06aa0ee40ea81d70dce048c45688a710b2211c29b8d3b066a48543d482410cba211403384750e4216fc2bc80e4824714dc9b940e3803e03bc0ea835501c6485c34340ef896e093200fc01f0b4a272a00fc01f03aa02940ee83350026295429f80ef02462932077c3c501dd048e0098a550f3628cc1e88683091a2922052d2cf03a9007e0ea817f002629541a68361014a295c35a8795003e1b7c088857303a2010c0a584370786177c90a8a4d066a0774091401f814a295c0ea801f0207004c52a834d01c7532c19a40a5802607541b08a55070e0fac1d18a4302c64ae4071925d0dbe513c526845b261a0f042c08a4e802704940ea85a5027e04941f58013070e07e411082a719fa31eca23829d057e1b043c44013802608cc09f83eb014a1c340ac83e705520eb405881a909921ccc08188c705a9040e26483eb016208cc09f812502820d749a78c9f17be06940818a530cf20c920d4d28b027e1c3411981250b6a1b443648d491a8a066c01381c117de12740f74159824a08cc23e803b0401029609284db002608cc09f83eb014a056461c85b50a1a06a415380451a8a352494584af0a6a49bc1de41a989b606a45674159814a0fac15482ab0162112c0ac85b50a1a07fc468863308163bea0ffc7e9020a2f7a0acc2cb09620b0c30d40a58a22091a009c13f029a010c00980fb06ba04a4431823305aa0b1c6294013827e053411982d51ace049409f814d02b249fc0fc870d04660b5402183eb00260f5c05282c7232a0fd2052c3eb057e09d4052847c82b308cc16a812507d6511c0ff81590b821e7c18c82be83ff511c63d823305aa04941f591c12516454c13a845303fd0ef62258dd482b31c4463d94470de6056218cc27503fd08ce09f835d046604fc0928015029e110c224846f06320c4a161c67b14a508ce09280cb22a647040928141046613742d98d7e846704940d28a5328ce005496084db03c20b0c4e582c7022216d2118c43b0ece13720ffc403075a11f209fd20f07d608c4945827923821c5c09f81ff04f208cc1de41ff84624704337812522a613b40ff88fa89db055c06582d484631c5c1f58fe3241e08c43d386eb0bd61f7c13c813f077b0ef411a4231824a13747f1823102822e14a9182c284633f8c09281ef019608c40ab447d84ae11f21ecc3d9138d11f652986791566307212bc25700a10d5e1e98255002e113488a8f9108fa15243f091b51362110c0008356842316241084107820e00aa275c0b7140e00ac07b8d4a89cb1b3414a8cef05a9134e0888772806700cc35244c3860a3afa096c4a9085a1a94199812d0565109633e9470807f10943c14033806600fa260c03313090c66019831882c310940b0436780660d9a129c42504a503d601980f48973109432f4295884a0a5225bc0330c0912a60198640894700cc30344a18066195a236c42508d9127e0198d7086cb10941b244198066106208fc033023d0cc6212833085eb00cc17a4199884a066224ec0330d39070e01981c284db00cc13641cd8066073224bc03309c90e76212839c847300cc11c434b80660d2a1f3c42507cd07e601981f8835300cc0d441a180660682137c03304dd124621287f8866b00cc19a447980661c72238c03308f111a621285c48827109420942078066081a0bdc42502f5119621288ec830700cc0c1445f806618e222ec03319bd1106019868480ab00cc02a4433884a1a8a218c033148d04fe212813e85af109416b442d80663602213c4251665108621289a4878700cc1e14407884a1cda201c0330c790fce019882287cb00cc51543df80661f3a1ecc03312d10f5e2128bfe8797109420141dd806607720e9c03303a5075e01981d6879310945e143c7884a1d321dec4250a9d0ebe2128430874f00cca6a439f884a24ea1c4c42512690e16019849e83c700cc0f14375884a24ba159c03305650d1e0199502868b00cca7d433380664892187c42511f90bce019936285bb109448842b9884a239a147c4250e4d0a1e21288d4850b00cc4c1402b884a00aa13fc03312d509ee019899084e310942f8424d80662572124c03312fd09060198994843f00cc4df42118066267a0fac033131d07ce019896083e300cc4e141ed806626020c2c033133905d601989a082e700cc4d14117806626e2072c0331335034e46381ee816b07d4539858314dd02463b2930f017e14b203bc6190c761872026d46308221eca01fc1830e1619040888808805311240264017802e03947f187171b6e4ec4017803f016a174c30585c3129a0b0c1cf803325de060c01481e71af21e9c00a86f11aee125c0d6838b0c8100a601980e50b8600bc4a680171fc60b0c01487171b6e4ec4a81803f0ba6060c97794fb0a6601dc9b686cf1aee304c385811128c501de00b80e51fc61c5c6db93b1005e00fc05a85d30c16170c01980770cae022600481ac80ef00a401780e5007e02d400b87171b6e174c30585c3129a3f8c161880f022e00cc1ee80e10566060ca8194fb0cae)))) (q (q (ReplayFast.packedGroup 6 0x560a78014812702740498012813304c45b1409382f200fc36386cd0d9e02649878da3241e030c1ed93210d8e1b3436780990dea10e4907879f02fa05cc0f7403f8d8e1b3401f80ff01261d4c3ad879f088e03741c480a70de6058a07fc75b012617fc3a9844d01261d6c0d680c38f3e15a43f68d770315024e36386cd012606540b6830f0f0a1b3c06180dd8b1e1372061c18906be0262049c6cd0ea61e7c32886b10eb61b1c00780dd012606d43fe823902ad024e2c787530f3e029c37980c3001e2c2c358855f0232024a06ec7530f3e029c37980c3001e1ac432880ff0eb61b3c06e83811616157c049858f02332d3c29785850ab9030e3a9879f014e1bc432886b10eb61b1c36680c305e2055408c818f802e055a0aac6cf0ea6194400780930f3e1ac4366875b018606d405386f10d8e0bc437989f9089a3e5c8ca81550ea61e7c05386f30de21944272818e82ab005c0aa800b0a5e163c5a7415586220bf47a68f45099a3d2a06ec1bd038e07240aa819323f1030e36687530f3e029c1cf86b10eb61b1c00780c30ffa0a0c22040938d9a1b3c007879f033606a40dd80930eb603744fb8b49072a06d454b40dd81261d6c0cd879f0376029c36786f30ca21ac400780dd089a2d7a06ec44d0346465406e41a3869e055c03980dd81ba06b2049c51b0d9a066c3cf81bb014e1b3c37986f10ca21ac40d486c7001e1d8c1c380d1037e0d3c0498157002e01cc06e83db0b4d024e0848f97232a0734049826d0d662da40d181d1239621c424285b683a32d942998b68839b1564129803d23f106fe00786cf037e46540cd879f0376194405386f301ba4fac66241bf8d9e066c3cf81bb0ca2029c36681570de61bc40df8011008233bc66241bf82ae458448041bb8d9e1b1c366816d032a1a9a0dac6b1014e0eec13e839e83531b3c58441a396d22d9c5ae89f683371b3414786cf002652fc1af86a70452031a0cbc0230b5d02e657b80b883171b3414a406f81a201ba0aec06302b9039e0e780e683131a0c0ea41858c1206fa0bac0b7037505be00d829882bf00741df41598026323a09ec13d003d03fe07c86ee81d702dc3f240e780be0622002c4d5000903860098206815f1bfc1984061844e0182054c66f0cda13744c6409d86be004a044c7eb065a0c8465340798166015e1f5805706b20d7c04481a300f2027405780a901c2481410d40e187d61a0c193930d00020e6c02887730812038448b909b22de3bbc13240e180a210544ec856b0d42025c22480e8815302bc04e807907d60224193930d0ce608fc00080b7073601448e7841d01ce02a424d82f7216e129485c40af879e022204ec0890d06112c1f58057028e053403c80ff083101e602b83eb01121a0c9ae94bf064e4c341af81a3047e00041d983a9016e05bc24680af04be0974039807908960274224843f075600ac66a836723ba03ac67c80e10992009c1809491009a1c1c1f693c081c32b0436c847e815f015c1f580890d0612341d48327261a0ecc3398359047e025c04e8449015e09942489523041a09bc1b6944d16320abc16d4089874a015e1f580e10112031c11487d3064e0564007879f0b1a1df402b8387018612fc14183ba80af022419383eb018e038411481590b1a1df4113829f27620b140008a9f00ae033c0af8173291607bc065916f063505ce0e684dd082610bc3b3415fa61e073460e405783ce18ac02b81ac82b3022419393b1058a000454f87d5048605644ed839b08f219f433c815f03ce28743d38057241e058e0d685c7239d057e000838f0ae2206c95d90bb0d762a6c2bf81e282b302241f587d5064e4ec41628001153e02dc05181e102be0e5c0cb8cff183902260008aa102c6038449f808902ae02dc0ac416380022aea070c32701c207843eb844118764c34044815987d6055c13483b3260a1b8a070c3eb01c22e148fc826904ce23349e1916f05a903863eb808987d60c9c070816b261a0ecc1cd8088827f1a9421686b50665048e24384830309047e0da881281db002c0768302820725641408ea081eb2a4c99d40ef92ae0c4a072c66f0fed038e4ab84dd02360f4c6ea40c784c6005c13340b985ee3d8a05acadf0225019e00f83eb017209ac13a82a900ce294c1ec82df183a112c21f8679016a42ea033c0b904d60fac00f82750d0611d44e382a70552112400980670f5a115c700801d0b620a845ee4067817209ac1f5801f04ea1a0c23a89c707d20a9c15484490cca46cc0338013018e0d849b3811308960cac2878a4a818f288c51280430532281a05cc0b90d06007c05c928d038211240e483eb0162112c21f88c7070a0ca405ac5bb016a02f666080bc8173294c0098c6e814b240c176820f0335019e00f83eb018e09dc945928d03a6007c06383eb04ee4a3494588c709ba165c189401f80ce007c0d28821034a243416a401f83aa025452b80a509ce007c1f581030166272a033c8e303a9007e033801f05a20b3452986830892038c033801f059a0b44529801314aa02e403492cf1bf20cd2071c0f505a9007e009817504fe062c071873b003e139c1aa80e516aa05ac1ef40e5834a20848fb87f30a8d038e13f818b012a05ca033c24903aa1a0c0338a33002608742468ae1017601ac6fc4067814a0cd200fc4e707d602cc00f8067059a004c576862d003d) (q (ReplayFast.packedGroup 6 0x25403180eb11c6144204ac0eb0d060254038848d089222ac16a86952a460692031c0eb01ae00bc02180b7029605140318129086a03ec34184490aea112c267864d1611018e06b807100c60d840ba8043024233cc038801e81d7035c04a807101d6010c0ba806306c21b64090811880c7010c3d2806302ba15ec8c4826081d7049403892c101d603c404a87ad012a01c4341844905aa339c00f88c725960aa46c1411999e6007a078c1250231009e99d80270591035e341848d08920dac04bd52305a901c6038816b01ae03c4155809681e301c413486830892018c04a813681af01c4341844900c6025406b813704d1035e03880c70d06035c2248063012a025c153802f002e1b64246844b2a4612ec2cc407180f21a0c224844b092a035c0318095297e01c400b809705560a9c01786d90266245c167811f161229ec5054071825e053401d8683025e106404f8291087e1124225848d092a035c0318095297e01cc1b282d70db203c41458ca9096a04ec2088071174a23e2097c12f0d05035e341813d005e035c097c265089204ba06bc683027a112403180950696053406b413d827a1a0c031809502c6015c22480d682c704f40b1816500ae03c612e80950d06051c0a7807908921474078864b091a344c02a416585ca1a0a0b1d35d004e015c0aac09f06c904f634184490d06123434180630896025416a85112992548c3058264826f035c02b41338c8e0dfc6768511097504be77782d481e301e437084690c950236046849e81bb0004413407d99e2007a002c00d000a01f41098f5520b633140a0826310ba548c8288451010f18d412780010526317203ec017000900360028017000a04bc22480dd001901d603e89ef12ad003612a84430236419431a8f5900160fbc01a80f102fe021c28b87dd001a1c0c169813320d6134403a4133830a1cec3c34075a0ca002c06a8c65033a417c835851320dd00367ac83ef006a4194078817f010e145c3ee80070c6a17d40058133080a417c3c680d50d1241cc6158075278221e41bb800d20d641bc2798acb1749021e148808705e504ce02084c909d24bcc83940f187de002c09b80f109c6113483740f187de03c483981330e820d5a078cf5907de00d42fa80f1000250fa09bcf5907de17d4005870305a61824226906f094e138c00482f920061edc62540f1835603c4632906a82671aa47ac83ef18561732098c32307dd04be224907101bb105c00540d580b601049ba8c650c124bcc4a686fb097236ca002c0051c9203542248e4280a717d42d0913e800b001472884750cee04ca002c00501aa5014721400581ba393c72880510e8e014c72985fd000a00bc09b83ef1c46060414d8c0f112621ac098800a800b014c72980d51c8639440978e4701ba393c0288e03094e0a8c1f78005031a392a09bc0d505ce390a029ce51025e391c06e8e4f00a211d409b83ef094e380c0298e23054e1a0c1a840539ca203747278051025e391c2fa87470b920a6c32980531c620d8c725810508ad04de23a8e510cee00bc099c26926fe05da098c4e10aed04be06a84431c85037606a844d1c850356208800a817719e467b4091808615d2035c0910c5203540358b11050a01e44f481db162a1e5c16c8a370122037432c80bb08a2079c09793210f4e1f0c1af857915f604cc9078b0d0d3e1c840b2874f13be2c2a097cb15026204bc06e8b0916261b64a4f853d0896449a098c09101ba2c24142806b1622035424092b7162a526c58986d9293e0eda097c09101ba2c2403c89e90ae618a458a40ff86be287206ec0dd0b16024206ec0dd012301ac04840dd81ba01ac3138b1081bb4c8458940d5960e035403585f30121035603593cb162101ae967868300022a1423a8b0f050a02cc225844913d203fc588809500c6123458a8b0702d215c497e80d515fe21bc034806b107e28dc06e8b0106521a041ee92fb25be2b3207fc6730121037603c80dd0d06024206ecb0f01220e1c4f4809500c60eb4589853f17da2c3421f92a881ab0a14031848d16262c1c05d8df881232c4458783e5058a1a9404888c704ea2bfc26b89e902d204f2048cb0f09b60b14352815501fe01a406a8b0b026e02441f189e881230a1458784db058a1a940aa80ff10a203741f284310b7a21bc41f8069162202440d09339160e137469883fd0136011c2329395162a15c42268a8881232c441428b0f09b60b14352815501fe0354585874f026e214406e83e5086216f443891cb10de216c41f8aff02d22c540978b0709ba316c698841f07fa026c0238091161a0ebc3724091961e30c41c3844d012104be0988b0e81ab0a1458784db058a1a940aa80ff01ba03545888953160e30dc99c84d726d22bec1da89e9092e04bc4628b0c82ab14fc472853916261bcc584835f004e11b44fa87ba81ff1a9416280ff160e4ce4945826b02aa135c4f4415595fe2c441f28b0f15e204f658a80c3279504c69b48767092e107c58685650e490466332813c81ff0a141f28b0f01ba10c42de88750f824f4206ec79b0f322c4c58a80c3813a029e01f87168127004c1af848f007f00fc04988bf002500fe05386cd008a085401f879f06be483c3b140a78d9a01148af821501261b1c367800f0f3e03443aa80a7232a0d7c063926b17162e1448c40a78d9a011410a80930f21) (ReplayFast.packedGroup 6 0x98a01cc039008a3e3c2218c65080a3e0437d80d508de005405d404580de5144022406f80ea046a022cf9500763a7403a809b04aa04647c784e90e0a047c20283571f02157c02d95250a161a2402f80d7095e12ac015806f010a020c2b2859d008901d61e981908037011c22e81e107910046008801b00e60dd2012c58f0049018e2438483043d013e6378118804b009420b844d0073104404d4025889a11143ad873b0072013c2068039211e433487282a3004a02c4067404f881a3de2012c63508a218048c0888b112a001c3f3916d227e08fc0668063004900e604d910521523e3c8888039054618d43c3823f009d0096012878708363832031c06300e902a603180a881c7018c071401580c60052096c063027d04a603182308197018c065412780c612a2092c063094502ae03180aa823f018c5b5411980c6294a08bc063072504460318a9e820f018c108410180c6070a067c063019d03c6031818281df018c09340e180c6323206bc0630ba1034e03181588183018c1a240bb80c60cca052c06315d5024603181f08113018c0f6407f80c6279a037c06317a9017e0318bda808b018c510403380c6045a017c02f008a010c05b814502960534090851d005601bc164805f04ca007c15e857d006501169f580b700fe073c0e0814d008901be9f582d4808b0b540488cea806f00a4156400f81621654918800f03b2007a007c00f005200ce03181f908f900a603182ab0052024c01982a7008a027ca6885950c161b2c918930f00de022415f80a508b200dc31484f9018a255c1eb82190c4102960378443002e33aa044c04527761b2c305825b0112110c0f7862304e210bca91408980c61b2c01b8629018a188c077406f80c600a415580330b2a48c402294d127761b2c305809f0126003c153843f006e0224117822d04b208a42d5806f09521a940c182e905660e2c4034089a9a2182c3658595246200dc98793bb01260afc031833308ea1aa40078625073a0d1c044848b068a09b4063834d1171022624c808180c6137201bc28f0c8609c2014c2a7008a0aac01b809f016600a404080630416057c2508647005608a40444081805202cc016c06307e500a601680a5005200dc15382ab0522031c12d80510e7a19e42fa841501363f7c21f8cdb2112222c0409175000e4fec7fd8409055e114410b9086805b00a401b82a70556096412f80bb00a200b420a8fdf038a3eba05dc063008a00dc10580b304b21282052c063016600a401b820b008a0aac05d82590942029205dc017005e055a052c47504be329a016c415005902262328088805300a40528063006e082c15382ab005e44bc0ab92c10f220304262812c814b00a401b82a7055600bc052844d0176018c897920525124c84608812c817700dc3448063089a00cc017850b014a02ec10c84af095a018c22680a5006e082c02282ab088611242108957033e10b205dc063089a00cc017850b006e082c02282ab017611d44ab8443087a35a42b140bb889a0aac01780b3089244448548f03221e444c1908948814b0aac15380372516082c0198045005e02946b68259045611340318449162a13040cf40a580c600dc153815f055600a410580450892027c059802b118e040457c84a10c8e08a4044d2cd25fe09c201bd1f7003e088401982a7008a0aac017803719fa035c2eb80a50a1e00bc00b844b0111029608291b3106e2f7c45a8855014900de03180d3054e088401984c9055600bc14884db11c207f41848307006e42fc05d8fe681a7035c03180d281af018c26d40d382b21ad422f40338166018c069860b054e0114155802f013e03c404980d7020e1b6c34c869b01c22fec2a9803281c3018c019815f050e0382083c22101a503c606980452776018c0698545055600bc04f82a7008a544c36c82450d3200cc0af828706be038600b923d020d035e049860b01ad034e06980b3005e018c0ac85b509b61adc0fe81111396018c4ff82d903e5034e03180e101660a9c02282ab005e082c069825901d60afc92884a101e2047c5b581190896307208fd49f171a1adc58a40f1a17e3f9c0e28fb881d7018c0c186a70666207c35240d380c6005c15580e101660a9c017923d119e034c3538033272a047a069c0b301a60a9c155802f22f21dfc928838304a2191c0788449089603aa078d0af0c264112070c0f10025034e0318125055600bc069800f012603843528183103e0cca070c063054e4a2c097895681a7038409282a7008a0aac01780b3023e082c23a916101a5047e03186a507e6134c0c140e18166018c01782ab054e049400f8129025e038415780450522027c0998403217e3f9c33d91f7023e425422287ef214d04ce26c91f700c6007c1be928b002604cc15f828d120619f42b086d48267007c23a866d02e104be15584228253018c153801f2516255a092c063054e04a435340eb81d60492094d28b08e1049603180f105561d94353811902c228d43a28b6e8233018c15386a725162dac1058045055600bc12c87cb098a0afc5ef88c10c9207243ec877f032e156c33c8587217503c601780170f2103ae155802f023e0aac3b282a7005e02cc25d40d7a4061b6a04ac30511c1015602a86e080fb0a042cd8fa080e30134383830b120a330a031c06300e200ec48685b100f9018e0758645079e))) (q (ReplayFast.packedGroup 6 0xda401b80b3030e13240a484c7046a0f842d880f7007e04e415a806e804b000c035800d03f600940498009089246c420b8492804b000c0fd806b001a104460a4015801a000c03581fb07ee053489b400d801a00540db803d086a140c700939d005e03e4001834b06d202dc0a48037282a16b200ac015001a006402092f3033a112422180bd00d6000c004831d28ce00940168417080a3bf477a808708a21bea016cf031e163c4c77f80870a8611ec019402580ee3c5200ac00d000607ec00a804f0ee601340a0814f028e015c1ac851d006e01e429587c9106e32f413a80e7011a01540168025089d013e0fd800d19aa00ec001800100d6022418e943f040606b459a87e1236a053c02b8359006e1f2441b8cbd04ea039c046812b215900560358003014607ec1f7831d085631d4822844b00f5003600a800300d601a402783d300120c440a6800c809f005401e84350992000c000806b01120da4089814d030e01cc4f88114802b000c03584b303f602240008009014a0bbc6dc87730646103422590ae8007000c00a800707a601ac03493eb029a072c0024007828605340034019817e00fc4f5401583f602240358003009e006400a844918ca0104000807528ce01f408c811104ba0aa42a980111086105c75a81c51d5901d62fd81fb011201ac001804f00320054224844300020c2ca1f80750fc2045c33c91b5055246ac66d8fce80fb286403bc4171e0d01d650c84172061005600a8348809f0064035808903f6013c1ad81170cf2046412e807103fa0c3475482a9038a1152038c3230e29013e00c800300d60224224844d004204641ac8837004f142c170811e8043109419194668033000c00c808903f601ac03b86790232045c03483d3000a0a04632809902a90066001806b00d20f4c0028281062e03444f58349241e1a6c52280ad0ab23f8c4a681350b3e069c221844922ee0bd4a3380ef1e09000e000806b011207ec001814d003202744838027004203643f091b5030e03a42648ab711d6137c49c40278006015c00c814d00d607ec038814104ba30b415488c700220ac4759830b1f990066001814f000202240fd8057013a0064068869b0db2291426482fb055223ec1ac825d1392112c2c580910182061c04d864f0a7e017a00cc1fb02b6000c04e8057028e053c0a680010112147415480190042061c1ea87e1096201d40dc40198112009c02783651686041400c811e804f01ac33c8ef106460e42001c387000201ac0448003004e02dc0a4805706d202ac03e81b7142e15f4042818709921b6431483a30122030409380bb285e03c2042c06b011201a400282ff2046407c80e90210cf2013c26582b9023d01f603581cb010a0f1c03e40ab83f6009c0a4805706d202dc01e8003002649ac03982b9078e483c03e803f075a1ccc2758275176101f6000806b011207ec0e583cd019d009e001806b0112015c03e804f018e02ac1fd82a9023a009a074c0010112172c0c3873b155d02ae0358069101a001203ec1fb000601ac086803f0026015c06382a901d204741fd8027902a0fbc18590008007000c0a1800786d203e401e843502920b742d6805901e5000e000808903f601f4068869b026a015c15480ab0db21eb4264859f0122007c5d880c70682061c048801f018e01ac0348005062e3acc778867900ae00ec000808902a2027c4458895004e001c3f381ef0a2e10fc0408003067e3b9a055c07d01a2015c15480e90026031c000808903f6061c04f80b309920d941d6873305d62ec46b7928b015607ba074c70300ae01ac0348005062e3bc475986370cf2000404485cf02a202cc28b888b04a2000c139407d800201ac044806903f6056c140807d07de001402b82ef064650fc84187e1236a0aa42258fdd185619ec0a840d983f6104450c409383f6024a066ce01125a4522061c06b00d2001418882ff201902960fd882481470c440664091a516231c048409381260c74074409389861dca044c23f121a069203fc1bd039248141a98514802301fc008808915c500460529317012601fc3d380a50492007c0f387c306be17cc0088ad50bd62b841f8920d0e9e2b92049c07f003e14f42988aed01fe2b92044c1310bda2bb203fc13700fe030c577407f803e2ba412480a509121e740998089070e1cec03f83a113ca15c497e88712396024c084879100d20cf2049c73b02660224574807f074201ac12480a5091228c44f2408995d2022412480a50912077c39d807f026e007c03580a313ca15c41cc92fd14624a8443a810903661f0406c80690f2102260528aef01264c5a03fcaef024e04ec097808900fe12140b4412f824e04f409789e4827b049c126848302d104ee0598132826f04c4576413380022a02098c627014904be24481688207040c005410182420404213411b82360e32079c37101e64d4a091c41d00a1046e0368c2a820f0c2c71e40e18246041a069c0d30e06038206bc30b1c71033e51d85e7147d024604081ee80c7105420e8cc280bf018c02f84850121033618b877280fb01f47af813121090236233808c816309d401b4085801601a400283d300b6324a041c0d3017608941a140758cf212c2022c3a3025900e6022800100ea026c22693e318ca3e4ca288f8f1f22110c2648f8d007206c47c485372356150c214406f805e) (q (ReplayFast.packedGroup 6 0x2a002c0050002003401b8009000e4fac03786d9006601940454009800209940388041031a110c2248d94800f2b7c000800d029a015429d8364800b00a400980090002010c038803300d205340a18059000a01ac0a4818d000e0da4219852727d6003402a80ed010613da009c01500260004021820b054a012c00b8009001a019c1bc4013800200bc06340098002004c00c801d04164fd41528009009e0634144401d8032006e000801b008206340b3401b80ca010c0a6814906d2281c1e383cb023a0a240104019805200560f5800080270004021800d005e1b6406384fd0512013c090804c800300a4000400f85124cec00e817a80130a9400b800d04ce0b54455933b1ade013c01c8462800301ac0078015002600041328051001200642218d94801301446d7810b00110006009800f0002009400d86090192038200dc00f0002005412e8013008e003402d8147029e01e428e844300561134a9282f5018a00c464e806d095e142a00ac00f00d609a4000803b0026005430480c90089005620b81028027004c007c4490082006c1a6847500d608fc006825d0066051c0a780790a3a0d942258035120e1aa400a808104da00c4230805d004e1b84672800f08d24c9c01f40158c52122c111854c801f00b429f8627001e008c23b8014806b041407382048037112413480c7007600cc06d809f089602bc06f807a8027018c01e840d00350036009835f001900ce01a801705a9002e0058c0300d20012006c00d00ea005c06386890f220b5402480f4801b014c4fa826900c2003406583690d12029c01a82dd046a013a006c0530d12029c7f1894d006608d4006405380a601d400b80c70d120b543c880490511014e13480c700e6014c13489f500ee01f406580450e2d01f60639543006901de13489f500ee032c022868880ef49ac13480c7006a0a24082815480eb032c0c740058016104400240458c121124221800101aa066417a403d881600f201cc2af00890006000803880e300041d8406d855e03aa033c2af02590046094801080c700040c840618412004202ec2af02490156000866a80a70abc14b405180020ffa027c8c70021013615b801080972ce40084041800207da01fc2af115100f60008ba0806b000438340338b260042018d1c1002100b615780c0804f0abc05d40258002507a011c0011e51008615a8010803f09e4008401d84ee004200dc0011ef100560008f3a801f00047cd400da2f20042004c0010172184420e810e8003000406940038626105c7394001800607ec134800100d6002400181fb001e00bc00681231a2d003e000806b002a07ec004841d182900060fd800300d60024000801b005e003c6b984111429003e017806b083a003a00dc00100d600740118411003500760fd800900c500060fd800300d600241e98001005e1124036841b082e2852000c05700d60094304801903f6000c1328009008e113422182a90166027c22480010452089c01584bd075a1d543ac807f1289000600c85fb000201ac001801d0616519c013801f003600846f28df71bde336c265884f232d009e00c81fb000600b200ec00100d608fc0048003004e007c6f38e37003a00d4029402783f6000c013402d84ca102420e8d631ded009e1328009081210746b19026804b17ec004800303f601c41ad88d1187a07f448e8030804700240018602804300240018df3061638ea00fc00900060fe200ec0090006035c6f8401b8012000c0838df4802b00240018051063a0c146f3400f8012000c0fd8a15082a536a006c009063e0252004c0d3001a00240fd800304d209940358015001e320c011801b1906007400483370f92000c01b80b106f629643fb823d0ca21eb4314844908d60bd4189401582ea00dc05a814b00c1003e00181fb0966048c087400d801207ec001826904ca1fa4035800d001e11242268021004d003e1b983370d361824068834919061b743878651003a0b1c5c5400d801207ec001826904ca0cdc628804b01f20034016400981a6002400a800f03f6000c6a787c90162015a007c06b0012000c0fd800f04ae0c7c6a3400f803e0fac004806b003e009405b80f9002a000c01b912d04ea003c16f91ce804b000c0fd84b304ae3b8433c8118803f0054004800303f6353c1328227003e4d4c42a8112803f00940354015803e005400181fb04ca296416a4025800607ec25982bb03d10036431823a80130024006935306de009494580f90006010c04b8bde804b00240068015005a009400f402da2a2178c628823d00ba08ea012c00303f6099200ac00303f609a400f400d801202dc00a800d066e002401781fb004a0ea464482ed0c1e2302012c337067203e419d802f008631cc21a8bdf10c6052c3bb808f115e0282006c00d0012000c160801502de027c0894015803e00361ac81fb000609a2004c003001a034434d8009002a009417c86c1034a04d40a983e303ce019a012c013002b00340fd80090d360344001826519060cdc5798023003a03f41b7801505f21b640f292c1080e02a48bc401580061e42006c00d0006037412581af081e112c2ec400d80d60034450841d06463bb2006c0031bd60c8c737400982ae000e034806b000600340128015005e00b4061800506220022016c025002a00bc01d800d0006000404481fb0696) (ReplayFast.packedGroup 3 0x15c069800100064fac0198005006e0004001802f018e010c99d952300ca188c06691a501ca3064aa180f701f60084007832f2a2d00160008003005e4fac00980328007000c000814d00520022001c00500061d940358001000e005c10584010015001e003826880070014314800100860054019800d029a01c400180e31826111c6658100801b00040028629002a00cc00680170416000c07184010876332c5c28472801b005401983d3000a01ac314800d00aa017c013801102350056014801c802700141d180c72676006c23182a51add00160148004801f010c144801f001d002e8e788ab062a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36747 : (runProg 6 (evenMask 217) (s36747,get4 s36747 0) p36747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h52 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7569,(R u1 Z3 1)⟩,⟨Z886,(R (R Z5146 u32 32) u96 96),Z886,Z886⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z6010 u108 108),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u49 Z2548 49),Z6751,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R Z7683 u118 118),(R u1 Z213 1)⟩,⟨Z1063,(R (R Z5316 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2040,Z6246,Z2040,Z2040⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6865,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4326 u32 32) u96 96),(R Z7792 u118 118),(R u65 Z449 65)⟩,⟨Z1291,(R Z5525 u90 90),Z1291,Z1291⟩,⟨Z2180,Z6464,Z2180,Z2180⟩,⟨Z3068,Z7152,Z3068,Z3068⟩⟩,⟨⟨Z690,Z4810,Z690,Z690⟩,⟨Z1496,(R (R Z5746 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2380,(R Z6596 u118 118),Z2380,Z2380⟩,⟨(R u127 Z3255 127),Z7258,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7593,(R u65 Z27 65)⟩,⟨Z940,Z5190,Z940,Z940⟩,⟨Z1885,Z6131,Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6778,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3848,Z7705,(R u70 Z284 70)⟩,⟨(R u24 Z1091 24),(R (R Z5371 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2084,(R Z6286 u118 118),Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z7048 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4532 u32 32) u96 96),Z7839,(R u76 Z489 76)⟩,⟨Z1307,(R Z5567 u90 90),Z1307,Z1307⟩,⟨Z2229,Z6502,Z2229,Z2229⟩,⟨(R u63 Z3127 63),Z7176,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4857 u32 32) u96 96),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1534,Z5834,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6636 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7292 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7633,(R u65 Z65 65)⟩,⟨(R u24 Z971 24),(R (R Z5236 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1955 102),Z6170,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2745 113),Z6817,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,Z7734,(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),Z5413,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,Z6334,Z2131,Z2131⟩,⟨Z2989,Z7098,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z557 79),Z4638,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1382,(R (R Z5605 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2295,Z6538,Z2295,Z2295⟩,⟨Z3194,Z7215,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z744 79),Z4900,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R Z2502 u108 108),(R Z6675 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3395,(R Z7360 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R Z7655 u108 108),(R u65 Z128 65)⟩,⟨(R Z1017 u88 88),Z5293,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2010,Z6207,Z2010,Z2010⟩,⟨(R u127 Z2837 127),(R Z6837 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z390 70),Z4190,Z7758,(R u70 Z390 70)⟩,⟨Z1235,(R (R Z5456 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2148,Z6422,Z2148,Z2148⟩,⟨Z3018,(R Z7126 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4757 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5730 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2349,(R Z6564 u118 118),Z2349,Z2349⟩,⟨Z3226,Z7237,Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5085,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1771 36),Z5872,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2530 113),Z6731,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,Z7437,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R Z7576 u118 118),(R u1 Z7 1)⟩,⟨Z902,Z5174,Z902,Z902⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6024 u118 118),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u113 Z2575 113),Z6755,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3794,Z7689,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1071,(R Z5336 u90 90),Z1071,Z1071⟩,⟨Z2050,Z6254,Z2050,Z2050⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z6876 u108 108) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z459,(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7818 u108 108),Z459⟩,⟨Z1295,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1295,Z1295⟩,⟨(R Z2184 u108 108),(R Z6474 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u52 Z3091 52),Z7157,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4821 u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1505,(R (R Z5750 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2384,Z6608,Z2384,Z2384⟩,⟨(R u127 Z3259 127),Z7265,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7604,(R u65 Z32 65)⟩,⟨Z950,(R (R Z5197 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1896 u38 38),Z6143,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u52 Z2665 52),Z6784,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3860,(R Z7713 u108 108),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u70 Z1110 70),Z5397,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2109,Z6298,Z2109,Z2109⟩,⟨Z2965,Z7055,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4539 u32 32) u96 96),(R (R Z7848 u108 108) u118 118),(R Z510 u90 90)⟩,⟨Z1313,(R Z5574 u90 90),Z1313,Z1313⟩,⟨(R Z2238 u108 108),Z6512,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7183 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,Z4879,Z720,Z720⟩,⟨(R (R Z1547 u90 90) u96 96),Z5839,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6647 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),Z7334,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,Z7639,(R u65 Z69 65)⟩,⟨(R u52 Z979 52),(R (R Z5260 u32 32) u96 96),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6184,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2768,Z6822,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z341 79),Z3886,Z7740,(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),Z5417,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2136,Z6346,Z2136,Z2136⟩,⟨Z2994,Z7106,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z602 76),Z4669,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1392,(R (R Z5656 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2318,Z6544,Z2318,Z2318⟩,⟨Z3198,Z7220,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z748 79),Z5061,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5859,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7381 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3746,(R Z7665 u118 118),Z141⟩,⟨(R (R Z1022 u88 88) u116 116),Z5297,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2022,(R Z6214 u108 108),Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R Z6843 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4260 u90 90),(R Z7764 u118 118),(R Z404 u88 88)⟩,⟨Z1260,(R (R Z5460 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2152,Z6434,Z2152,Z2152⟩,⟨(R u63 Z3025 63),Z7130,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4770 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,(R (R Z5734 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2355,Z6570,Z2355,Z2355⟩,⟨(R u63 Z3234 63),Z7241,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1810,Z5964,Z1810,Z1810⟩,⟨(R u113 Z2534 113),Z6737,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7444,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7583 u108 108),(R u65 Z19 65)⟩,⟨(R Z911 u90 90),Z5181,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6104,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2594,(R Z6762 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3814,Z7693,(R u65 Z238 65)⟩,⟨Z1076,(R (R Z5352 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2064,Z6264,Z2064,Z2064⟩,⟨(R u49 Z2932 49),Z7038,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,(R (R Z4428 u32 32) u96 96),(R (R Z7825 u108 108) u118 118),Z478⟩,⟨Z1299,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1299,Z1299⟩,⟨(R Z2188 u108 108),(R Z6486 u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7162,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z703,(R (R Z4838 u32 32) u96 96),Z703,Z703⟩,⟨Z1509,Z5819,Z1509,Z1509⟩,⟨(R u102 Z2389 102),(R Z6624 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),Z7274,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R Z7616 u118 118),(R u1 Z38 1)⟩,⟨Z960,Z5207,Z960,Z960⟩,⟨(R u102 Z1905 102),(R Z6152 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2700,Z6806,Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3868,(R Z7718 u108 108),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1130 24),Z5401,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2115,Z6311,Z2115,Z2115⟩,⟨Z2972,Z7069,Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4545 u32 32) u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1362,(R Z5580 u90 90),Z1362,Z1362⟩,⟨(R u36 Z2244 36),Z6520,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3163 127),Z7190,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4885,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1551 u90 90),Z5845,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2454,Z6652,Z2454,Z2454⟩,⟨Z3324,Z7346,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7644,(R u1 Z91 1)⟩,⟨(R u52 Z985 52),(R (R Z5264 u32 32) u96 96),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z1977,Z6191,Z1977,Z1977⟩,⟨(R Z2777 u38 38),(R Z6827 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z349,(R (R Z4008 u32 32) u96 96),Z7748,Z349⟩,⟨(R u24 Z1192 24),(R Z5428 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2140,Z6406,Z2140,Z2140⟩,⟨Z3005,Z7112,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z612 76),Z4688,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1398,(R (R Z5660 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2328,(R Z6550 u108 108),Z2328,Z2328⟩,⟨Z3203,Z7226,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z752 79),Z5069,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5864,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6694 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,Z7422,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z173,Z3759,(R Z7671 u118 118),Z173⟩,⟨Z1046,Z5304,Z1046,Z1046⟩,⟨Z2028,Z6219,Z2028,Z2028⟩,⟨Z2855,Z6849,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z4292,(R Z7774 u118 118),(R u1 Z415 1)⟩,⟨Z1280,Z5486,Z1280,Z1280⟩,⟨Z2156,Z6446,Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R Z7135 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4781,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,(R (R Z5738 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2364,Z6576,Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z7247,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5116 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),Z5986,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2540 113),Z6741,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R Z7459 u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,Z7588,(R u65 Z23 65)⟩,⟨Z917,Z5186,Z917,Z917⟩,⟨(R u36 Z1836 36),Z6122,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2610 49),Z6769,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3830,(R Z7700 u108 108),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1083,(R (R Z5367 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u102 Z2072 102),(R Z6274 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2946 113),Z7043,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4524 u32 32) u96 96),(R Z7832 u118 118),(R Z483 u12 12)⟩,⟨Z1303,(R Z5562 u90 90),Z1303,Z1303⟩,⟨Z2204,Z6494,Z2204,Z2204⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7168 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4853 u32 32) u96 96),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1519,Z5824,Z1519,Z1519⟩,⟨Z2393,Z6631,Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R Z7283 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R (R Z7625 u108 108) u118 118),(R u1 Z45 1)⟩,⟨Z966,(R Z5228 u90 90),Z966,Z966⟩,⟨Z1923,(R Z6162 u118 118),Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6811,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,(R Z7726 u108 108),(R u15 Z308 15)⟩,⟨Z1171,Z5408,Z1171,Z1171⟩,⟨Z2122,Z6318,Z2122,Z2122⟩,⟨Z2983,Z7081,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4550 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1370,(R (R Z5600 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u36 Z2253 36),Z6532,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3175,Z7195,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z737 15),Z4895,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5850,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,(R Z6668 u118 118),Z2477,Z2477⟩,⟨Z3328,Z7352,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7648,(R u65 Z117 65)⟩,⟨Z998,Z5288,Z998,Z998⟩,⟨Z2001,Z6198,Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z6831,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4134 u90 90),Z7753,(R Z375 u6 6)⟩,⟨(R u24 Z1201 24),(R (R Z5443 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2144,Z6412,Z2144,Z2144⟩,⟨(R Z3014 u90 90),Z7118,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4710,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1428 76),(R (R Z5725 u32 32) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,Z6555,Z2344,Z2344⟩,⟨Z3216,Z7231,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z757 79),(R Z5074 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1756 102),Z5868,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2526 113),Z6700,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7429 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3763,Z7677,(R u76 Z181 76)⟩,⟨Z1053,Z5309,Z1053,Z1053⟩,⟨(R u36 Z2036 36),Z6232,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6855,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4302,Z7781,(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),Z5507,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2170,Z6454,Z2170,Z2170⟩,⟨(R u127 Z3057 127),(R Z7143 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4795,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R (R Z5742 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u102 Z2376 102),(R Z6583 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3251 127),(R Z7252 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5142 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1820 36),Z5994,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6746 u118 118),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3542,(R Z7482 u108 108),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,Z7571,(R u1 Z4 1)⟩,⟨Z887,(R (R Z5147 u32 32) u96 96),Z887,Z887⟩,⟨(R u36 Z1825 36),(R Z6012 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2549 49),Z6752,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3773,Z7684,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1064,Z5323,Z1064,Z1064⟩,⟨(R u36 Z2047 36),Z6248,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6867 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4328 u32 32) u96 96),Z7793,(R u65 Z450 65)⟩,⟨Z1292,(R Z5528 u90 90),Z1292,Z1292⟩,⟨Z2181,Z6466,Z2181,Z2181⟩,⟨Z3071,(R Z7153 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z692 u6 6),(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1497,(R (R Z5747 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2381,Z6600,Z2381,Z2381⟩,⟨(R u127 Z3256 127),(R Z7260 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7595 u118 118),(R u65 Z28 65)⟩,⟨Z941,Z5191,Z941,Z941⟩,⟨Z1886,Z6132,Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z6781,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3849,Z7708,(R u70 Z285 70)⟩,⟨Z1094,(R (R Z5372 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2095,(R Z6288 u118 118),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z7049,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4534 u32 32) u96 96),(R Z7842 u118 118),(R u76 Z496 76)⟩,⟨Z1308,(R Z5568 u90 90),Z1308,Z1308⟩,⟨Z2230,Z6504,Z2230,Z2230⟩,⟨(R u63 Z3128 63),Z7177,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4858 u32 32) u96 96),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1535,Z5835,Z1535,Z1535⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6638,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7296,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3683,Z7634,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z974 52),(R (R Z5247 u32 32) u96 96),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6172,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2750 u118 118),Z6819,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,(R Z7736 u108 108),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z5414,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,Z6336,Z2133,Z2133⟩,⟨Z2990,Z7100,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z593 76),Z4652,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R (R Z5606 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2300,Z6539,Z2300,Z2300⟩,⟨Z3195,Z7216,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z745 79),Z4901,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5856,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2503 u108 108),(R Z6676 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3412,(R Z7365 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z7656,(R u65 Z129 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5294,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2013,Z6208,Z2013,Z2013⟩,⟨(R u127 Z2840 127),Z6838,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4198 u90 90),(R Z7759 u108 108),(R u70 Z392 70)⟩,⟨Z1236,(R (R Z5457 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2149,Z6428,Z2149,Z2149⟩,⟨(R u63 Z3019 63),Z7127,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4763,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R (R Z5731 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2351,Z6566,Z2351,Z2351⟩,⟨(R Z3227 u118 118),Z7238,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z788 79),Z5087,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1772 36),Z5958,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2531 113),Z6732,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,Z7440,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7577,(R u1 Z8 1)⟩,⟨Z903,Z5176,Z903,Z903⟩,⟨(R u36 Z1829 36),Z6026,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2576 113),Z6757,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,Z7690,(R u65 Z232 65)⟩,⟨Z1072,(R Z5337 u90 90),Z1072,Z1072⟩,⟨(R u102 Z2058 102),Z6256,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,(R Z6877 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z465,(R Z4402 u90 90),Z7819,Z465⟩,⟨Z1296,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1296,Z1296⟩,⟨(R Z2185 u108 108),(R Z6475 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3094,(R Z7158 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z696 u6 6),(R Z4822 u90 90),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1506,(R (R Z5751 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u102 Z2385 102),(R Z6610 u108 108),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3260 127),(R Z7270 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7612,(R u65 Z34 65)⟩,⟨Z951,Z5203,Z951,Z951⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6786,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3861,Z7714,(R u102 (R u70 Z289 70) 102)⟩,⟨(R u70 Z1119 70),Z5398,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2110,Z6306,Z2110,Z2110⟩,⟨Z2968,Z7058,Z2968,Z2968⟩⟩,⟨⟨Z512,(R (R Z4540 u32 32) u96 96),(R Z7851 u118 118),Z512⟩,⟨Z1314,(R Z5576 u90 90),Z1314,Z1314⟩,⟨(R Z2240 u108 108),(R Z6514 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z7184,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4880,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5841,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6648 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7338 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R Z7641 u118 118),(R u65 Z70 65)⟩,⟨(R u52 Z980 52),(R (R Z5261 u32 32) u96 96),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z6186,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R Z2774 u38 38),Z6823,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3930 u32 32) u96 96),Z7741,(R u79 Z343 79)⟩,⟨(R u24 Z1186 24),(R Z5419 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2137,Z6348,Z2137,Z2137⟩,⟨Z2997,Z7107,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z603 76),Z4678,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1393,(R (R Z5657 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2319,Z6546,Z2319,Z2319⟩,⟨Z3199,Z7221,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5062 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5860,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6686 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z7382,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3747,Z7667,(R u36 Z160 36)⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z2024,(R Z6215 u108 108),Z2024,Z2024⟩,⟨(R u127 Z2849 127),Z6844,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,(R (R Z4269 u32 32) u96 96),Z7765,Z406⟩,⟨Z1273,(R (R Z5461 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2153,Z6436,Z2153,Z2153⟩,⟨(R u63 Z3036 63),Z7131,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4773 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5735 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2358,Z6572,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z7243 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5110 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1811,Z5966,Z1811,Z1811⟩,⟨(R u113 Z2535 113),Z6738,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,Z7446,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7584,(R u65 Z20 65)⟩,⟨Z913,Z5183,Z913,Z913⟩,⟨(R u36 Z1833 36),Z6106,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6763,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R Z7695 u118 118),(R u65 Z239 65)⟩,⟨(R u24 Z1077 24),Z5360,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2066,Z6266,Z2066,Z2066⟩,⟨Z2935,Z7040,Z2935,Z2935⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4470 u32 32) u96 96),(R Z7826 u108 108),(R Z480 u12 12)⟩,⟨Z1300,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1300,Z1300⟩,⟨Z2191,(R Z6488 u118 118),Z2191,Z2191⟩,⟨(R Z3119 u116 116),(R Z7163 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z704,Z4846,Z704,Z704⟩,⟨Z1510,Z5820,Z1510,Z1510⟩,⟨Z2390,Z6627,Z2390,Z2390⟩,⟨Z3264,(R Z7276 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7617,(R u1 Z39 1)⟩,⟨Z961,(R (R Z5211 u32 32) u96 96),Z961,Z961⟩,⟨(R u102 Z1906 102),Z6154,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2701 49),Z6808,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3873,Z7722,(R u102 (R u70 Z293 70) 102)⟩,⟨Z1155,Z5402,Z1155,Z1155⟩,⟨Z2116,Z6312,Z2116,Z2116⟩,⟨Z2977,Z7072,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4546 u32 32) u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1363,(R Z5581 u90 90),Z1363,Z1363⟩,⟨(R u36 Z2247 36),(R Z6526 u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3164 127),Z7191,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4886,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5846,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2465,(R Z6654 u108 108),Z2465,Z2465⟩,⟨Z3325,(R Z7348 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,Z7645,(R u1 Z104 1)⟩,⟨(R u52 Z986 52),(R (R Z5265 u32 32) u96 96),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1978,Z6194,Z1978,Z1978⟩,⟨(R Z2778 u38 38),Z6828,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z353,Z4018,(R Z7749 u108 108),Z353⟩,⟨(R u24 Z1194 24),(R Z5430 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2141,Z6408,Z2141,Z2141⟩,⟨Z3008,(R Z7113 u108 108),Z3008,Z3008⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4694,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1403,(R (R Z5661 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2339,(R Z6551 u108 108),Z2339,Z2339⟩,⟨Z3209,Z7227,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),Z5070,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨(R u49 Z2518 49),(R Z6695 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,Z7423,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3760,Z7672,(R u76 Z175 76)⟩,⟨Z1048,Z5306,Z1048,Z1048⟩,⟨Z2029,(R Z6226 u118 118),Z2029,Z2029⟩,⟨Z2859,(R Z6851 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z4298,(R Z7777 u108 108),(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),Z5500,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2167,Z6448,Z2167,Z2167⟩,⟨(R u127 Z3050 127),Z7136,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4788 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,(R (R Z5739 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2367,Z6580,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7248,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5127 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1815 u100 100),Z5990,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2541,Z6742,Z2541,Z2541⟩,⟨Z3525,(R Z7469 u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7590,(R u65 Z24 65)⟩,⟨Z922,Z5187,Z922,Z922⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6126,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u113 Z2632 113),(R Z6774 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3837,Z7701,(R u70 Z281 70)⟩,⟨Z1085,(R (R Z5368 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2076,(R Z6276 u108 108),Z2076,Z2076⟩,⟨(R u113 Z2947 113),Z7044,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z484,(R (R Z4526 u32 32) u96 96),(R Z7833 u108 108),Z484⟩,⟨Z1304,(R Z5563 u90 90),Z1304,Z1304⟩,⟨Z2205,Z6495,Z2205,Z2205⟩,⟨(R (R Z3123 u108 108) u116 116),Z7169,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z709,(R (R Z4854 u32 32) u96 96),Z709,Z709⟩,⟨Z1520,Z5828,Z1520,Z1520⟩,⟨(R u102 Z2394 102),Z6632,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),(R (R Z7285 u108 108) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3666,(R Z7626 u108 108),(R u70 (R u65 Z62 65) 70)⟩,⟨Z967,(R Z5231 u90 90),Z967,Z967⟩,⟨(R u102 Z1951 102),(R Z6164 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2738 113),Z6812,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R Z7728 u118 118),(R u15 Z309 15)⟩,⟨Z1174,Z5409,Z1174,Z1174⟩,⟨Z2125,Z6324,Z2125,Z2125⟩,⟨Z2984,Z7095,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4552 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1371,(R (R Z5601 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2254,Z6534,Z2254,Z2254⟩,⟨Z3177,(R Z7197 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),Z4897,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5851,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z6670,Z2478,Z2478⟩,⟨Z3352,Z7353,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7650 u118 118),(R u65 Z118 65)⟩,⟨Z999,Z5289,Z999,Z999⟩,⟨Z2002,Z6200,Z2002,Z2002⟩,⟨(R u63 Z2815 63),Z6832,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4146 u32 32) u96 96),(R Z7754 u108 108),(R u70 Z380 70)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5449,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2145,Z6414,Z2145,Z2145⟩,⟨(R Z3015 u90 90),Z7121,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4714,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1429,(R (R Z5727 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2345,Z6556,Z2345,Z2345⟩,⟨Z3222,(R Z7233 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5077 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u100 100),Z5869,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2527 113),(R Z6710 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7432 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3764,(R Z7678 u108 108),(R u76 Z184 76)⟩,⟨Z1057,Z5310,Z1057,Z1057⟩,⟨(R u36 Z2037 36),Z6234,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u24 Z2875 24),(R Z6858 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4303,(R Z7787 u108 108),(R u65 Z441 65)⟩,⟨Z1287,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1287,Z1287⟩,⟨Z2171,Z6455,Z2171,Z2171⟩,⟨(R u127 Z3061 127),Z7144,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4796,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R (R Z5743 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2377,(R Z6584 u108 108),Z2377,Z2377⟩,⟨(R u127 Z3252 127),Z7253,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z864,(R (R Z5143 u32 32) u96 96),Z864,Z864⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5996,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6747,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3545,(R Z7488 u118 118),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z7573 u108 108),(R u1 Z5 1)⟩,⟨Z888,Z5168,Z888,Z888⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6016,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u49 Z2550 49),Z6753,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3774,(R Z7687 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1065,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1065,Z1065⟩,⟨(R u36 Z2048 36),Z6250,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6868,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4354,(R Z7798 u108 108),(R u65 Z452 65)⟩,⟨Z1293,(R Z5531 u90 90),Z1293,Z1293⟩,⟨Z2182,Z6468,Z2182,Z2182⟩,⟨(R u52 Z3085 52),Z7154,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4818 u90 90),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1499,(R (R Z5748 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u102 Z2382 102),Z6602,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3257 127),(R Z7263 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,Z7596,(R u65 Z30 65)⟩,⟨Z948,Z5192,Z948,Z948⟩,⟨(R Z1892 u38 38),Z6136,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2645 u116 116),Z6782,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3854,(R Z7710 u118 118),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1107,Z5393,Z1107,Z1107⟩,⟨Z2105,Z6290,Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R Z7051 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4536 u32 32) u96 96),(R (R Z7844 u108 108) u118 118),(R u76 Z498 76)⟩,⟨Z1310,(R Z5571 u90 90),Z1310,Z1310⟩,⟨(R Z2236 u108 108),Z6508,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z7179,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,Z4876,Z716,Z716⟩,⟨Z1536,Z5836,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6639,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),Z7322,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3684,Z7636,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z976 24),Z5255,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6174,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2755,Z6820,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z335 79),Z3883,Z7737,(R u79 Z335 79)⟩,⟨Z1181,Z5415,Z1181,Z1181⟩,⟨Z2134,(R Z6342 u118 118),Z2134,Z2134⟩,⟨Z2991,(R Z7102 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z594 76),Z4658,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(R (R Z5607 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2304,Z6542,Z2304,Z2304⟩,⟨Z3196,Z7217,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),Z5057,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5857,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2504,(R (R Z6682 u108 108) u118 118),Z2504,Z2504⟩,⟨Z3415,(R Z7368 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,Z7660,(R u65 Z130 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5295,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2015,Z6210,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6839,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4210 u32 32) u96 96),(R (R Z7761 u108 108) u118 118),(R u70 Z394 70)⟩,⟨Z1248,(R (R Z5458 u32 32) u96 96),Z1248,Z1248⟩,⟨Z2150,(R Z6430 u108 108),Z2150,Z2150⟩,⟨(R u63 Z3023 63),Z7128,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4764,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R (R Z5732 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2352,Z6567,Z2352,Z2352⟩,⟨(R Z3228 u118 118),Z7239,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5091 u32 32) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,Z5960,Z1808,Z1808⟩,⟨(R u113 Z2532 113),Z6733,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R Z7442 u118 118),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,Z7578,(R u1 Z12 1)⟩,⟨Z906,Z5177,Z906,Z906⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6028,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u113 Z2577 113),(R Z6759 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,Z7691,(R u65 Z233 65)⟩,⟨Z1074,(R Z5339 u90 90),Z1074,Z1074⟩,⟨(R u102 Z2059 102),Z6260,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2920 49),(R Z6879 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z476,(R Z4406 u90 90),Z7822,Z476⟩,⟨Z1297,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1297,Z1297⟩,⟨(R Z2186 u108 108),(R Z6476 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3101,Z7159,Z3101,Z3101⟩⟩,⟨⟨(R Z697 u6 6),(R Z4823 u90 90),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1507,(R (R Z5752 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2386,(R Z6611 u108 108),Z2386,Z2386⟩,⟨(R u127 Z3261 127),Z7272,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7613 u108 108),Z35⟩,⟨Z952,Z5204,Z952,Z952⟩,⟨(R u102 Z1899 102),(R Z6150 u108 108),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z6788 u108 108),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩⟩,⟨⟨(R u70 Z290 70),Z3863,(R Z7716 u118 118),(R u70 Z290 70)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5399,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2112,Z6308,Z2112,Z2112⟩,⟨Z2969,Z7061,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4542 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1341,(R Z5577 u90 90),Z1341,Z1341⟩,⟨Z2241,(R Z6516 u108 108),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7186 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4881,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5842,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6650,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7339,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,Z7642,(R u65 Z71 65)⟩,⟨(R u24 Z982 24),(R (R Z5262 u32 32) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6189,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2775,(R Z6824 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3931 u32 32) u96 96),(R Z7743 u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2138,Z6402,Z2138,Z2138⟩,⟨Z3002,Z7108,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z605 76),Z4680,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1394,(R (R Z5658 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2326,Z6547,Z2326,Z2326⟩,⟨Z3200,(R Z7222 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z750 79),Z5066,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5862,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6687 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,Z7413,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,(R Z7668 u108 108),(R Z162 u12 12)⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨Z2025,(R Z6216 u108 108),Z2025,Z2025⟩,⟨(R u127 Z2850 127),(R Z6846 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4270 u32 32) u96 96),(R Z7768 u118 118),(R u1 Z408 1)⟩,⟨Z1274,(R (R Z5462 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2154,(R Z6442 u118 118),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z7132 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4776,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5736 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2360,Z6574,Z2360,Z2360⟩,⟨(R u63 Z3237 63),Z7244,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),Z5968,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),Z6739,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3501,(R Z7448 u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7586 u118 118),(R u65 Z21 65)⟩,⟨(R Z914 u90 90),Z5184,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6110,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6764,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩⟩,⟨⟨(R u70 Z275 70),Z3817,Z7696,(R u70 Z275 70)⟩,⟨(R u24 Z1078 24),(R (R Z5365 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2070 102),Z6270,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2940 113),Z7041,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4472 u32 32) u96 96),(R Z7828 u118 118),(R Z481 u12 12)⟩,⟨Z1301,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1301,Z1301⟩,⟨Z2193,Z6490,Z2193,Z2193⟩,⟨(R Z3120 u108 108),(R (R Z7165 u108 108) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4851 u32 32) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1517,Z5822,Z1517,Z1517⟩,⟨(R u102 Z2391 102),Z6628,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3265 63),Z7277,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7618 u108 108),(R u1 Z43 1)⟩,⟨Z964,(R Z5223 u90 90),Z964,Z964⟩,⟨Z1911,Z6155,Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6809,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 Z294 70),Z3874,(R Z7723 u108 108),(R u70 Z294 70)⟩,⟨Z1167,Z5404,Z1167,Z1167⟩,⟨Z2119,Z6314,Z2119,Z2119⟩,⟨Z2978,Z7075,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4547 u32 32) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,(R Z5583 u90 90),Z1364,Z1364⟩,⟨Z2248,(R Z6528 u118 118),Z2248,Z2248⟩,⟨(R u127 Z3165 127),Z7192,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4888,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5848,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2475,(R Z6656 u108 108),Z2475,Z2475⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z7646,(R u65 Z115 65)⟩,⟨(R u52 (R u24 Z988 24) 52),(R (R Z5266 u32 32) u96 96),(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨Z1989,Z6195,Z1989,Z1989⟩,⟨(R Z2779 u38 38),Z6829,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u24 Z359 24),Z4034,Z7750,(R u24 Z359 24)⟩,⟨(R u24 Z1195 24),(R (R Z5432 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2142,Z6410,Z2142,Z2142⟩,⟨Z3012,(R Z7116 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4696,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1409,(R (R Z5662 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2342,(R Z6552 u108 108),Z2342,Z2342⟩,⟨Z3210,Z7228,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),Z5071,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u38 38),Z5866,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2524 49),(R Z6696 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7426,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3761,(R Z7673 u108 108),(R u76 Z178 76)⟩,⟨Z1051,Z5307,Z1051,Z1051⟩,⟨Z2030,(R Z6228 u118 118),Z2030,Z2030⟩,⟨(R u52 Z2860 52),Z6852,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4300,Z7778,(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),Z5502,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2168,Z6450,Z2168,Z2168⟩,⟨(R u127 Z3051 127),Z7138,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4791,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R (R Z5740 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2369 u38 38),(R Z6581 u108 108),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3249 127),Z7250,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5140 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5991,Z1817,Z1817⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6743 u108 108),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3536,(R Z7472 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7591,(R u65 Z25 65)⟩,⟨Z935,Z5188,Z935,Z935⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6128,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u113 Z2633 113),Z6775,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3842,(R Z7703 u118 118),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 Z1087 24),(R (R Z5369 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2081 u100 100),Z6278,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2952 113),Z7046,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4528 u32 32) u96 96),(R (R Z7835 u108 108) u118 118),(R Z485 u12 12)⟩,⟨Z1305,(R Z5565 u90 90),Z1305,Z1305⟩,⟨Z2212,Z6496,Z2212,Z2212⟩,⟨Z3124,(R Z7172 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z710,(R (R Z4855 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1522 u32 32),Z5831,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2397,(R Z6634 u108 108),Z2397,Z2397⟩,⟨(R u63 Z3272 63),(R Z7286 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7628 u118 118),(R u65 Z63 65)⟩,⟨Z969,(R Z5232 u90 90),Z969,Z969⟩,⟨(R u102 Z1952 102),Z6166,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2739 113),(R Z6813 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,Z7729,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z5411,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2128,Z6328,Z2128,Z2128⟩,⟨Z2986,Z7096,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),Z4634,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1375,(R (R Z5602 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u36 Z2256 36),Z6535,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3185,(R Z7200 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z742 79),Z4898,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5852,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2479,Z6672,Z2479,Z2479⟩,⟨Z3392,Z7355,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7651,(R u65 Z126 65)⟩,⟨Z1004,Z5290,Z1004,Z1004⟩,⟨Z2004,Z6204,Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R Z6834 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4148 u32 32) u96 96),Z7755,(R u70 Z383 70)⟩,⟨(R u24 Z1205 24),Z5450,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2146,Z6416,Z2146,Z2146⟩,⟨(R Z3016 u90 90),(R Z7123 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z618,Z4753,Z618,Z618⟩,⟨(R u76 Z1430 76),(R (R Z5728 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,(R Z6562 u118 118),Z2347,Z2347⟩,⟨(R Z3224 u118 118),Z7234,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),Z5083,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z5870,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z6711 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z7433,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3765,(R (R Z7680 u108 108) u118 118),(R Z190 u100 100)⟩,⟨Z1058,Z5311,Z1058,Z1058⟩,⟨Z2038,Z6242,Z2038,Z2038⟩,⟨(R u52 (R u24 Z2878 24) 52),Z6863,(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4306,(R (R Z7789 u108 108) u118 118),(R u65 Z446 65)⟩,⟨Z1289,(R Z5520 u90 90),Z1289,Z1289⟩,⟨Z2172,Z6456,Z2172,Z2172⟩,⟨(R u127 Z3062 127),Z7145,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,Z4797,Z669,Z669⟩,⟨Z1494,(R (R Z5744 u32 32) u96 96),Z1494,Z1494⟩,⟨Z2378,Z6588,Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z7255 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z875,(R (R Z5144 u32 32) u96 96),Z875,Z875⟩,⟨(R u36 Z1822 36),Z6002,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2546 49),Z6748,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3546,Z7567,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,Z7574,(R u1 Z6 1)⟩,⟨Z889,Z5173,Z889,Z889⟩,⟨(R u36 Z1827 36),(R Z6022 u118 118),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2551 49),Z6754,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3793,Z7688,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1070,(R Z5333 u90 90),Z1070,Z1070⟩,⟨(R u36 Z2049 36),Z6252,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6874 u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z455,(R (R (R Z4378 u32 32) u90 90) u96 96),Z7799,Z455⟩,⟨Z1294,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1294,Z1294⟩,⟨(R Z2183 u108 108),Z6472,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u52 Z3086 52),(R Z7156 u118 118),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z694,(R Z4819 u90 90),Z694,Z694⟩,⟨Z1500,(R (R Z5749 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u102 Z2383 102),Z6603,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),Z7264,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7600 u108 108),(R u65 Z31 65)⟩,⟨Z949,Z5196,Z949,Z949⟩,⟨(R Z1894 u38 38),Z6138,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6783,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩⟩,⟨⟨(R u70 Z287 70),Z3858,Z7711,(R u70 Z287 70)⟩,⟨(R u70 Z1108 70),Z5394,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2108,Z6292,Z2108,Z2108⟩,⟨Z2961,Z7052,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4538 u32 32) u96 96),(R Z7845 u108 108),(R u76 Z500 76)⟩,⟨Z1311,(R Z5573 u90 90),Z1311,Z1311⟩,⟨(R Z2237 u108 108),Z6510,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),Z7181,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4878,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1546,Z5838,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6646 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z7332,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3686,(R Z7638 u108 108),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 (R u24 Z977 24) 52),Z5257,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨(R u102 Z1961 102),Z6182,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2764,Z6821,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R Z7739 u118 118),(R u79 Z340 79)⟩,⟨(R u24 Z1183 24),Z5416,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2135,(R Z6344 u118 118),Z2135,Z2135⟩,⟨Z2992,(R Z7105 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z599 76),Z4668,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1390,Z5650,Z1390,Z1390⟩,⟨Z2312,Z6543,Z2312,Z2312⟩,⟨Z3197,Z7218,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R Z5059 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5858,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2505 u108 108),(R (R Z6683 u108 108) u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3417,(R Z7378 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3745,(R Z7662 u108 108),Z139⟩,⟨(R (R Z1021 u88 88) u116 116),Z5296,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2016,Z6212,Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6841,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z397,(R (R Z4212 u32 32) u96 96),(R Z7762 u108 108),Z397⟩,⟨Z1259,(R (R Z5459 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2151,(R Z6432 u108 108),Z2151,Z2151⟩,⟨(R u63 Z3024 63),Z7129,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4767,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1468,(R (R Z5733 u32 32) u96 96),Z1468,Z1468⟩,⟨Z2354,Z6568,Z2354,Z2354⟩,⟨(R Z3229 u118 118),Z7240,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5099,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1809,Z5962,Z1809,Z1809⟩,⟨(R u113 Z2533 113),Z6735,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z7443,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7581,(R u1 Z18 1)⟩,⟨Z909,Z5179,Z909,Z909⟩,⟨(R u36 Z1831 36),Z6102,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6760,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R Z7692 u108 108),(R u65 Z237 65)⟩,⟨Z1075,(R (R Z5341 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u102 Z2060 102),Z6262,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2921 49),(R Z6883 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z477,(R (R Z4426 u32 32) u96 96),(R Z7823 u108 108),Z477⟩,⟨Z1298,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1298,Z1298⟩,⟨Z2187,Z6480,Z2187,Z2187⟩,⟨Z3110,(R Z7161 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4827 u32 32) u96 96),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1508,Z5818,Z1508,Z1508⟩,⟨(R u102 Z2388 102),Z6615,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3262 127),(R Z7273 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7614,(R u1 Z37 1)⟩,⟨Z953,Z5205,Z953,Z953⟩,⟨(R u102 Z1900 102),(R Z6151 u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u52 Z2669 52),(R Z6791 u118 118),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3866,Z7717,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1129,Z5400,Z1129,Z1129⟩,⟨Z2113,Z6310,Z2113,Z2113⟩,⟨Z2971,(R Z7063 u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4544 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1343,(R Z5578 u90 90),Z1343,Z1343⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,⟨(R u127 Z3162 127),Z7189,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4884,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1550 u96 96),Z5843,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6651,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,Z7343,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3704,Z7643,Z88⟩,⟨(R u52 (R u24 Z983 24) 52),(R (R Z5263 u32 32) u96 96),(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6190,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R Z2776 u38 38),Z6825,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4006 u32 32) u96 96),Z7744,(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),(R Z5424 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2139,Z6404,Z2139,Z2139⟩,⟨Z3003,Z7111,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z608 76),Z4686,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1396,(R (R Z5659 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨Z3201,(R Z7225 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),Z5068,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5863,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6688 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7415,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3758,Z7669,(R u76 Z172 76)⟩,⟨Z1045,Z5303,Z1045,Z1045⟩,⟨Z2027,Z6218,Z2027,Z2027⟩,⟨(R u127 Z2852 127),Z6847,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4272 u32 32) u96 96),Z7772,(R u1 Z414 1)⟩,⟨Z1277,(R (R Z5463 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2155,(R Z6444 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z7133,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4780,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R (R Z5737 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2361,Z6575,Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R Z7246 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5114 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),Z5984,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),Z6740,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7451 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7587,(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z5185,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6118,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u49 Z2608 49),Z6768,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u70 Z276 70),Z3823,Z7698,(R u70 Z276 70)⟩,⟨(R u24 Z1080 24),(R (R Z5366 u32 32) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2071 102),Z6272,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2943 113),Z7042,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4522 u32 32) u96 96),Z7829,(R Z482 u12 12)⟩,⟨Z1302,(R Z5559 u90 90),Z1302,Z1302⟩,⟨Z2203,Z6492,Z2203,Z2203⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7166 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4852 u32 32) u96 96),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1518,Z5823,Z1518,Z1518⟩,⟨(R u102 Z2392 102),Z6630,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3266 63),Z7279,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7623 u108 108),(R u1 Z44 1)⟩,⟨Z965,(R (R (R Z5224 u32 32) u90 90) u96 96),Z965,Z965⟩,⟨Z1912,Z6156,Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6810,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3875,(R (R Z7725 u108 108) u118 118),Z300⟩,⟨Z1168,Z5406,Z1168,Z1168⟩,⟨Z2121,Z6316,Z2121,Z2121⟩,⟨Z2981,(R Z7077 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4548 u32 32) u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1369,(R (R Z5587 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u36 Z2250 36),Z6530,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3166 127),Z7193,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4894,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5849,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2476,(R Z6666 u118 118),Z2476,Z2476⟩,⟨Z3327,(R Z7351 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R Z7647 u108 108),(R u65 Z116 65)⟩,⟨(R u52 (R u24 Z989 24) 52),(R (R Z5267 u32 32) u96 96),(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,⟨Z1990,Z6196,Z1990,Z1990⟩,⟨Z2806,Z6830,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z372 24),Z4038,(R Z7752 u118 118),(R u24 Z372 24)⟩,⟨(R u24 Z1198 24),Z5440,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2143,Z6411,Z2143,Z2143⟩,⟨(R Z3013 u90 90),Z7117,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4698,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5683,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2343,Z6554,Z2343,Z2343⟩,⟨Z3215,Z7229,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z755 79),Z5072,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1755 102),Z5867,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2525 113),Z6698,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7427,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z179,Z3762,Z7674,Z179⟩,⟨Z1052,Z5308,Z1052,Z1052⟩,⟨(R u36 Z2035 36),Z6230,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u52 Z2871 52),(R Z6854 u118 118),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u65 Z437 65),Z4301,(R Z7780 u118 118),(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),Z5503,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2169,Z6452,Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R Z7140 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4793,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R (R Z5741 u32 32) u96 96),Z1482,Z1482⟩,⟨(R Z2374 u38 38),(R Z6582 u108 108),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3250 127),Z7251,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5141 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1819 36),Z5992,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6744,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3538,(R (R Z7481 u108 108) u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7592 u108 108),(R u65 Z26 65)⟩,⟨Z939,Z5189,Z939,Z939⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R Z6777 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3847,Z7704,(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1089 24),(R (R Z5370 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z7047,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4530 u32 32) u96 96),(R Z7836 u108 108),(R u76 Z486 76)⟩,⟨Z1306,(R Z5566 u90 90),Z1306,Z1306⟩,⟨Z2214,Z6500,Z2214,Z2214⟩,⟨(R u63 Z3125 63),Z7175,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4856 u32 32) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1525,Z5832,Z1525,Z1525⟩,⟨Z2401,(R Z6635 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z7288 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7632 u118 118),(R u65 Z64 65)⟩,⟨Z970,(R Z5234 u90 90),Z970,Z970⟩,⟨(R u102 (R u70 Z1954 70) 102),Z6168,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u113 Z2743 113),(R Z6816 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R Z7732 u118 118),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z5412,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,(R Z6330 u108 108),Z2130,Z2130⟩,⟨Z2988,Z7097,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z556 79),Z4636,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1376,(R (R Z5604 u32 32) u96 96),Z1376,Z1376⟩,⟨(R u36 Z2259 36),Z6536,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3191,Z7201,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z743 79),Z4899,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5853,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2501 u108 108),(R Z6674 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3393,(R Z7357 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7653,(R u65 Z127 65)⟩,⟨Z1010,Z5292,Z1010,Z1010⟩,⟨Z2009,Z6206,Z2009,Z2009⟩,⟨(R u127 Z2834 127),Z6835,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z386,Z4178,(R Z7757 u118 118),Z386⟩,⟨(R (R u24 Z1208 24) u32 32),Z5451,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2147,Z6418,Z2147,Z2147⟩,⟨(R Z3017 u90 90),Z7124,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4756,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u76 Z1440 76),(R (R Z5729 u32 32) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2348,(R Z6563 u118 118),Z2348,Z2348⟩,⟨(R Z3225 u118 118),(R Z7236 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),Z5084,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1770 36),Z5871,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2529 113),(R Z6712 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,Z7434,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3769,(R Z7681 u108 108),Z194⟩,⟨Z1059,Z5312,Z1059,Z1059⟩,⟨Z2039,Z6244,Z2039,Z2039⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6864 u108 108),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4308,(R Z7790 u108 108),(R u65 Z447 65)⟩,⟨Z1290,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1290,Z1290⟩,⟨Z2179,Z6460,Z2179,Z2179⟩,⟨(R u127 Z3063 127),(R Z7147 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,(R (R Z4802 u32 32) u96 96),Z671,Z671⟩,⟨Z1495,(R (R Z5745 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u102 Z2379 102),(R Z6594 u118 118),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3254 127),Z7256,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z881,(R (R Z5145 u32 32) u96 96),Z881,Z881⟩,⟨(R u36 Z1823 36),Z6004,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2547 49),Z6749,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3547,Z7568,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36747 ok36747)
