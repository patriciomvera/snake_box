import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s32574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 9002893914660080746552) (lf 57349)) (node (lf 4362346513) (lf 95667980976156) (lf 4362346513) (lf 4362346513)) (node (lf 120410282221707) (lf 981897974504931406) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856946257) (lf 8560036922513145774088) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2885787659) (lf 107212853379100) (lf 945864778902536262) (lf 2885787659)) (node (lf 12953444497) (lf 131953073193006) (lf 12953444497) (lf 12953444497)) (node (lf 47834460741651) (lf 860278797688422412) (lf 47834460741651) (lf 47834460741651)) (node (lf 8389615675) (lf 9003001974662858768392) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 107214866743354) (lf 10805715081) (lf 10805715081)) (node (lf 8120639543) (lf 983126) (lf 8120639543) (lf 8120639543)) (node (lf 53332555702301) (lf 1099000915765919782) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 8560036929110215540756) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 102264245534736) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 100063611879478) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 1004423676470984774) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 8117414160427787976742) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3178869) (lf 1098979471933669432) (lf 1204363)) (node (lf 56628540203047) (lf 918833290499686428) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 119853210615892) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 801715507710803976) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 12886237248) (lf 9002956974950468698186) (lf 15944059559947)) (node (lf 100617462112403) (lf 105565330604086) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158293) (lf 122604942622732) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889492541) (lf 8560036924712169029644) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7748434236364146507923) (lf 112163273048140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 8043645202929371578414) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1004403883919212594) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 8117414150532183326740) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 1080962876280012816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 918839883542921280) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 134155384815696) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 9003056034351061729318) (lf 3506497) (lf 3506497)))) (node (node (node (lf 565253) (lf 3441021) (lf 9002956967253887303740) (lf 565253)) (node (lf 466953) (lf 8043699236229295472668) (lf 466953) (lf 466953)) (node (lf 121509793849485) (lf 131949449314400) (lf 121509793849485) (lf 121509793849485)) (node (lf 13724936103172250681444) (lf 7748479262460251439112) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 918813498284261508) (lf 16107724912) (lf 134148204101712) (lf 918813498284261508)) (node (lf 134702322573461) (lf 112163071557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694859) (lf 122605479264276) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 8560136003903971360780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838659591) (lf 119857706909780) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311931) (lf 112162266316876) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 1004410481391730744) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 8560199058696801173524) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 7600977371862391160848) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687948871) (lf 1135012667535917120) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 134155384815724) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 9003001993354556440618) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 107212048089104) (lf 945863679390908484) (lf 13355786375)) (node (lf 1053944578863022218) (lf 981870487116922908) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 860290892048072712) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 909801896888844296) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 13087703124) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 882810541465698342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 1098955282677628940) (lf 2056439) (lf 2056439))) (node (node (lf 12416360585) (lf 13087211616) (lf 12416360585) (lf 12416360585)) (node (lf 864795044787683484) (lf 119858847809626) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925283) (lf 1044957721713770556) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 1098959680724369428) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 1080943082922999824) (lf 1319055) (lf 1319055)) (node (lf 15637979273) (lf 112156629188684) (lf 15637979273) (lf 15637979273)) (node (lf 7584210991) (lf 7231790284410349322248) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 1044932977333436466) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 990893079265935416) (lf 155655)) (node (lf 10805813393) (lf 105563585773596) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478226456770) (lf 981897974907617358) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577312605488510992464) (lf 6936741458422261956616) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 80396297311661228071944203) (lf 89620667432988) (lf 8560235114981610897478) (lf 80396297311661228071944203)) (node (lf 12886327440) (lf 12483723322) (lf 12886327440) (lf 12886327440)) (node (lf 102158438020455122562727954) (lf 860288693293219852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599027) (lf 6936642381429482881036) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 918839888039215168) (lf 3422724115) (lf 3422724115)) (node (lf 12416639157) (lf 16107044960) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 882810541734133802) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 9002776801278559600660) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 9664364560) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1135007169977778230) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 122609103142986) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 882796791798988838) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8117450201319434911804) (lf 1597587)) (node (lf 127005338427527) (lf 7084369465202851627036) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132727140421) (lf 131948912312404) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880243) (lf 7305739390291907379208) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797105876965343236) (lf 13825761358) (lf 1044946171472969802) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 12214599734) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 1004393986301149204) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 8560054939110678544396) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243039678052057092) (lf 112163273244748) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 138001394393243) (lf 837769598329110582) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 909832140035276850) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 7453367392674450538516) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 819734305072136208) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 927847082797678656) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 115461539594322) (lf 8121098345) (lf 8121098345)) (node (lf 3195205) (lf 828755795293700138) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 1044938474891575356) (lf 10000375941)) (node (lf 1333122668064718856) (lf 927827290917290012) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 112713499443340) (lf 122605479125012) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104664461493) (lf 9002857859474782650376) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 16913031292) (lf 1044956067077619804) (lf 1171471)) (node (lf 134702859460757) (lf 119859653066816) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608357357895706) (lf 1044940126843371540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 8117450174931155845132) (lf 1056891) (lf 1056891))) (node (node (lf 1499287) (lf 131954482479188) (lf 1499287) (lf 1499287)) (node (lf 1423205656064114716) (lf 1080976072835465292) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13060808272824844976194) (lf 1004418177973239864) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3375389) (lf 990873288056635412) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939724) (lf 8855355968876922372112) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504384708614) (lf 927853679196356684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126030764498567338) (lf 6936606350433440595976) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408207) (lf 9002839868166017318962) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 1098986069003206724) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 85769960816668) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523155985) (lf 1004411577682149384) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528440393833) (lf 9002920909869565952008) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361898505) (lf 138551552802940) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669479) (lf 13825212494) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 909832139229970470) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 8560280119092047478796) (lf 2023663) (lf 2023663))) (node (node (lf 1319049) (lf 85771570872336) (lf 1319049) (lf 1319049)) (node (lf 1135011022429913244) (lf 138550545711200) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 1004413780731969604) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 8560054953404329705510) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 79171280355344) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 9298140910026889052236) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 7748299118475156291592) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 7453331383668640809016) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 8117513249515194957880) (lf 1138821)) (node (lf 12953329809) (lf 10469687324) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 113257751511118) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 8560054936911655288840) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624254603) (lf 11678277678) (lf 1044943972449714246) (lf 13624254603)) (node (lf 131954281660560) (lf 1474644) (lf 131954281660560) (lf 131954281660560)) (node (lf 133055068520594) (lf 1004410478438940684) (lf 133055068520594) (lf 133055068520594)) (node (lf 16846315739) (lf 7748299120674179547148) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 105564055797824) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 945860936517435434) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304157569216) (lf 7748461254658811691028) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 33537051025429) (lf 9664659472) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526433) (lf 864793391090106426) (lf 12953526433) (lf 12953526433)) (node (lf 16040927463) (lf 122609103372362) (lf 16040927463) (lf 16040927463)) (node (lf 3178813) (lf 9002893904764476096550) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8117477222917199183932) (lf 1409359877)) (node (lf 1035923583015338118) (lf 837755300651417628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 138546787582036) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224480056519836713138) (lf 8117396129536604045320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787531) (lf 1335382) (lf 1044950569250865232) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 105565599039546) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 1004400583371014164) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 7231952416195958210572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99516339626131) (lf 981897979403911246) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260044443) (lf 1135009372759359546) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555735073) (lf 990896933328093234) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457291) (lf 8560172037099036901396) (lf 3457291) (lf 3457291))) (node (node (lf 88521223348365) (lf 7527136352371890192400) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 105559559405632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957033582820) (lf 1044956072647655516) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342661) (lf 882798990822244394) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 7748524331441874059332) (lf 1105927)) (node (lf 1342130966160039946) (lf 927827293198991388) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 44535523139655) (lf 1004379691844468744) (lf 44535523139655) (lf 44535523139655)) (node (lf 134706416615604) (lf 7748515291257270468616) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5301985295) (lf 981891932828155950) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574676) (lf 138551351017536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003542139035) (lf 1098983322371915796) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007727) (lf 909804095912099852) (lf 1007727) (lf 1007727))) (node (node (lf 12416376981) (lf 131954482479190) (lf 12416376981) (lf 12416376981)) (node (lf 139101174472891) (lf 113261778042958) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 1044957721445335096) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8117513229723985657876) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 927820693847523344) (lf 270351) (lf 270351)) (node (lf 1630405) (lf 927853681478058060) (lf 1630405) (lf 1630405)) (node (lf 13429734148749317144652) (lf 8117197971152999383048) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342673) (lf 909824986633027634) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188959098322862084) (lf 107214464581660) (lf 9002956971651933814852) (lf 1188959098322862084)) (node (lf 11745452175) (lf 12081020974) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192781) (lf 1004418174752014344) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528306077753) (lf 74774039101448) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389073414974177288) (lf 107214598307894) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 14630469716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 1004418176765280294) (lf 51133398294557) (lf 51133398294557)) (node (lf 1827007) (lf 9003056020057410568204) (lf 1827007) (lf 1827007))) (node (node (lf 1269787) (lf 702640712344371216) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 864791189650931766) (lf 516155) (lf 516155)) (node (lf 860261) (lf 1004423676336767044) (lf 860261) (lf 860261)) (node (lf 3457327) (lf 828753596270444582) (lf 3457327) (lf 3457327))) (node (node (lf 1564823) (lf 981863890047156240) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 1080976068808933452) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 846777892263657528) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 990893080339775544) (lf 1138823)) (node (lf 19596607492) (lf 10469965852) (lf 19596607492) (lf 19596607492)) (node (lf 59928820162635) (lf 1135020364117508174) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679251) (lf 7231925392399170682888) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 12215148598) (lf 1044946171204337738) (lf 13624369291)) (node (lf 1378133375436873746) (lf 16107602032) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 64327672045651) (lf 990896930777956364) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846119099) (lf 6789149493632830849036) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 112163272949836) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 7084387489496965791790) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944732) (lf 105014769844266) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 9002839851673342902292) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 783705506442493968) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 9298239979323086733370) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 122610311200848) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 9002956955159259398182) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3219847) (lf 103361341423676) (lf 106501)) (node (lf 319497) (lf 864776896805077020) (lf 319497) (lf 319497)) (node (lf 59928551661581) (lf 8053850198) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867109) (lf 7231970428395444469768) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112710479126669) (lf 1335392) (lf 120953527566416) (lf 112710479126669)) (node (lf 101716973740181) (lf 12483035194) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248573974) (lf 882810540257738772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224522429) (lf 828739304498331660) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 99516339626117) (lf 1080977171206242382) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150619963546) (lf 105565196648512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 122607492759602) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326221) (lf 8560181044298291658772) (lf 3326221) (lf 3326221))) (node (node (lf 121508719763613) (lf 8043645186436697161744) (lf 121508719763613) (lf 121508719763613)) (node (lf 13758931077) (lf 981890278326222912) (lf 13758931077) (lf 13758931077)) (node (lf 7449960523) (lf 1099000919389798492) (lf 7449960523) (lf 7449960523)) (node (lf 3293511) (lf 93465736773674) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 918841536031588368) (lf 8117477227315245695044) (lf 4764917767)) (node (lf 129204361715851) (lf 1080949679992766492) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929432590) (lf 1004393985495842824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147495) (lf 9002893888271801679880) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 107214598996022) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508531) (lf 119860458373196) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 1004400584578973734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 9002920912068589207564) (lf 2105591) (lf 2105591))) (node (node (lf 1515671) (lf 1080983770423492698) (lf 1515671) (lf 1515671)) (node (lf 106115557138589) (lf 12080382036) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892547) (lf 1004410481660166204) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8560280123490093989908) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 927820696129224720) (lf 778263) (lf 778263)) (node (lf 1630345) (lf 1080976068271833164) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 1044932977064804402) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9731907717) (lf 918841536836894748) (lf 1044942872938086468) (lf 9731907717)) (node (lf 16040452239) (lf 11677630510) (lf 16040452239) (lf 16040452239)) (node (lf 12396644407632502292496) (lf 1098983321566609416) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872528070710259417144) (lf 945830695786921992) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956877) (lf 927848738104918074) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 16912449620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767885) (lf 1044957720237375526) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 7231871355800711905300) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 8855139796094808195088) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 927841586850152502) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1099000917779185732) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 7231970444888118886438) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627507527822) (lf 79172891050000) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 113256140800078) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 7231871349203642138632) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 7748515317645549535288) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3260771) (lf 909828285167910968) (lf 90117)) (node (lf 6509830161) (lf 12080873500) (lf 6509830161) (lf 6509830161)) (node (lf 129206375243915) (lf 113256140816462) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722695761) (lf 747672312182259720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033271307) (lf 107212853395484) (lf 1044943972181082182) (lf 5033271307)) (node (lf 16174817455) (lf 11677925422) (lf 16174817455) (lf 16174817455)) (node (lf 63228026200147) (lf 860280996711710732) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255332443) (lf 1044909887589253128) (lf 8255332443) (lf 8255332443))) (node (node (lf 720655664502898824) (lf 1080971125435793466) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120705081) (lf 14630518874) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 860285396771553322) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 747678909252026388) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 105562780467216) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 1135007169977679926) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 1044957722384859206) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 8560136018197622521894) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3277173) (lf 7453367414664683094076) (lf 1335435)) (node (lf 56628540137479) (lf 98966516170780) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625469003) (lf 1080983764853276756) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 9002812823478508863496) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 13087801408) (lf 8560280153176907939914) (lf 42333143965709)) (node (lf 133602945179827) (lf 112162400469046) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 747674511205515276) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 1080976071694614604) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 7600977388355065577518) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 882810542271004722) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 8560136008302017871892) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 7084369458605781860368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 927847081992372288) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 990907379560972370) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 9002812842170206535722) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 8560280145480326545468) (lf 9463472261)) (node (lf 860217) (lf 918820092333621276) (lf 860217) (lf 860217)) (node (lf 121509793800333) (lf 1135039055815114848) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724918087124272316500) (lf 8117414143935113560072) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 918820095555379338) (lf 1335416) (lf 9003002015344788996178) (lf 918820095555379338)) (node (lf 103916265447573) (lf 113262583201856) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357961290) (lf 945860935041040404) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 7453367388276404027404) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838921751) (lf 119859854393428) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 112162266333260) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 1004411580903374904) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 909808495837659156) (lf 3277077) (lf 3277077))) (node (node (lf 6936696433977169445004) (lf 918813494458548240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 9298239982621621616704) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 5460866824533992112136) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 1044928579286925354) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 981891930814890000) (lf 990899676335702084) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 981870488727535644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 1004406080123928584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 8117477194329896861704) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 13087703126) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 13825114190) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 8117513225325939146764) (lf 2056431) (lf 2056431))) (node (node (lf 1220745) (lf 138551552344160) (lf 1220745) (lf 1220745)) (node (lf 1135012671898730676) (lf 1080983769416859738) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990851) (lf 105015977803836) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 6789167522324991524902) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 79172890951696) (lf 1564833) (lf 1564833)) (node (lf 1908873) (lf 1080976068271849548) (lf 1908873) (lf 1908873)) (node (lf 7449960527) (lf 7305577260705321746440) (lf 7449960527) (lf 7449960527)) (node (lf 3490135) (lf 9003056040948131495986) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 1044936275599687736) (lf 155659)) (node (lf 12953329821) (lf 112160655638556) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 8855419053356566134862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242064) (lf 7231889363602151653384) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9597722763) (lf 107212853477404) (lf 9002956972751445442630) (lf 9597722763)) (node (lf 16107700398) (lf 12886376512) (lf 16107700398) (lf 16107700398)) (node (lf 133605361344659) (lf 1004403881369075724) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 927847087293972544) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 983136) (lf 12953526455) (lf 12953526455)) (node (lf 68725718491165) (lf 1004410480452206634) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050865) (lf 6936804515414115024916) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 9664380944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559225) (lf 7600923351756606799930) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 1004418179181199434) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 7748515307749944885286) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 8560172059089269456956) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 819740902141902876) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 8053850196) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315731) (lf 7453313342881852227592) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474035109892) (lf 13826023502) (lf 9003056054142271029322) (lf 9887797112474035109892)) (node (lf 133603213631667) (lf 131953610063926) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509879364) (lf 860280997248581652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 114852675792889672658288700) (lf 801717704855011340) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981046450943836164) (lf 1135019269370642508) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 100067638411318) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 105015306485810) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 882786896194338836) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 7084387473004291375120) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042086981) (lf 927847084408291392) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 122609640243282) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227973) (lf 8560118005998136262698) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 9003056046445689634876) (lf 13221601413)) (node (lf 58827831894059) (lf 8043708243428550230044) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960038027404) (lf 105014501302310) (lf 120960038027404) (lf 120960038027404)) (node (lf 138554908754148) (lf 7305793433487435923464) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154255887) (lf 107214464729134) (lf 9003056064037875679324) (lf 3154255887)) (node (lf 846777897163571348) (lf 12885688384) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510733439179) (lf 1044957719029415956) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 8560172032700990390284) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 138551552344148) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465884) (lf 1135019268364009548) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892581) (lf 990896933730746424) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1044916484390387732) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 918813496874467344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 8043708269816829296716) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930637) (lf 7231754255613330292744) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 8560136024794692288562) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 8117513256112264724548) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1134992876326617116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192783) (lf 1004413776705437704) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528440393785) (lf 945830694042075144) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44531361882121) (lf 918841538581725238) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 131955220676686) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1004413778718703654) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 990868891083964428) (lf 2023647) (lf 2023647))) (node (node (lf 1515681) (lf 6862891436130552741904) (lf 1515681) (lf 1515681)) (node (lf 1135012671898681500) (lf 7084387493895012302902) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7315726437) (lf 107757508788287) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 801731998506172454) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 1080943082923016208) (lf 1564827) (lf 1564827)) (node (lf 58829040082955) (lf 1080976068271931468) (lf 58829040082955) (lf 58829040082955)) (node (lf 16175194347) (lf 8117233999950018412552) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 846777890384609336) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 945857084065988664) (lf 1204357)) (node (lf 1368227) (lf 119857237147676) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 1135020364117311566) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 765686710691774472) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476787339) (lf 1474723) (lf 9003056051943247773766) (lf 11476787339)) (node (lf 16107700368) (lf 1474646) (lf 16107700368) (lf 16107700368)) (node (lf 1089990970752647314) (lf 909832137485139980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315707) (lf 8559955859918876213260) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 1080969474624847936) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 16912449656) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053652125) (lf 990896932791222314) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 8117396136133673811988) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 138548129792016) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559289) (lf 927843785873408058) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 1098989372571549770) (lf 16577798375) (lf 16577798375)) (node (lf 3244349) (lf 1044926379995037734) (lf 3244349) (lf 3244349)))) (node (node (node (lf 73733) (lf 3506553) (lf 8560199080687033729084) (lf 73733)) (node (lf 1035927981061849222) (lf 7600923335263932383260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 119853210615894) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093899) (lf 1597526) (lf 115455969345616) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 112162668904506) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 860288693830090772) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067049149) (lf 828739302619283468) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312389) (lf 981897981551394894) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 918839889180065856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695248) (lf 1004423675128807474) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178765) (lf 882786898073387028) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 7600923328666862616592) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 1080969471202066496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1044957723861254236) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 8560199070791429079082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 10939924496) (lf 9002902928456405270596) (lf 1543577607)) (node (lf 1342130966965346314) (lf 9298086840443081441308) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 61028331806791) (lf 860268901815189512) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135041812513980596) (lf 8117450172732132589576) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956875) (lf 107214061436974) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675520925844) (lf 113263388508236) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 8117477196528920117260) (lf 974959) (lf 974959))) (node (node (lf 1237141) (lf 138551552344150) (lf 1237141) (lf 1237141)) (node (lf 103916399665309) (lf 1080977172347093070) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876131) (lf 122607895412792) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 8560235087493820203028) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 8043708236831480463376) (lf 221207) (lf 221207)) (node (lf 15637995717) (lf 112155958083660) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408012) (lf 8559919828922833928200) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162451) (lf 9002920932959310135346) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9731907719) (lf 837759151358033948) (lf 8560280149878373056580) (lf 9731907719)) (node (lf 16040452267) (lf 105564793733166) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 1004423672310235144) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872528070710259515496) (lf 1098953083654373384) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035389081661512728588) (lf 1135014320695902262) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 786516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 990896932522786854) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 1098955282677858316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 702640712478588944) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 864791190456238134) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1044957722250641476) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 8560118003799113007142) (lf 3506479) (lf 3506479))) (node (node (lf 1826967) (lf 8855419019271705673744) (lf 1826967) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 9298239989218691383372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 6272640657369000624136) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 9002857885863061717048) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 9003002001051137835064) (lf 1204359)) (node (lf 1368103) (lf 138548935098396) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 6443155540) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679219) (lf 801715505831755784) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 13087719478) (lf 111057922818122) (lf 13624500363)) (node (lf 1378164161762451474) (lf 1474680) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 51132995624981) (lf 1004423672578670604) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298289549712696230074) (lf 6936723446222775697420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013756563) (lf 112163272966220) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 837765193840148526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763637916) (lf 1098983323848310826) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227907) (lf 7231970434992514236436) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569877) (lf 864790094165835792) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 1135009369001230394) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 127556167467088) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 8560280133385698639910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1098981670956695612) (lf 4630618117)) (node (lf 860199) (lf 8855301932278463594524) (lf 860199) (lf 860199)) (node (lf 59929625468941) (lf 138546787385430) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867093) (lf 7305757404690416893960) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093893) (lf 1597536) (lf 1098999263142838352) (lf 112710479093893)) (node (lf 134702591025331) (lf 131953878499386) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 1004410478975811604) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 9002839847275296391180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 810733704834072708) (lf 113262784872526) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 1080969475765698624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450596896) (lf 1098983324385181746) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375377) (lf 9002902902068126203924) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 864770299735310352) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369543813) (lf 8855419045659984740416) (lf 15369543813) (lf 15369543813)) (node (lf 8255266891) (lf 127558314983528) (lf 8255266891) (lf 8255266891)) (node (lf 3162443) (lf 1098971775352045610) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 927831143100301328) (lf 8560199085085080240196) (lf 4765048839)) (node (lf 837765199679471754) (lf 85769960718364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 1004396184519131144) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 8560181037701221892104) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 107214867431482) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 13690994764) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 860288695038050342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 990868890010124300) (lf 2105583) (lf 2105583))) (node (node (lf 10805747849) (lf 1135026965952036954) (lf 10805747849) (lf 10805747849)) (node (lf 139101174472885) (lf 131953475846228) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892515) (lf 105015977574460) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 9003001981259928535060) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 9298086833846011674640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637995657) (lf 112158239785036) (lf 15637995657) (lf 15637995657)) (node (lf 7584211051) (lf 6567707497755597504520) (lf 7584211051) (lf 7584211051)) (node (lf 3424597) (lf 97863783284786) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122437) (lf 927831143905607708) (lf 9003056050843736145988) (lf 1122437)) (node (lf 96218744414351) (lf 11677646894) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540220432) (lf 1099000913752653832) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13872528070710125199416) (lf 9002956938666584981512) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731956873) (lf 107214866645050) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 14630469718) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 105014501408806) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 7305658332095684329492) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 702640714760290320) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 9298086854736732602422) (lf 1564855) (lf 1564855)) (node (lf 958565) (lf 1004413780866187334) (lf 958565) (lf 958565)) (node (lf 3227955) (lf 7453331373773036159014) (lf 3227955) (lf 3227955))) (node (node (lf 2214830097) (lf 1134986279256850448) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 1080977167783460942) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 7453232278088559411208) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 8117450199120411656248) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 909828287046959160) (lf 155653)) (node (lf 6510092321) (lf 100066027552796) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 1080977167783477326) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186193) (lf 9002758780282980319240) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5033385995) (lf 981874339434151964) (lf 1098987168514834502) (lf 5033385995)) (node (lf 16174669969) (lf 138550143057966) (lf 16174669969) (lf 16174669969)) (node (lf 63228026216531) (lf 860285394758287372) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332411) (lf 9003056017858387312648) (lf 8255332411) (lf 8255332411))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695606) (lf 131956025983066) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718556749) (lf 1004403883382341674) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969249) (lf 9002758786880050085908) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 112159850332176) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 100062001283126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134155989721284) (lf 122608834936902) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473719) (lf 846767996659007526) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3309941) (lf 882808886426894396) (lf 1597579)) (node (lf 100617059360903) (lf 98966516269084) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 119854821228628) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662515) (lf 6936804508817045258248) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 13691543628) (lf 990902975944425546) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 12214501430) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995510293) (lf 1099000914021089292) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 9002758782482003574796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243008891726479364) (lf 1080976068271767619) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 103916399583387) (lf 918829987938271278) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1004410480989077554) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 846758101054357524) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 819734302790434832) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 927847082126590016) (lf 1663171) (lf 1663171)) (node (lf 8121032807) (lf 1004423677276291154) (lf 8121032807) (lf 8121032807)) (node (lf 3547567) (lf 6936804527508742930474) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 990895279363031100) (lf 10000343173)) (node (lf 860169) (lf 9298077833243826683932) (lf 860169) (lf 860169)) (node (lf 120960038027460) (lf 138546787582048) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936101522781798484) (lf 8560136001704948105224) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 918820095354028164) (lf 1597560) (lf 9003056058540317540434) (lf 918820095354028164)) (node (lf 134702859493557) (lf 12885590080) (lf 134702859493557) (lf 134702859493557)) (node (lf 104575551798932480008470554) (lf 1004418175557320724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1139548161054572732) (lf 882782498147827724) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237139) (lf 10939531348) (lf 1237139) (lf 1237139)) (node (lf 68723839311901) (lf 981896881033134156) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 1004413779926663224) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 9002920916466635718676) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 918813494592765968) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687883271) (lf 1135012667536113728) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 6124949611188743929864) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 7231952437086679138354) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 89619862126608) (lf 1044942872669454404) (lf 13355835527)) (node (lf 1433647) (lf 9298140883638609985564) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 882810539452432392) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 8560199052099731406856) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 119859855130714) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 13825130574) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817045) (lf 891817740720455718) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 8560235083095773691916) (lf 2056415) (lf 2056415))) (node (node (lf 1515669) (lf 131954482544752) (lf 1515669) (lf 1515669)) (node (lf 9298023808194401697948) (lf 1135026964945403994) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1990819) (lf 1098983325056270396) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 6936741474914936373286) (lf 3326245) (lf 3326245))) (node (node (lf 1826977) (lf 1134986279256752144) (lf 1826977) (lf 1826977)) (node (lf 127556637982856) (lf 981896875395989580) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449927759) (lf 7453151213295266594824) (lf 7449927759) (lf 7449927759)) (node (lf 3359067) (lf 1098976173398786098) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 9518817189505810874372) (lf 3244397) (lf 101162318168120) (lf 9518817189505810874372)) (node (lf 1319057) (lf 113260167282716) (lf 1319057) (lf 1319057)) (node (lf 8634004080183119200394) (lf 9298140911126400680014) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323209296) (lf 765686708812726280) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10403029131) (lf 1134996726765027356) (lf 8560280150977884684358) (lf 10403029131)) (node (lf 16107552912) (lf 13691682892) (lf 16107552912) (lf 16107552912)) (node (lf 133055538421954) (lf 860290892316508172) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980599003) (lf 7453151215494289850380) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 927848738507571264) (lf 5570453523) (lf 5570453523)) (node (lf 12953526453) (lf 16912449632) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766861) (lf 909832139498405930) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050817) (lf 7231952420594004721684) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 9664462864) (lf 1286173) (lf 1286173)) (node (lf 12953559201) (lf 864793389479493690) (lf 12953559201) (lf 12953559201)) (node (lf 7986798663) (lf 1004423676739420234) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 8560172046994641551398) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3408249) (lf 9002893916859104002108) (lf 1089541)) (node (lf 819750800901554310) (lf 837755299040804892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 138546787385428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 828737103596027912) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461060) (lf 1335380) (lf 1098989367538319434) (lf 9887797112474236461060)) (node (lf 6863008549520194945170) (lf 12214796342) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544200348022960848916) (lf 1004396185324437524) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852675792889672121417788) (lf 8560090967907697573900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 113262784577614) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 864793395116638266) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 122607492530226) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 7748515297854340235284) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 837748703581650960) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412128261) (lf 9298086860234290741312) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175145191) (lf 1098993770618060882) (lf 16175145191) (lf 16175145191)) (node (lf 3260741) (lf 9002839863767970807850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 7453376426261984362564) (lf 13221666949)) (node (lf 1342104577880973322) (lf 927827291588378652) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 990904631520952460) (lf 105014769737770) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135041812513980596) (lf 7453367386077380771848) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 107214061338670) (lf 1098999263142969436) (lf 5301739535)) (node (lf 1098981675520925874) (lf 131954281152576) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003542139083) (lf 105013293449236) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 882782500026875916) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 119859854393430) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187765) (lf 113261777944654) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925349) (lf 1004423675531460664) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 81371108868116) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615890572) (lf 9298077826646756917264) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 927853679867445324) (lf 13893165191) (lf 13893165191)) (node (lf 110016824881924623630630988) (lf 7453115184498247565320) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490127) (lf 882803388868755506) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 8560235113882099269700) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 9298239962830412316700) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412305) (lf 122604673957896) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926621122665) (lf 990866690986868744) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 44532435656713) (lf 107214598209590) (lf 44532435656713) (lf 44532435656713)) (node (lf 135801968418983) (lf 13825409102) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294605) (lf 105014501179430) (lf 51133398294605) (lf 51133398294605)) (node (lf 1958111) (lf 9003001976861882023948) (lf 1958111) (lf 1958111))) (node (node (lf 1515657) (lf 7084252365015470014480) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 837769591886659638) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 122608700489796) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 9002812839971183280166) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 79172890968080) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 112158239883340) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 8559955857719852957704) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 8117414170323392626744) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 9002956965054864048184) (lf 1335429)) (node (lf 1400995) (lf 10469769244) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 1080977168320561230) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663541480) (lf 6789203534629336137736) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624270987) (lf 1474627) (lf 945866977925791818) (lf 13624270987)) (node (lf 1466419) (lf 14631207002) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 945860934504169484) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 666609717912698892) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232299) (lf 837768498414829614) (lf 67624059232299) (lf 67624059232299)) (node (lf 138553297944780) (lf 1004423674591936554) (lf 138553297944780) (lf 138553297944780)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075))) (node (node (lf 33537319477269) (lf 7527055287578597376016) (lf 33537319477269) (lf 33537319477269)) (node (lf 9445602264933595545760) (lf 102262635233338) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 1099000918181838922) (lf 15638257863) (lf 15638257863)) (node (lf 3277117) (lf 91266713518118) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 990895278289190972) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 864776895999770652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 1080983764853276758) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867123) (lf 828737105475076104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321394720901) (lf 14631067738) (lf 1098993765584617552) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 113262180548666) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672326) (lf 1004403881905946644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224719069) (lf 8117396131735627300876) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12147990677) (lf 113260637192270) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150620029098) (lf 927847088434823232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600452128) (lf 1044957721042681906) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244301) (lf 9002893894868871446548) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 864770298930003984) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115943859833552900) (lf 105561170018368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742795) (lf 122610311331932) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 990885382684540970) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 909834882237677636) (lf 2617319431)) (node (lf 102816082649227) (lf 981870486714220572) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 1004384089891045384) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554908639412) (lf 8560172030501967134728) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 9731956871) (lf 1080971124630487086) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 13690896460) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 860280998456541222) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 8560199054298754662412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416376969) (lf 119857706958938) (lf 12416376969) (lf 12416376969)) (node (lf 139100906021045) (lf 12080300116) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 1099000916973879352) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 945837292856688660) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 927820694518611984) (lf 221199) (lf 221199)) (node (lf 13356277897) (lf 981896874993287244) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590604) (lf 630578721870413832) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227987) (lf 945853783786258482) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9731907719) (lf 878304192388087836) (lf 990899677409542212) (lf 9731907719)) (node (lf 11745419407) (lf 112161863598126) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418129) (lf 1044957718224109576) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872528070710259515448) (lf 8117513223126915891208) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389081661512728584) (lf 864793393975787578) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 16107044948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 1004423674323501094) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 6567788569145960087572) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 8043483056850111528976) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 9298023804341949300790) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 107764958199876) (lf 7315693637) (lf 7315693637)) (node (lf 3522863) (lf 828753598149492774) (lf 3522863) (lf 3522863))) (node (node (lf 1564815) (lf 9298140877041540218896) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 113255469711438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 6789149491433807593480) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 7453367412465659838520) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1044936275868319800) (lf 1335431)) (node (lf 3691372583) (lf 837768497206870044) (lf 3691372583) (lf 3691372583)) (node (lf 51132458688581) (lf 131948912230484) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 7748434226463977652232) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 12483584058) (lf 1098989367538090058) (lf 7453250302387237781643)) (node (lf 1378164162030886930) (lf 16912908412) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 64327135158341) (lf 1044957718492545036) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 7231871351402665394188) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 981896882039767116) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 864786791604420654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 1099000916034355242) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3252619) (lf 7453331363877431509012) (lf 3252619) (lf 3252619))) (node (node (lf 51131384569869) (lf 918833289694380048) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 7600977398250670227520) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 127558314950736) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 9003001991155533185062) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3391869) (lf 8117513251714218213436) (lf 172037)) (node (lf 7046897703) (lf 864776898415689756) (lf 7046897703) (lf 7046897703)) (node (lf 121509793849541) (lf 119854821277786) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306045013) (lf 7453331357280361742344) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 702640716170477700) (lf 16107462768) (lf 127550597431376) (lf 702640716170477700)) (node (lf 103915996995733) (lf 12483231802) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 846753701128798220) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1135012671294242880) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1099000916571226162) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 909808493958610964) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 864770301345923088) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878448541828) (lf 1080969471202164800) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 1099005867393450088) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 8117513241818613563434) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 909834884116725828) (lf 9597689991)) (node (lf 1053944579064422562) (lf 1134992876326518812) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 860288693024784392) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 891787500258377736) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 105565197197376) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1004403883113906214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 1044912086343876620) (lf 2105567) (lf 2105567))) (node (node (lf 12416458901) (lf 131952334995552) (lf 12416458901) (lf 12416458901)) (node (lf 139101174472861) (lf 138550545711188) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 945860937725395004) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1044916484659019796) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 981863889644453904) (lf 1319067) (lf 1319067)) (node (lf 1908933) (lf 1135019264605585484) (lf 1908933) (lf 1908933)) (node (lf 7584211047) (lf 6789068426640514777096) (lf 7584211047) (lf 7584211047)) (node (lf 3359063) (lf 1098976173398556722) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187977) (lf 927848736091652124) (lf 1098986069003436100) (lf 1187977)) (node (lf 131403384971407) (lf 119858445107246) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 860268902083624972) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 8560280116893024223240) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 107214866661434) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 786518) (lf 4362543159) (lf 4362543159)) (node (lf 53332555767837) (lf 122606687453222) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 7453232284685629177876) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 100061330178102) (lf 1564847) (lf 1564847)) (node (lf 827461) (lf 122608834707526) (lf 827461) (lf 827461)) (node (lf 3277107) (lf 846767994779959334) (lf 3277107) (lf 3277107))) (node (node (lf 4362346525) (lf 1080943083460100112) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 113257751412814) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 747672310303211528) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162467) (lf 8560172056890246201400) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 945857082321141816) (lf 90119)) (node (lf 1319069) (lf 102265050841116) (lf 1319069) (lf 1319069)) (node (lf 120410416439435) (lf 1135020364117229646) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 6789167505832317108232) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 981891931620196380) (lf 8117513257211776352326) (lf 5033517067)) (node (lf 16174817425) (lf 12215287862) (lf 16174817425) (lf 16174817425)) (node (lf 50033618214931) (lf 1004400582834143244) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 1098953083654602760) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 1135014320964337722) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 138553095848026) (lf 106115288719541) (lf 106115288719541)) (node (lf 51132995575837) (lf 860290894329774122) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969217) (lf 6936741465019331723284) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 113259361976336) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 100063611977782) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 1099000917913403462) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 9002857875967457067046) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3342709) (lf 7748515319844572790844) (lf 1335443)) (node (lf 127005875364007) (lf 1135006072613863452) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1135026961187029076) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 7231952413996934955016) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000833945388945089052676) (lf 13691805772) (lf 9003002010946742485066) (lf 81000833945388945089052676)) (node (lf 133603213615283) (lf 12214517814) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045589) (lf 860278798225293332) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 765688907835981836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046450943836164) (lf 1080976073842098252) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 927837187193028654) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1004411580500721714) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 9002857866071852417044) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 819734303461523472) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 8043708263219759530048) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 1044957723190165586) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178821) (lf 7231952432688632627242) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 9003002003250161090620) (lf 13221568645)) (node (lf 7046897673) (lf 927827290783072284) (lf 7046897673) (lf 7046897673)) (node (lf 990904631520952460) (lf 1135039055815180400) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664576181) (lf 846751503984590856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918820095555379332) (lf 16912769148) (lf 1098993765584830546) (lf 918820095555379332)) (node (lf 134702591025301) (lf 12885606464) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 7748515293456293724172) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1237127) (lf 13087014996) (lf 1237127) (lf 1237127)) (node (lf 1423205656265465914) (lf 112162266415180) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942187) (lf 122607895183416) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 945837291111841812) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 918813495263854608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 927853679062138956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 6789032397843495747592) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 8117396152626348228658) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 107212048171024) (lf 107759387934788) (lf 11208417415)) (node (lf 61026049810471) (lf 1080949679992864796) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 1004410478170505224) (lf 62127843434573) (lf 62127843434573)) (node (lf 135805928259766) (lf 909801898767892488) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1187857) (lf 13087703136) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 119860592590926) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817037) (lf 1004411579695415334) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056383) (lf 9002956940865608237068) (lf 2056383) (lf 2056383))) (node (node (lf 12416458889) (lf 1135039060579942512) (lf 12416458889) (lf 12416458889)) (node (lf 1135012671898730652) (lf 131953475846240) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522857) (lf 765703201487142950) (lf 3522857) (lf 3522857))) (node (node (lf 1269911) (lf 981863889644470288) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 666607517010395144) (lf 7449927727) (lf 7449927727)) (node (lf 3391835) (lf 7231970454783723536440) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1098979471933440056) (lf 1106053)) (node (lf 1581217) (lf 10469670940) (lf 1581217) (lf 1581217)) (node (lf 8634058123378647646346) (lf 1080977167783559246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132188991568) (lf 8117333079141820743688) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11476770955) (lf 1135014318951071772) (lf 9003002008747719229510) (lf 11476770955)) (node (lf 131954281660560) (lf 13825900622) (lf 131954281660560) (lf 131954281660560)) (node (lf 119860928987282) (lf 882810539720867852) (lf 119860928987282) (lf 119860928987282)) (node (lf 16980598971) (lf 666609716033650700) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 105564055699520) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 16107110512) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733389981) (lf 105014769614890) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 828743700665794580) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944730714125) (lf 131951059927056) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559293) (lf 8855301948771138011194) (lf 17248559293) (lf 17248559293)) (node (lf 6912794663) (lf 1044957722653294666) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 882796793678037030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3424633) (lf 8560181066288524214332) (lf 872488965)) (node (lf 1035927981531652258) (lf 8855274910680699322396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625501773) (lf 1135039055815114836) (lf 59929625501773) (lf 59929625501773)) (node (lf 16309182643) (lf 7748461248061741924360) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 1597524) (lf 990907372917112912) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 138550679928886) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12544308438262509879316) (lf 860285395295158292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139105067245789) (lf 9002812825677532119052) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12147925139) (lf 113262784593998) (lf 12147925139) (lf 12147925139)) (node (lf 138001260109979) (lf 102266661765178) (lf 138001260109979) (lf 138001260109979)) (node (lf 70925010313297) (lf 945860937054306354) (lf 70925010313297) (lf 70925010313297)) (node (lf 3326217) (lf 8117450179329202356244) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730843) (lf 9297996761853464100880) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940565911115702338) (lf 981890277923520576) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175145189) (lf 1099000918718709842) (lf 16175145189) (lf 16175145189)) (node (lf 3293509) (lf 8560136020396645777450) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882786900221427845) (lf 3539327) (lf 891820483728162884) (lf 882786900221427845)) (node (lf 1342130966965370923) (lf 8855364982673246896156) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120960037978252) (lf 127558314950719) (lf 120960037978252) (lf 120960037978252)) (node (lf 138554908754100) (lf 882780299124572168) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 3154239499) (lf 107214061355054) (lf 1099005860212736104) (lf 3154239499)) (node (lf 1098979476296319124) (lf 12885884992) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 122605479493652) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 9002893890470824935436) (lf 1007735) (lf 1007735))) (node (node (lf 10134659209) (lf 13087014998) (lf 10134659209) (lf 10134659209)) (node (lf 106115557187741) (lf 981897980544761934) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 1044940129259290680) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1098959680724140052) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 927820693713305616) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 8855365009061525962828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408036) (lf 630578719991365640) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211601) (lf 9002893911361545863218) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 13087506460) (lf 945863681135755332) (lf 1122313)) (node (lf 11745452199) (lf 1134992876326813724) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434513) (lf 945860934235734024) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926621122617) (lf 1044909887320621064) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 82209907356971112272592904) (lf 107214598225974) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968418967) (lf 138552290541646) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605909) (lf 945860936248999974) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 1044912086612508684) (lf 1958079) (lf 1958079))) (node (node (lf 828750302433935496) (lf 7600761199080276983824) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 532543) (lf 7600923349557583544374) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 7231952430489609371686) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 1134986279256768528) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 1135019264605683788) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 666607518889443336) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 8560136028093227171896) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 8560280143281303289912) (lf 1597573)) (node (lf 1466531) (lf 131951865233436) (lf 1466531) (lf 1466531)) (node (lf 51132727140427) (lf 9298239990318203011150) (lf 51132727140427) (lf 51132727140427)) (node (lf 1990771) (lf 6936777487219280986120) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1597620) (lf 990902974870585418) (lf 11476885643)) (node (lf 63225878470707) (lf 1474656) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 1004418175020449804) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 9002677717688710758412) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 927853684363739212) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 98967724130350) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510666272924) (lf 1044957720505810986) (lf 121510666272924) (lf 121510666272924)) (node (lf 3195139) (lf 828743702544842772) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 7600842263873569800208) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 1135009369001033786) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 122609640030288) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1098969576328790054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1044938474622943292) (lf 1409392645)) (node (lf 466983) (lf 8043645193033766928412) (lf 466983) (lf 466983)) (node (lf 51132458639373) (lf 131948912312406) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528306159701) (lf 9002839845076273135624) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112709673787525) (lf 14631329882) (lf 1044956066809086032) (lf 112709673787525)) (node (lf 103916265447603) (lf 12482936890) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104422856248672278) (lf 860290892853379092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719037) (lf 8560117989505461846028) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12147925125) (lf 113262784675918) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150620029082) (lf 105565196550208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 105015306715186) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 7748524305053594992660) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 864770299064221712) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369609413) (lf 105559559422016) (lf 15369609413) (lf 15369609413)) (node (lf 7315742763) (lf 1098999268176199772) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 1044928579018293290) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 878304191582781456) (lf 7748542345840383574084) (lf 4764803079)) (node (lf 129205167055019) (lf 85768350105628) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 860278797419986952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 882780301003620360) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 1135014320159031342) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 13690912844) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 860285396503117862) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 909804097791148044) (lf 2105595) (lf 2105595))) (node (node (lf 1237129) (lf 119859854442586) (lf 1237129) (lf 1237129)) (node (lf 139100906021021) (lf 119858847760468) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 882810542942093372) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 9002956945263654748180) (lf 3473695) (lf 3473695))) (node (node (lf 188431) (lf 8855364976076177129488) (lf 188431) (lf 188431)) (node (lf 1908935) (lf 112156629172300) (lf 1908935) (lf 1908935)) (node (lf 13429788193594314358860) (lf 9002641686692668473352) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277139) (lf 990889780731052082) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122439) (lf 864780749122306076) (lf 9003002007648207601732) (lf 1122439)) (node (lf 16040452263) (lf 113261375242286) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 122604674187272) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872496543863466164280) (lf 8560235080896750436360) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035389081661512712200) (lf 918841538850160698) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651826838) (lf 983124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1044940128051331110) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 6936723450620822208532) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 702640713149677584) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 927841584568451126) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 122608700719172) (lf 893029) (lf 893029)) (node (lf 3162419) (lf 9002839861568947552294) (lf 3162419) (lf 3162419))) (node (node (lf 1826959) (lf 1080943082923098128) (lf 1826959) (lf 1826959)) (node (lf 99740291233316286277107722) (lf 981897974504915022) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 6936723444023752441864) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 882806687403638840) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 9003056044246666379320) (lf 1597575)) (node (lf 30239724199943) (lf 864790094971142172) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710789) (lf 138546787303508) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 8560090965708674318344) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 13087752250) (lf 8117513259410799607882) (lf 1155085)) (node (lf 102816619602099) (lf 102266795671606) (lf 102816619602099) (lf 102816619602099)) (node (lf 46734814781461) (lf 105012756578316) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732019261) (lf 747674509326467084) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 112161125564492) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 864786791738638382) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297830044) (lf 860288695843356722) (lf 138553297830044) (lf 138553297830044)) (node (lf 3285391) (lf 846758099175309332) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 98965710962704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 918839882737614912) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 14966161488) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 1044926380263669798) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 8560235109484052758588) (lf 4630683653)) (node (lf 7046750217) (lf 918820091528314908) (lf 7046750217) (lf 7046750217)) (node (lf 112713566560397) (lf 1135026961187078234) (lf 112713566560397) (lf 112713566560397)) (node (lf 112434676557187077582389332) (lf 846751502105542664) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7526974222789667537028) (lf 16107044931) (lf 1099005860212703312) (lf 7526974222789667537028)) (node (lf 134702859460787) (lf 138550948364346) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626206978123) (lf 1004413777510744084) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 8117414146134136815628) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838659603) (lf 13086933076) (lf 5838659603) (lf 5838659603)) (node (lf 35738222026781) (lf 927853685504589900) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 882810542673657912) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 7748542319452104507412) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730837) (lf 9298023783451228373008) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 105561170116672) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 134153237332076) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 9002956957358282653738) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 107212048072720) (lf 9002920942854914785348) (lf 11208302727)) (node (lf 1053937981793255562) (lf 981870486714236956) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 1004403881100640264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986798647) (lf 9002902895471056437256) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 112163273736268) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 13691191372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 860290894061338662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 76973062357004) (lf 2105535) (lf 2105535))) (node (node (lf 1319061) (lf 131954482479200) (lf 1319061) (lf 1319061)) (node (lf 139100905971869) (lf 119858847760470) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925315) (lf 1044940129527726140) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 9003056024455457079316) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 79171280338960) (lf 1319063) (lf 1319063)) (node (lf 1613961) (lf 981896874993303628) (lf 1613961) (lf 1613961)) (node (lf 7584211023) (lf 6936642379230459625480) (lf 7584211023) (lf 7584211023)) (node (lf 3408215) (lf 9003001997752602951730) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 89620667334684) (lf 9002920943954426413126) (lf 1138699)) (node (lf 8781505959233624260750) (lf 11677728814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 1004384090159480844) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615707) (lf 990866692060708872) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 981891933633462330) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023607) (lf 16107044950) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057741) (lf 1098983323579875366) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 7748380189865518874644) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 12080775184) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 1080963973643927606) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1004418178912763974) (lf 16443580645) (lf 16443580645)) (node (lf 3326259) (lf 7748479278952925855782) (lf 3326259) (lf 3326259))) (node (node (lf 6509830173) (lf 9298239956233342550032) (lf 6509830173) (lf 6509830173)) (node (lf 129207314784459) (lf 1135020364117213262) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 8117315064743311228936) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 882806689282687032) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p32574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fe91f8eff09523e2a91fc4a1093a3be291ec4fd240948ee0fe833f247305cc0d05237894241aa91ac4a9094241b2919c7010a4e48bc23f87e50fce212441f87ef0fbe14dc0e784b6a4631c0427e921b03fe1fec0d087518f4a1d42902c205240948be0bb868708fe131a916c07d245708340b752298d1e0cd229dc5230a75489e2f685eb0acd48961bd814905e1488e0bc802aa44307fc27e921f8a461c0429b8673243b1fcc417c831105d486e29181ff09fa14da90bce451ba6065c6f64dc3a42e486c0cd819d1b85486e6f581971ba148662cb85b0a42f377c6e481991c85485613b86110515484e20f84391db148463bb87a6a41f3d6c83b849f2185483636c86e10d79482e1cc803f025247041d944918c5e124255ecabd14313e667828f99093e3e42904ccd31b5e127c6bc502d9e4e410424f902c8923047c248520789e213f461e52058a461c2429b916b070d480e0ba847f098948061d285c70acd2af6567833f157947fe0249110a247012c891433786f20cda8fec1dd03ce05ba1dec43d077947ee0f281f302dd47e68f491f7840e079c0e351f5822a124a8f9c2b5005609540c28338a3e31b6c36151ef80be08ca8f6c52b091947ae2cf859b0de547a6103816ea3cf0e9c08a8490a3cb1a3c19b41cd8e1607328f1c70d072947861d38490a3bf052417b5053a0a6417c2289068a3bb084c2cb822ea2070ddc107835b07291dbe30691030edd476e065826c86730de419c51d986f21a3c19c51d782fa07228eac5c7013609822fcc5f90bea159a8e9c08104a53b4e76991d31d92107c77551d39da6474c20e8ecca3a7108c769ced71da610d476151d1a1fe1cca87ec39d0b7a43f48e551cf884a108483a51cd807647228e5c08704a547262ba83b48f5f1fb43d751c7821600f4250911d0e871d0c09447458fda1d128e2c6130c221bca8e1c6bb0c9d47063d887478f2e1d1a8dfce751d02127472951bd886a10dc6ea51bba376129c24d8e7aa37739d42508e808d3715542ab869a8e53168439451b98e1a1b0a8dbc5e106ea032c13551b58dfa0e128d9c5230e0a11dc29c51b1873210ac2ba83b0a35f020440651ad8ae61a942ea51ab8aee16dc040914104a246a687f875aa34f04a414d87770e8146961d1852d079d468e04382508eef20dc3bb51a195b6172c586519f81b2040a8cec24104723dba8cdc57b0aee41f28ccd19920ce15e486051998ae615d48344495823e125216ec37305b91cae01a83b100e21cac3d4516986de45a28cbc03507614656048840aa32705fc0bd840aa32311dc23589c0a31f21243b7518d83c607d4081518b8a4614e40cf91898fe21d2e41f874aa2cf19748b351878d161a242b340c789d62b62061c0c30022031a118c21304614616048840c8e53084c3945183a302419c8bb9054a3034604210841f1dbd460684d84391da145fe7278e71083e39828bec57f0b6145ee0ea80f2a2f31a3428886c29317262c1408a7aa2ef109c20f8ec488bf14b4071845ea2eb024420751739c9e39c421c8dcea2e345c483384371dbd45c621a843b1d8945be76d90b90872418a8b6c523040a45a429c916b8f421fde3fc87f6a2d308141c4516786e608742f0826d03ae0b7a8b2c049021e00aa8b1c68702ee0c6a8b0c3790d2e07362f586f28397072c0ee81cca28b15248a285d4a2bf12a4084812aa2bb0834081515b8eba1cae41c872aa2b301240dd813aa2af039c14651558d1e1bca8a9c1c10189454638586bca29f44c43af514d8d4610ec2ea480d805e10cc07580a88e3b1eac301871d101a17428a5c7150f4d45262e891478a92451640588370ff9450e35184a70c89450601c8218a27f16d42e8513d808603f4060513b8b6e174289cc0bd034a06c40fc5137864a07e289ac3b10baa44ce3d5913190522032897c5ff051944b635286448ed344b43b4471f8e3e208c32247bb8f7644b641b87a6a2570664055512982b6053c0fc51278af200fc25483b4a24b158c2a7912388860ef2890c62d0d320aca88fc4a1021604aa88ec57b04311d4e0ff81db0a6e1d4c42487eea23704ac3a1c76110261d0a88cc679222f1e04424882aa22b1a3426e5111811e02f22ebc3a52221174e2cb82e700ce08ca29fc5d70a7e174a889c5b508461752888c5c701361032887c08f04de097a087c111021e07e222fc5fb08bd1b1e29685fb08c51b1636286d70d8d443630d829aa2170524184816ea21314b422f47b98fda1ee2883c26f051943de87b8768a20b1b5430688472207212440a5101906e1eea3d9c3a107791c5638a87b2a1e70e8487950ff906e1da2404c5b704a11f5e38f87d68e331c64404477d8e3e1df23dac7190f6943f61fa87230ed943ee2ea90f98f7643de41b880aa1eb1be430650f38b060ef23e1c11302751c8e39187c2a1e31dec3b5c8290ed543be08a813aa1db1fd439ec81b0e7943ae0a6814b005543a60a381450055439e346817f09b91ca603582328e4f14ac1fc845e870f0dbc1c346558bc211c438285250196080c29c87ef0fea1ca439387e50e7a206426480f3084e182a327c6550a9e193a872c4351cd9438e0ef81e7039143860bd817f081d437e0f081e90391437625184972029436e23f891aa1b3018c03381f8a1a7012c86950d7809204ea86ac033007a00e46e150d3887e0ef2868c2050709) (ReplayFast.packedGroup 6 0xeca971c06f07c94b860bc817b00554b7e31191e6a5bb07e4175827ea5b71cf439847c98fce1f2296cc17d23b14b5e2c186508cab05dc3438654a5ab1b6437086c2a5a702ac2ea92d18e722042967c3e9259b17a422b52cb8d260cdc964c6290de54b1e2f4826aa3af082c8eb52c58f421fdc29d52c38e461d5294dc34525350c761a1831ca5831ba413f52bf8a064af637d8538a5770e1c35692b990261e6a952c13325494a3e346817f251d49f6102927ca56f1d943d852b5a1da14ea959c1ef02dd4ac634383e90991197e34c84e08bcf19840a184b8863b1a040b983710a061bec0ff85230fde1fc43c6874b10260c7418d81a103461ab4355916f010216dc30d81090146174440590ff0eee1d64128829b0cbe179c40052af82920bd293dc5df24f54ab602480bea5570e1c94180f2a553062426f52a782ee1322952c12d00554a8e2cb92a180be08c28bdd17b03454a7e2f88614a53b165c118529b8dfa0e1a94cc17f09bd4a5e0e2929583d2040a949c67f09914a461228e70a51f0fe426f528d8aee4974945d14f0ba94a261fc845e8d9b0fe4307c1890d32137a304c60f0d9a1822943c707070d4a1603e8102a5071cfc3d052818e120e1a93fd189034549f6384838722d614e293dc0cd08ad49e639e80f4a4ef2064306527581220312939c1a3231214e2938c7a3103d49be0ba867f24db11fc263526b8a7249a63fb881ca4cf17a4136524b8b2e47ba919c67f098d48be40987f0a40746cc87680f4a3e702e40e251df87621ebc3aa51db889e11241fc8518a39f20043f751cd8e421d528e4c5ef08c146d62bc9250a34717bc30a5197819a03d28c5c6fb0a0649828bbc11f0c5e0aca8b8c00f003604ea8b7c6ab0ae61ab28b6c21723e544e602491388ea7148c3a95135873244d232ac4e70ca9459e32d9232a2bf0dec8ef514d83fe462a395c3990e55450e03e915ca23b0c048b3510f8426492a87ec525240514de3808536a1a315cc8a1484f8ae64532426c36f22d9212e8b8916e909314949174847884e473a41fc4392399073634581cc907b021c87e43bd874a0ef241cc37523b520de1b791b490630e648e448298732465a411c5bd2345206e01e911c8ff310648bb47ed807e457a3f5c215221d0e261b7838884d70dd413545398a4614e21e4c39b07910b7e1b982de84db0dd413643f5873a0fd2134c37504d11e961b790d0870b0dbc1c2438386de0e0a1c0c36f07010ec61cc83b0875f0e641d743b587320ed21e3c39b078d131629284c48993149426444578a52115a261c52509851e8e3d287a28f1f1e943c747898f4a1e223bac7a50ee91d9e3d2876683b71fe40ed474f8ff21d3a3e6c7f90f991e5e3fc87ea8e7f1fe439f400d8f2e00323b2c7970ec91ce63cb87388e5f1e5c397477f8f2e1dfa390c7ed0e411cde3f687368113206c0444819903620623e5c81b0f951dc640d87708fb720c43ed47e190621f82409c83f10791f9e41f87e69003212440047e590921f923eec8490fb91f1e42487c68f1b21243c6478190921e02403c81310451e5640987948f7f20a43df479390521e4a39ac8290e691f3e41c87ce8f1720e43c54759906e1d62389c8370e251f4e41b87d28dab213c36a480590961b52401c84d0da9200642386d48a93200c2a447ff900215223fec7ff0a911d663fe85488eaf201c2a44755900a15220edc75903b51cc63ab81da8e4b1d540ed40898e620222006c72500191c86390800c8e371c6c00647178e2e0032389c713001949962b98218a4c701343d9431b86e20c6a18ec3710639131e29284c6896b149c25a44b78a4e12da25cc52709711166294845887e70e741f943f7873a0fda1f8c39d07e112261cf8488a4c3148c29b45338a4614ca29ac5230a69493e10a924ea4870814921522986f248a288ac52b2229478e1bb91e2a4bf1b8c8f851ef842647ba891c3a12245480610a9200a3cb0de48f251f5874e47d2881c30d220546ce10191b2a2d31c248b451cb8b7a472a8c9c3a5232546561d29194892b18bc24a5175874a45d2893c399224d49762bb9140a243085c890516386e2458a8c2c3a5230944960259124a1cf1444873427f86fa09fa231c52d08c5096e10a825a84bf085412f425d842a0972869c3a521a5136629584d888230e94208440b874a102a204c3a508111176296845c88b714b422d44618a5a1182179c37b05e50bde1bd82f685f30dec17c448d874e123219dc37906750cd61bc833486670de41994233842608ca117c213045d08d6109823484c3085413042ad842e0ab2158c2170561123e1d3848e845b084c11642f186f60bc217ac37b05e90ad610b82b4855f085c15742b3842e0aca131c21504c50f3e1d183ce881b0e94206440f874a103a249c3a709250e561bb83948e4f17bc39344e18a56138226ec52b09b9136e29584da89bf14ac26f50e1874a4382924c3a3249147b61d391eca3ab08548ea45d38426174a92dc04d21e5496601f83b2a4af042c90552558afe16c4326c5570c991f8e3fc87e28f0720c43c1525382fa070a928c643104b0ecc3d78824a47f04249054f99a47e3e62927c2710126097a926c7451049492e03192470461492603585a1079d491e06f80db00550ece1cc83b2a48b156400f8230a487148c3848536a32311c48c85241867e48f2248c3a70921)) (q (ReplayFast.packedGroup 6 0x249487d82d919c2337c01c8c8119f64dc421f8ce90066315c001841319da0fd422883d519c9337e67d841305b233840fa8cf319be320421f8ce9124a33be2bb8219229e444a492c1f519e602b465393630d46249266fd3710aee07d467980ad194e4d8c92e875f2262175442789258d52249250fc37d06ee0a2216cc1f519e64e4c66d41f583ea33842be804104321d8c3d782d90761249666f82c919fd0b660fa8ce119de33b40568ca7085a10546408ce9009206f493a41f599de33b40568ca70dde07d4931854d19f60b642198419190233a48c283d108c10b6667680ad194e33ec677854119ee180c9b8925b19fe0b6437786df0c2a498c2b489250ba2202c3ac858919ca091450f4cef99da104c6778ce1087a110c67d8ce9190215dc9b8803924ba020c974c75b0ec61d7c880873722620fd4054846f0ba133be2098cdb8afa010466bc2190ec61ebc1d84c4ba5d206822a0c58124c5078e2659174815b4e540568cff095233849bb8cf707be091462b40ada72a4e0c01e812326c607c40f180ad19e6129467083df18961d8c3a281250336337c162816e815b4e549c1803d015a4d8c625875b0ec61ddc3a2812519de336c16282bb19be335c19f8345053a150430b938b0c9533be2c18ce119f6312c3b187af007a46c46764cdb99b64e540919363272e338424f8cef0c462dd416586bb0c954e6604385bd07ed4e5e1ef824118ad4e569c1803d0e86312e01e8c4b04314e4e21a8cfaa7231aec1b3538f8b06448a9c3c343156102b605686ef0dbe4d9e1be837726cd4e163b088070c814da60f881e302dd02b60568c4b8aee33ea056c0ad007a4d8c1bb82190ec61d843ca8c4b19fe15fc9c3938526d24e2c1a58cdf271b0d7c504538b807a08643af91312716337c0cb819b190233cc8918cfb19c24dc42ea842b19d94e2e35d8cfb19e64dc428385d4a70b1d149c253878d3a4e1c9b4c0ad18964da467f53898c46192a9b4c57f0c96188c677849f26d14e1e1bb8ac485b3186c16c8cd6a70b33549c1c10b021233bc5ba8cd6989702b401e82190ec61d146258cd7021233549bbc4a926d30f746704cd5807a04a2625c0ad16ea471c6774b7586f20dec350c11f0c5e0ad234fc04b0f650b661bc837b0c2e186415a811f19dd02b66539363015a0b0c66d837b06ee2a841808ace815b02b466b936305820ae45ba42698bfe16c2056ccdf26c6312c1bc836d06f60df41bb8cfb0aee4da4640803924ba4ddc3ad875f21fe44c49b885d526de17448d6869f0d4233542ff8cff05220b1c0738cdb015a2dac58c82d904d14dc62db937119a94da69b48cdea70344c42e7537fa6da02a29bec003000a094c878829ca6f7132c28e40ad8aee49749b887630ebe1cdc8989377015a0d0c2ea5377887233842c0937684d3178413487750da94da61bc83771562469c9b4536b81fa0a228d3c37906fa4daa5e2c61b0212469c17f8129249a190a5baccdf19b633fc37386df06f60ddc67d86bf0d4a2dd41808bc4a6f318941574b31867e2cc29bbc4130872498c6705375a5a202aa9b9c08101554dc61bc837d0b6616d4131809b19d14dbe18991d38b6e474a9b6c7350ebd435e0de90d6943f0f5462b4a1d943e28741a08a26a6d7023c12d4a238332288a1e4c58900ae0f229b1c37b26c62a1a9b4c31319a94d9e30a828aa6cb188c8fa536386f60ddc54d830f0602336a9b0c05f04594d7e1b8868110014aae10092aaa6bb11fc1f484ed213d4b2631692c88d5b1a0435647418e8204a2966c0d125994d6e04a808b08914c7610180cd263a14ea9acc0b9041207229abc1890d321372917c6fb245d4d5606980d500554d4e0bd817900f201cc0155351a5060e2218dc1730d020c6a9a7c66505f14d3627383e908ca425a973c20308da4b9a9a5c66102860b7a9a4d0eb00560a8417a5165811e08548b251a1a3422c2293fd27f24c14d1e32e82dea68b4d0c58384eb14354d0e274850314254d0632d8674a67f05e40e150a59da6211c82c84392149046608e811903f14cf627f850109ce299299dc4ff0a0213e452e5339861a05ba99bc17d06a6070a99ad33513f211944ec533588e611a4608533386f205f40fc52f781c217bc97b533182fa0ce2997c17f07fe137a996cbfd08da278a982c46d175530662368c189883097c2f99304982b4cb462089fd08da3052996d32d08ee11bc608532d93f211ac4ec532b8bf6038c230531182864c4296cc35725b14a061029280a54f1a1c953528f8a1a4a3a994c17d23c94c9e3128650a2f707ec39f874f22f54c9605181fb08e64afc991d0ed01e54b6e96d80f2a643010c05e531f8b8a0982890c6e122420bd298ec45726371f2c3fa531985e2198c159531782260ab2917d261245e1aaa3c4c7890da94c561d383a509b54c4e0be81c6a623198416e530f87f21b5c36d930d89be07a4884530b809202f2984c175098d4c1e0f484de80eb072c86f81c900ea040a911c52d08c207e41e6922280eb011403a92e0a5970de496553058b8e4422981c2391f094c060e981a2a5ff1c24736824110994bf62a6855d0ca14aa612f825b0b8e4aa297dc207038d4be63f087f2a5ef0f3423052f58e161b0a979ce6f047637f2978c57f0ca14bbe8ea8444a5db1f9c3f844c388fe130a975c38703464ba63a787a0a5cf033407952e5a56e) (ReplayFast.packedGroup 6 0xa4a694c4e914a9348e34c81890671347e37e867f257531762da857518b9346e29184fb0c7614dc90e86749a330d548f24d138e164552688c11923c1343e0ee92949a1b165c6414d09810610949bb4d07810616d49744d038aba0982672c6e90c29337e8a38caa999b0e2c1b14cc388fa138c6614cc98d1a1362661c4d9097a10945ea4cb9832e446c10c4cb784be32ce2aa8230995f171c2074cab8866180c2e84ca384de08c264fc083084e02a264cc16b02b207e2647c51502fe147a646c5150a3e32260bf84e0990316d43018c8098f3020c2da8c788a3b1a740c6851c990b162402b83c699070b841194c7d8d1e1afa63cc42707e9319621c83b098a7192435f4c4d8132026c19c4b6d810616d421390fb07e91e4e10c83490f261d7a58ec0390066372a1b6c10d053a0db410c4b1b85824c9a54fc0210189287e38485388e871c0c1c28b290ce9022604481e286db1ddc3ad41e3815a08dc11c8d3f02da3192044c089143e0db40f18c7c85330b1432741e3943e32143a18a9f03c63224162829919452a7e056837b06fa2cac10e8b168e8712942548c99194636a46448731858a470a1b6c37906ee0db43a18caf094a12a469887311a751d0e1b680ad16361d0c25284a3092e33246688cc30afe188c32882c5046e32ca3a1c36d0e862c6c19e80ad06f20dec1bb8b1d093e12a45b68db71b62368c2bf86230ca2192c162835f1a960b5c54f8aa1140a2ab418b81fd0e064baa5b6c4a9038202b41bc837704724e449b58c78963b02b411c936b18a52c6e11d80ac962b07f49754743a34e0de41bb8cab094a12a46898d1b0e6307049c841e3815a0dec0f1429980820a6440d436d86da02b41be83eb843a29e21b6c37b15490a660848742819f043406742978afa010410c424d876a08863d887650431078e16b8aa4819f187424440898112355c64680410afa08643b187af1ac6078c067883083c7078c8d38d0683c732dc2548d65093e35743118d63008215f410c875f226202b42db81e30d3a192c2bf821f8476357a0f1c5d5019f10ac6ad4089943e02246478c8518fa01042be82190eb61d8c3d78c9f0eee43fc0f180cf1905064608481248113287c0448cb9007a348c6ba857704321d6c87f87770322078e08480ad062616dc14c821d049d06468d38d08811301042be8b1505a208643b1875f0f5e44c40448caf0322087c24f84a51a5e34c431181e31b26192a0f1c54d03c634dc0678d28843f0ed46958d36832301042be82190ec61ebc681819119be0ed4694841f1a6d0226020857d04321d6c3bb90ff011208849cb8313043e093c126854700160a7210fc313199a16dc10f825300160a62110c0410afa08643ad877721fe04240c8831305320a742a3824f043f08740564191808215f410c875f22621d8c3d791a7094a127c2be8d111a26188c0c8864b0d3a346410f85d50856343a10fc5b30b6a078c68641918afa01042a681e31a323434067c41f076102262be80411a3e2db410c8109073202b41b6837b06fa0ddc3ad87630e8a1ebc09583b5032a064458d833f16e22c7416d82970442087c3ac87130b660fac0678ce5011231343984b1b815a0de41bd837d16352db6056837906f60df45b64d1f815a0de41bd837d234e32ac5b6c31316372db410e8b1a962b2a441bd8377162a36a41878d1e9b5308dc0564d938d3a34dc2db85d51a5710ac6954b15962a4e5c24f84a9094a15f4020837906ee364c6d485b5083e08643af91310baa2a246dfc341151536a66df8da91a32188c9cd8ce49b274e7466f8ce525fa364a9cecd1b1a22344c686862303c64e6e2a68650a72f469c6554b15815a0de41bd837d16292ca63d18834962b0c4c58a821d1651078e22081e28eff0a743bf8756a72b1c0c33a88350f460e229c9c70307112afe1a28abe824f1ec43a38126a7171874086880b0eee0a6a9c1c54d0aba192a5bac7b10e8e04a250fca1f0afa15dc6ba4a1f96ea287a64ac01300420302637c019018131761da91330ba12dd6056823727164e0c056823916ea31f407e8c5296eb01045ba8c5d192a32246378ca32726206a637c37906f64e5262ec0ad047231bc07e8c5ca72b189415d82ae98bb0dec1bb8c5d18f20aec1874c6f815a08e40208b75043203f49c98c6ea71702b46478a1f04724e2a9c9c4a102161d0a9c5c0fd18c944b6250861922594e0e0b1938299cb0de41be8ce4a7070dec1bc931705724df6056823704723172321c6710c854dae1be837726d5213e2db884ea6ef12f41fb5367a29e1742056c6ef0dbe02b49b35113815613dc8895371810e16f422883f48edf02043ad87630ebe43fc39b913104a202a440685d10baa178437c876f1071324e189937c9907320c66f8c92a6c74dbc3b6873726e533fe351913499f71aa467747b98f721d5267bc10d0e252e0617e8b8099e7132c2464ced895248fa674c37906f60df4116801b056a155c11742ad855e0ab42ab801b04693396047826299c302040544cdf86f20df4653c5c70136098a640c4190ba1315e2db8758815b07d405649258b7a0fd216cc7b3001e08b20fac37b06fa4772056c1f519e633b4056842f19f502b60568ca705b2338462b804d0f6602b465382d919c2315c92d8ced03ea1b9c37786df0b0233dc30a8cfb0d7a180c4928bf298af104c67d857726e2))) (q (q (ReplayFast.packedGroup 6 0x2dd4418406189c636ec0428d730aea1bb436e852b1b3a185407483c501da01846d38d57091e332c082920a80c336ec0428d730aea049c6c7841f102a121c24283ef18ea0184259c7a7075d01866dd80851ae615d40938d8f083e16d41ce910107ea11446c18061234a161c3ac43ef9b7602146b98575024e363c20f85b5073a14b401a88290f4e44041fa84511b06492467c80550e2503b60748dbb010a35cc2ba81271b1e107c296800707de2fe45fd8601103a273c395807d18e903a60428d731b462c046a88ccb02c6090463a4085810a03b407484b18dca1b7429584430a2a145c0e086be81d31bb436e86151b3a03a46d38815096211fc0938d8f03ee079429684b317f230a4228846f1b061f044ef44b38dda1b7430a8d9d01d2369c40a84b108fe049c6c781f703ca12cc228846b08da360c4f087c187aa040a259c1f703ca14b45fd8477250a273a258c0ed01d2369c0428dbd1b76049c6c786ed03ee1b740f2852b0a5a0f142508ccb02c60f446c18d9d0c2a10642288bcb1812302c22184770206274a1e2c52d0a562fdc61086ed0dba367430a8c2281db03a46d380851b7a36ec0938d8f0dca1b742958db30d7a126425e86a3184d03a66ab8ccb024e363c295848f23da006c2ab854f234a360c0748c01010a36f46dd81271b1e1b9436e852d18f232748918db30d7a129c3518bfe81d314ac247801b23da155c8d28d830a9e004c3d980851b7a355c66583a1092a34d4084861b1b7615cc0938d8f0b6a0e7440a87c10e461efc403875521a20f146d98443193a020c01b871a810b2bec31981271b1e0e7440a8c4f0dda1b74290852d07be31d487d8ccb23f6042c01882fb07a2367430a8d83096612c402b911b0f8a1cbc03880e701da03a460a800d0cee02144178724a23736740938d8f07a2360c2288dbb083216d41f88c79097a32749c78db2a1f70f7c63a81650482354238fc71f0f59308e2358c229b6f03ac22889d29b6314ac296840b081200846aec55d0925049e29581271b4e14b46ae84110042123a6aec1271b4e15748f641278a5614b40938c9d232a36ec2098441087e36cc6b98575092e3574665810b007e2dd41da4d5d8a5a14ac0938c9d232a10fc0488411088236cc6b984971b7615d42ae854d1aea345c2db8d9d0826058c63a803523621eac8988d5d0d3a17526aecdbb1aba297435486a31ac236f4164865294bb14ac52e8c2709d630b26aec1350376194c6d84bdf8a561462093cd751a2e02040938ccb1b7616dc37281ed0a5615dc01c8d5d067236dc87d869d17be145c209843d226a35ca5efc69d1b7606342898bdf25a543ee6dd8db71ac200e429585150a32104c0c68135025a4d8c6d88b5f1a6936de6b08dbb013e1b9436e81e503da36cc36181c90d52067450d4db19ac236ec37286dd1b7a1afc3528a9c9abb049c6658dbb0a563574209843b1b6606fc28b4d5d9b7635d468b8d5d1b271cdc3b1925c9aeb14ac2968d658136171c2084d5d8072049c6658ce102c631d40758d9c96bf189415941279b762d7c0938d5d1ae5358e21e8bf49abb048c04f81f703ca07b41ef8bf518ea10f46d981c51b3a040c24d80eb12e1049e01b810b073e127c093883e96bf14ac0c68199032e36cc6b08b5f1b7a356e35d851896bf06646d9818d0942356c0cc8db3031a14ac28b81991b66104c21e8b5f1ae5356e2958c358d3a1462619c019017930062288d9c97bf14ac28a85171b761b9436e8bdf1ae62fd46c78427193a07049c786be97eb14ac296840b081200442a687b297bf356c20f8d8e96bf14ac01f8579224e1ec43d68747100e04a432281050216185c2498da6968714ac6974ae5863e0d8252fc437076927ae926864493cf1b0c16286bc938b034496348158dda1b742958bf5102a36cc4f38c3309da27145f049e79b6614ac29684f909ca13f45ef8c0114be27ac05c89e708da36724f5cdb309ca14ac27e8a5f03ca07b40e2813516bd205640a86ed0dba271630a8d9d138a30d457e49c58a5a358c6b28c0515ca11b44f5481597ea20540f9852b0a2a145c5a18d731b3a271491686e50dba06fc92d86be9687364c2958517037a04d464e8dbb08722d0a5facc1b0a5a2fd46ba8d5d183936a60ff88170a71368e0b28d939602332a40ac8151aeb1bb436e86149ab714ac2969195193a10e46dd49c58a5a356c4f489c508ca27426adc52d1ab611b42398bc89ab714b4601846917c12c06254849f1b7a2bee69f8da68e5b01c405387350e592b960fb81e52509262e6ad8388903f1974910481d8e0a11dc8d98817a4d2183240ac2fb189e1484295852d15fe2bf457d8ae50e0a177c235860d102e207440a881f0f061fdc3e6918f0f4645a4563830b154e2c0432e911d1002262c06691b3097e115a6b2c1f703ca14b42358477250a27426b1c1f703ca14b46018c3708de4a144f44c359b3a104c2968c351b66110c2208dbb1ae6363c2ba8d6508d611dc4e8807d1ac60f926b2c52d180a11b422889eb1b0601f46b1d24918ea33e402a872a986b30d42728c1d0a5a11ac5fa4c358a5614b46198c3508d630026afc707070535762358d9c9ab749dc3cf4c87a5721aaa317c52b020a042c0848c97190e18bc2494d578a5634c26a5c4a9093e329464b8d3f8c4647b269bc1c30a2d34c608a848e9a5f0e9c24a4d2b80fa) (ReplayFast.packedGroup 6 0x16dc2b88669195617545248d9894bf44cc1d84a498a5613dc9a18b0293e71d9492e463f80b235d431f8cac8cd3453c92e463f80c235d431f82431a0918fe6ba824502c2316a290cc6702c23502212c52b161213ac58240a788a21f0202cc42500b2029c2908669084e16d4041803900c215ac31f823b24ca20562b58da117961c5e640866d88a2202c8808c78884b016421280a68c7f14ac3b1875f0e6e18fa212c52100c200e412284250cd2109c6ab86ed0dba18542dc86dd03ca05841ca8d2a8cd300e4290925d00c21d8c3d7824518d619a41ef8d688cd315ac632463fa26202ac2ea818d186916e62b58c6b18e231b404185b50c063204405880f22021cdc63c83f7193e11b4614847f186d14860b18c770a37091403044bf8ade0ec2243c52d00ae01546c2924919f910960df852b1ab50fce1c582c306d503b61028709071245ac92140a780c232fc05380ed197615bc01d842107621e9c8808cc108a231e466743d587160a4a1dac52b102a1aec28a40ed873a01845e986ed0dba14ac2968cc1083611440768ccf0c2a15ac2da860318f2302c60287bd22021c8c1db871910161d545fd85ab0b9a185c24286370d3a47b43258f5681db330407683df18a903b604f81f703ca14b403780eb02062702053c061197a029c65d852d249232a41ea83f2814f32fc076839d00c22f4c2b7803b08420ec43d78ccf0b6a0ed43aa869d0c2e47b46628483014d0ed63d59131084215bc2da85cd0c063302053c059197e0184210803b0ade0ed43d3910101060fd43d887390752027c37686dd0a56185466084490c06146c0538bea81db32f40768cbb07aa315404f80610dda07dc36e81e50a5633040818ccf0c2a03ac30189f281db0184041856f007610841d887a722022bec1fb405980c214b424380ed198e32fc38b8059197a49241ec8ca907e708fc62a405999a6331c65d84a30ada00ec52f87a722021094041809f03ca07b40e2805907e61144660405997a6128c2b6803b14be1eb440387a70e2a0e7462485210a5612f425f8cc5074e1254658861b0c7e19a433687590b720fb440187e3149212d425b8059078d29262968c0309d629225e9c52d0b1616246549249197918fe30d863f0d46333a4e9c9d318491c5e38b806093a730ac2758a5a8e2f1c5c66284bd13a52bee2da8cce93a7330404f81f703ca14ac29683d107be32f462a81031b6d1c5e041839d0a5647b42478557020a006c1ef91a518aa32f4660802f08a2015c38b87b5190903b6243809f03ee0794295852d15f62f8c6ab8c0107a20f7c08180ed1b2e35fc638845101d6273c4ea84e513a503b62438afb17c630045e984991b42027c0fb81e507a20f7c6c3810318f6114407580ec97a7121c57d8c01097a2f4c57d848717c630046ab809f00c207dc0f2852b0a5a05940b183d10206308c6d78c7b1b42361c25e8db6984714ac29686711a92351c6a18499097a11445fb4c0180c23654600867102ca3512600cd951aae362c24c809f03ee07942968c2b1b12058c081932c97c72bec24380611aae2f8c1cc856f007610dc6008c231b16365424b8619076a1e9c3ac852d0b16162467592491af5308e21b803b00c215bc0418c4f048a308a627c4370076125c68487bb0769308e030856f1aae36bc63884a307b20ed46bf87a722020fd42288d969803355c6008d8b0b6a36aa600c0610a5a30040b18c6b047e33ac60ad24907c9029e0c6846d014d300624385b518023702604c46d019a080c95a80f49803121c57d8be3092e12f42958c250b6a018433881651aa52f8e0308d691af22f8c33881651a812f9e296858b0b12338c9248d6697c735e46ab8d6f093212f45e9c52b18492f2e2968d012492361a580c11305652bee6c68bcb1aae369403086ed0dba14ac6da84271b3218543018be717c611fc5ec49d199ea49246c04487813e01845808c01181227446b88447084200ec030856f1a7e3694041839d0a5614b460a8bd317aa2f1c1da8485090e0fb43d387130eb201441e18afa982b108469f8da50a562b6423f8ad693a3302469f86e5084a3054611856f0076313c1d887ab13a236aa627c4971985308e2128d3f0a5635bc25e8ad8982b027c2234c099a7e362c6c68d69092e10dc04f844d15a927463df873513a1300692d8bcb813e112a580cd3f013e07940f68cc7197e071466284bd0a562bc450984fd1605274689889d095f7161c8d28d809497189408982c10565274604185b507ee020c8894815a71e07940f6852b24b634da3eac44123291f0602d858f078d1c9630c89eb223d0f16295852d08a212f452541278f7e31e2076c52b0a5a274423f89d281d3487433c40858fc21c92030c1271b1e36ec2da80851ae6107c0308db301da369c25e849707de03a46de86190912002c00283f70f7620c2074c0ed1b4e01846d981271b1e12f40428d73092e36ec1f780cf1a6a03a466582c107890fbe20f85b50faa1f5c3df87ad07ee000c41843c581d2332c0428d7300c236cc0768da7092e049c6c784bd1b7615d420f85b5008220c43d387ab22021f4c89883f7019e021c69a8d170c4a044c159831f1ac21aa42ea40e9810a35cc0308db301da369c24b81271b1e36ec20f803f021603a2076c0611b6636ec0938d8f010a35cc20f852b074e125469a8d57199600fc252810901d3)) (q (ReplayFast.packedGroup 6 0xdac0be833a9a6f012c21f92749a6b15f4252824c901302044044d278af20eca68ec4cb081d345e087813a80eb082403a4d0987fa037422e4d058b22164c3794d018c4a0aec3284ca38b2e328a67fc17f09b933f60f381df038933e62df841099e301940fc4ceb841203540fc4ce7894612a47ac476f8b6e1dba66fce0d1b9e46ac7384cd9815a08ec11b8d4e99ab07b40f58cd3a5920aca667c52d01b207e2665c4eb24c133166628435083e40c2662d0290846408a5ddcbbb09d6330e51d846b14652eee5d3846b177532e62f985669963032c23b932323652136384884c994b18943254c9f8132133c207424d8082093264ec08f04c1325e36d86e30d7931d6347829f06aa0cdc0f382f098cb082405c919e98c7082c1ca4c4f8bbe207261bd0e902dd30960ba8bca98032124976853497f707fc0d04bcb83fe068a511c701268127863fd87a322d120566ca8d751a3912566da84331b31109627589dc878b109412189e1076a0f1440a849507be048c0f281ed048a314462f82c5238607145118c72892b090c24a4815884a090c40a8495848a12546334815848627841e28d3f18024e3c1ef8815058a1514295852d048a2f2c6398c6b18da12f42288b4e93c3168c02c852102ca322c40ac8151aa50f162128243076a278409184251a7e15140f281ed048a2f2c24a8c6718c630049c78c6b18da31cc0e3819b078927862b88245007a34fc4f083df1ade3564648810b19712786638810b1849109612189e10ade168c212816517f61482612cc6319723142212c5a3084a322c02c80370ade0ed41d987b10eca49746a949e19a7e090c4f08d488fbb1f7441549e19a7e09144f044258486109469f8245179735244f0c16d18e110962d189e1179610942904bcb93c215bc2d183b5007e0ecc3d8874704862f2c6a94bfb876a495a4f0c5a313c20594290803f0ade0ed41d987b10e8e2f2e0b28521021633524f0c243102b1bb436e852d0b46091462f80fd02c618546a385210c060ed438bcbfb185211b44f044b1a71e12c22dcc81b2352208a24ac3df02da35021dac495076a16e438b877d848a319a38bcd3f093e313a2dcc4951a7e16e424f816d048635222dcc3b502da090c6a044958ae20ed42a2839b0a7a14ac29685b919c635e42508d6f074e125424791ed1a4a0414010801b0aae185c2ae84111ad2091463391ef05aa08c414d877d0a9209bc2de8d0a8b7315c41da81230a8a0e6c29e852b0a5a12a49048d01074e125424791ed1a7a0414010801b0aae185c2ae84111b2a16e414d82d5046516e63be85490b6a37021dac545076a153c8f68583186e12c46b185b909421c5a1dac3df07691c5e6ca8ca5102a37022dcc571192e362c6cb87171b550ed62958bcb2246358c1da8d3f091e004c3d98413048a048c86a8c5118d631ec63b8c6d0ae2341c40d43b5824643546b186ed0dba168c1228c7118a2128463d83b5082618542dc8c76979730945e5849b189f09146384c37986e36e42508da4986f129c24d8dae984b34fc5e584a7048a31ea5e5c24518e515165e5854497cf0b841874bcb87b235f45e586ed0dba168c30a852d16122bac236807d131d2f2e1ec86031b09169610c87630e8a04922c5c1bb261514f629e8be70b12162c1ef8545848a308a29ec5890b16319429e84a9093e313c5e5453d98ca16242c5853d0a5a1514924923f19b22d0c92b8c368a8b319401f853d184a16242c585a517960ecc3d387770a8a161c6738c75247e349c31282bb0562006c1194c7585aa0b84693810905351696632803f0a7a15142d24c65984a168c62bc1650a4116962d29250989f34fc61b4c498f5644c42e64c378a5a33c49248d7e984b162c2c482431815308e2968c6924923162606c38b061d302e2968d43249233725fbc23b048a31625f1c08f04bd2f7e5fb84fb18192f4e0b183e48a4314846674afb85c20aba290c0610ae2016463f852b0a5a2f8c2908cd315f632fc8ca8c010826110465d8cc7008233fa57dc52100c215c402c8c7f19822f8c5e98cd315f60e743ff91310ffa1c6420c86030b5617345ef86a3197612c4663452197c61482602c52b0a5a02442084be38b6a16dc65f8d7519591486290805918fe018437686dd0a5614b45f18cbb271e331c6008cbf097a18546608603181611441e88cbc980314ac296843f23292f8e2b8852b0a5a01045f18cbf232a104c660871d8e3a0ec25f1c5710082107c1d887ab226232046604bdf8ffe1d5489887af0b9a18ec1d74afb8a56186430d8cc51a5e32c2524c56b18ad18fe2368aee8a4334fc662448589ee140c610405980c201646678425848a090c63b81611aa5016631f80610ae216dc2908bd300b2331466080610dda1b7430a848480b3148402c8061013e1bb436e81e503da36c42098a49197610f46608cc7038a180c30a8425142d292601c857113e70ec4334c9f30f6112161cf852b0c06337c57f84851609148631f80590a4214ac29684090aaa102c00c80610b6e15c412282430476292465586689493020440590ff04a209941188c5902c23372290c63f0b6e00e40308571082614840c693730e7220446558245048619a663681611a8d1486209863f007214846c993728a43016431f84130b6e00e403085710cd210f45ef869d0baa203c12287af04860ec429046698826) (q (ReplayFast.packedGroup 6 0x5136181941aa897512c6fec2411bf9512e7b882391c5951262f9917527fd4bcea2192f29bfb08dc6fe5447920a0a2aa22c277051608bc1ad830723c540c60b28153026a40c27b4c24504723da2a21c24504723e4a8dac03f095246d2a20c6190c8150fe01e8de0a87b0b2c35d82cea87715d48cd5439867e24025cdc6e30db61afc6298b9aa86f19242c25435a5d60b3a4f3c6e30db6279a29ac1ff0a6950c637181031a1e034c9f49430a86705cc58a543186aa0ce2559c33f1565506e381941b071150be08c848ea85b196c932541fa83e285aa15c01500460312a14c6ef0dda439a797cf51093a3cbaa13c70707114fde32d93f6a84b1c1c305516b840a1c2429d916b2501508ea0e8a148c0f1c1c303542187f21172a0fc33f1575507619f8ab8a78302c405b90eaa3cb48a49e091e4a7e3077c0f78102a06305bc9f881370189408e32d84b4972f2e5c214841720452e5e8188415205128b65cb8341068a28b25cbcb97067e29aa975d2eb05692e6e32385f894632e6c1a0834514612e6e537833f17353d66319922094471c047ac8a22a4e7504c4df409d83ce07bc04e90e8a14b080c9394ed38c7613ec91748479da64294423843b086e4172939c0a30a0249caa0dcb290ced504ea09896d068626aaa0cc5cb0d59505e32382d0a80f1c0ca0354158ee21e129dbc4ed276d504e1a0834512d5303e2348c0ea8232ca49a0540f840a14ea077c0ef0a7103a6380865b01d1503609a91e8a81704d416953dd853e4f7419b54098cb6269229ac1730a69501e37b8bc0a5d71bbc376811725d50e163818384971b28e45c68343178150161b890fca80716641e74f3388423cca3c4c5270f11500631282b0a7ff036422e4bbd8e021c0c5de52658e0649929fec0d500d92f0e2788bb8971f2f0c51d8343171d4fee79e8f4d083e3caa9fcc65b276d4fde32e8b84a7eb142c27b8be4a7e716fc20653f18dde1bb49f7c08d011607e29f6c04b017944de37786ed27a635f489b53eb801e004407253e98b82097a9f3c3cf07c94f9604b81f8a7c713f43d253cba1d24f2c01553d782864f5a9f0c1a501894f7e0ff924c9a330a7c68c93dd83ce0bd29edc00f0032031287ec52321fa332a9ecc4ff09d22d129ebc4eb02ea1d4a9eac3a726ae256a9e9c5c104b94f461ef8444a79f1b8c36d86bea79b085c17c53cb825e05ba33dc3090cf54f260fe8345106e2ca49d94a77819629da2fec5570aba17f29dbc5291af61a1c9db53c7951e0fa454a53c594060cfc54453c385ea0bcc0a68230a783061412f53bf8426085c17953bda43a19da9ddc6e30db60d7c35f53b9a6be1a041a1883b0d554ede3f388048b2316442d84cb98bee32e29daca17068a2c429d9c6f70c7619d29d8c017004a03129d7c18906cd1e063c0882aa75b230c4628566917722e445d8566a75706b406246cb85fe435233dc2a3255d19de33d86cb0ced4ea61a08681274f18ec35553a581ca07e29d1c1ff12d92f2e27c84fb15c114d65e585349afb024c12f47c99af61f246be4b27868a28523c4c6810f112c9623f90b49333144494c4997932e11944cc4b2396462c942348b26964711b42398b22a7431c0429d539f8042006c072539d86b6314a9cdc143096d4e5e23b846b130d2f2e8c48bcaa7230d349c6c2b5059d4e061a8835b05651e261b986610f124d2a9bbc6fb09f649829b5c503068a1e929b1c29f1a314ce60f382f8a65f137c26c818323c14c9e382853a954f1974553531d95f213fc56a52eb823607e2974c6a90d4a406a969c57f0b02396261bc5530aa230da967c3570d854b1e9c0875e81df43b40775119a2324d2a962c1352615482608d9208a57f07f41a28836a5770c7c1674c538dc61b6c62952b98952093295ac31f06cd4ac60e0836a8f031e049a5529b80ce08ca94ac443018947be04691eea50b07042225277888a0302937c50d0d7949a60c4833aa34b01ac11849f780ce46924ebc9d713ee11944e45265870a495e5948678a4a32ecc8898c28a49b197468d523f831205fc1b4520986420aca673cf3119ce3d7a619c00f186547be0d580bca3db107c41451a585ce08ca889c2052225455604681ab0189451e3ce878326950b7e41588350f021e8c16f81cf070944d61928260a23b2a742e58a8ca237070406147a5a48645ac3d251138e124b143d2510382e61d4a87ec687239d43ee01080bca1cf046424940e981d214ea86ac65d0cf142b62368aea9eb3487429d4dbd888246126ddc08f018136de83e90ad08423bca6d9c043018136c610481c29b4f186c084829c9b4704248864d9d8032097a6c9c54f0a960b84641801b05691c96250872486db18741b64d119a7e3442683c4191a0d190e2ba91348adb15b43214c0189ca300268dc6f71a3532ae2b58caa98bb107c62e4d8f88da4c7266ac11b19a9332e0ff8cca9963080c658424d8afa0932612c4eb1849362e07e93209a270de46894c818ad632026c2c35b2719360e10793389afb03449674d7b82ee4ac26b9c4f124dd358627890fc8a6f148c29b488d8afa223258ec04116390c6e1a1831a9ab7143c9974d5983fa4a6a6a8c1ff257d20fe1cc883e8f4b1c243d2491581b24722482c70d220523d629590e6911b01041d8487391ea21cc482833f111921ce1a0834510e523d647a8915068621da6a7c3631a7b) (ReplayFast.packedGroup 6 0x51ee870917503f223d431394798292199aa3bc70b039a1bcc3469174a8eb027c3738089037a06ec361547386a64cc22cec59d0de551c6099812d06fa491c0fc817b2549339e83d923519cd51be109827ea59b475413f52c1a5820be2865c201070d431685590cb097a43123b9c5e9259a1dcc1365351a6a203caa36c14902dd51ae3d7888ca8d30804a0d4b2996524d02a33c3a507421112594cb29070541ee7cd907aa8cb189415a4dbf951236fc54e545586065152a31d257071151862e18408a80f3274a038260a8bf0d641868c62a8b71b8c36b8614a8a716b42d791868f9b0dfc14847738f9a1dca1e2c3c500c1501e04b81c89b531c146d44b8d94662e2c1a18bac94db0d045364a2d945a2e3251bc4fd09ca28da994c20d026a4d4c0e1512d8ae644b28b3c4e522cd46963809406977b1bfc5de467b8cc619ea4ccc68d133116862d091a49ab71a546ad52dd86ae4ca28c1c37d25b93b0e2fd85ef0515106e8c18ec308353dc6805823b1ee13ae675c944fa89e10ac2198eb0a89f3acc21c8ff69d7340347ff842d1d7117362e69447a2660eba7fac4191fe950c60bf9358a84b08dc7c9541d84763dda552c43708523aca1f5c3eb154949d62209274a0bb11c423389349daf2b4c56d846b15b92ebe4a8895908fe2522559cac11566282a20dcbaf083610b482e4baf9d9a105476b40cf80fa033a51acbb1146a13ac5d753f980be4052818c4f50a023082763c4a11d8d3e6e862849f1ebd279e7c4823b20c9033e81885f1019e1bbc37186ed0dd24714106810301aa40546299031019e17bc10681030be20324a1882871a1e176417d89e7061205942718f9b27f20d7c6d84f9b89c63e6c076941d28493e6e5678acb15622a8456383730e023e6aa12c4e303fa5092a22c46525e5509690283810f32463c5748a7f1552034410e826ca7f328540768a08a207370c1229102a42f0dc49fc51039f06485c750819704723c025b9cb7305fa0c0c5c34f9b8286440a6ffcdff048a08e47cd459b8b3608ba935c70524d6182a7bac29f2451380e7ba8241046e380a7bace3504723dd28e8cf95047239c2761c7f9086610ac76151afa35e47444044f9fa84a3e7c11c8e82a84b091411d8e02a847508c5655287a84a4a1a5b9cbbf06022dcaa1bcac501da2bcaa12d271284924960438924a86b507c5664ab7958a283c19f8ab6a7770c4c1b6538d8946125c73d4dff9bfe08ec73e5031920a40c2750c2391d4140c60679030a5cb090411c8f76a06340c41454dc59b8a08ec6e9529595ea2bcc2358ae297b32f645eb846b178d40c606b915c9dff43a49154e1d852e15f402092e4819f033c37786e30dda1ba407c80ff238a387477f9031271e279c629503180961bbc37186ed0db64eec35f86bd06aa110c8aa8a9f03f205640a49031224a4e3277fc04b074217c437186db04264054a28944f00320d7c94a86bc9c3b1b8c37486ef0dda47142f785ed07ca0e8c70e8eff289d387637186e90dde1bb48e283e50bda17bc36d93bb0d7e1af41aa8e1c9e233c3478c849d1e2150a618191cd86022a828adc10b093e482a7c5c03300e2456c10c4f038d7e4e3c3614e019dea2e6e11c8f98819f033c37186db1e062e6c1d083dd08861b0c35e89e7057e191c8e68c539f16314c12182371c01314e6298e329f1709047c551cd8dd2084c2cd85f9278608ba5cdc0cf239a50a435d8591288e0f942cc83a30bf63bfc5cd5429819e164478180b9239a4f3c1ad828b07ca16641aa85fb01ae03fc70e51cd819e1b8c36d86c30d7a0d6c323859107ca50d41454f8b848a08e47b94f03819e1a7c7c591cd285206b405780b5019e164432386ef0dda0f941d19437003a241478154379972500c8748ceaa86b0e8c2fd85f9003a500aa14c0cf1f1650ac9d8864719724f6c2c883e50b324f9a9ced17f082a10ac73352eb8ae215dc2be9078a39b033c7c586470dc61b6c361835f06b64ec4a1585f9051540562cd82309f17033c2c893bb0db61b8c9ed86bf06b63c0e1f2859927ce17ec1454eff803a4f9a629c23b1be9033e07c80ff019e1bbc3768c5300960edc8aa81f906aa19242a7903128a60564a1a4e1d9c3a4f9a77ecefd0952127c80a4efda00212847fc4efb8082190a70ec6ef0dda006400d806927b607e4286818a819f50dc2a580ff288a314c2a9855107ae033c02482c32062054c05893fd2795033e9ce828b0bf609942a580ff288a03e406743ef80b6021c8e640cf8a9e19246298355286e153436d86e30d7a36f464e93bb0ad2039c0678413016202dc2868c3728520adc1f78ef51c3a09346f043ef87ae15a411c80331f323e2c77d8ef900ae1caa067c54d1b7a32742a7856901ce1b8c54f851728a6478425d92eb09c2455401683ef1dea38746f08de91bde37940678dda9c3b3bf490581090216387277ece591c1616e47264ef59dea37846f4849d1be13bd677a84a9093e39ea77ace59094239421f7c56904723e647c58eff1dfa3bd47818ef9019f0fbc0674f8b8472516c7c5545d8e5e01c27c5cf8b238e3e42a2dc3b30f621cbc038800924152a7e0098a9e9be7384411d8df2a8b318643224f839f06391411d8df69f0708e41228f82a8af1eec1fa54558b52506aa29d03106120524915544f8c92513aa28c6e30db61afc629944f8c8e489aa19c33f2865))))) (q (q (q (ReplayFast.packedGroup 6 0x222c2748886aa0f541c2848503128d541e44084fb11151206389813f090212da356c3430d5954161d083a31b1a0f92a81c5fb07460e940718462aa03111449054ff8ac61544a2f8650a62b05fc98a54fd8a0a13b44ad54fb8bde116aa7bc3a3074a032c06694f68d8f038c36354f9840e04d40e354f7925a1b1c466511596be45dc08d9114826305e409881c6a5774aec16954f5840e4ccaa79c34514392cc65988a1ca9e3142452154ef86823b4aa76c013002206bc0c5523fa47e0ca434d54eb86164892a74d1290389539e27e927e94ab139c28084f914a94e962868410985f02642084b99a7de4e9252cca59176630a49b58c2e971f1b5c3184a6d89961462517cb8f14da28bc1a28b9894db0cfc53650ad931e42b45845003883e400aa72c623092526865b384731341538e1be80db013207e263ec70d18f95386216803b07613a762198e9ca0b710ac82d54df879e15542084825904a191282dc41920b553762348ba8a9b7329416549979646265aa6cc5ef2805535e2cb929aa9ab090471f54d38a26113a9d0c20327414a6e0a4929aa9a3132c69747fd841e51b23dac69706750f2602b8589073e00bc2b580810b6e1ff43aa87b50e4212041e454cf899e062a7ecc43908663f647e654cd8136171c12f5461a912124a266c4cd28c13f66a668433048a0f747ec54cd88660f7c70d54cb8996124aa64d047095240a2a03c4fd10994a0e94180f08bab175487b91caa1c705cc1a181a296eb4dbc3f4d0ff0eb64972111c7770c3604243ac8713044644323e5c03f16e9115e96482b483a30fa434381771af613243f481d10f96115a659c275046124ee87190df040e4ccca03490d921a0c0c49d40f784de32cc3f540f181e2074407b54c78dfa05d427b8b14a98b139c1f484c98a724bb426453d78e024f5a852c4732149506637c94188c9b152c326546f845e08b42aa8d9ca7cb096c04993e4a6db0c0c8b450cf8bc241f6382947708ee205a788cf17093e3ffa683c5771a0d3bf677e8f109de741f47798ecf08563b82662cb4129162d2a5cbcb97198a40e2862c3a108353b36218842f1d990a6e086829aa0fb41f42168439218141f683e843320d13bae775842d087242f2775d07908664192494c6e927f20bda493c5510ac624a448c8927125624742d4863b0c9643126dcd4b1059933d62158cf49b6b34bc9b282cc9b4b15d42b78579219d029601c821926da0292683c0391a0d36662aa854d0b6136362ac85510b6136062ad85530b6135c610a946e9a9b0a841784d33a5c2070a68ac037032e02aa67ac3a9109610b42148eea99ab05241bd86f322be0be4184832f19a9331e2db85d4993728fc5ee850317ad31ce968937284d3020438940a988e22ba202acd4d00aa0f746b8405580aa02a41348d98815302a463989d18afa1dbe41484958f621d9414b42698a5614b42098415232a3632054cd4d0a5a15f402080550a5602a46c68d75180a465468a85550a9a104c6da83b10f5644c4134913a83ef11bc57440a99b320f6ca638d8080ab015463983e31a99015664d80551b7202a46c68d751a2a15ec01c8d4d0472091467a81f7082636d43b7925c83ef165c6ba8d150a5614b42058db5003208c413291af1b3102a602a8db90af6326c01c80831a9a0f746b8842129910156054852d00aa015c4e840a99936125464d86e503da07dc6c68d751a2a0204a658d710b0634fc6d2839f01520414a62810d1a66331a0fbcc9b073a020ca658d71015253140fb4d339a6601345258625058204ec19c83570ca502a601c871b0e6a02a20fbc06f193607dc0f2852d00b20f4c6cc81031b0203ac2288986a99700e42be94c990521ec439c80a9815203ac6cc54c7882a114444687a70e2a44043e08cf50b2e017c118892504de3452a2bc41528ae2232a62c10b021253126a6c061048609146a6816d18e553166998b431b49530e08584a12983186424454bf887e012c05f522f8a0607fc91754bd89de2122984c4f126111f7e3f387dea4ff07fc93f4183830e060aa4ac043292952ee41793b2a7930bfc9e454b58312197c24894b4a9731ecc20d54b7831252d634c8336870f1e8c1c354b38a4e148c57e54b18aa6159432554af8afe192a0c1c1830055529e1ff94a6a8eb51d42b354ad879617dc23054ab88b64ffc2f7828ca95307a427054a78a1a1112a52c68d09c14c1e22d845d0dc64c1a683cd0724b9197e0c4865e8d231a4434a8566a94717bc88454a18af612643539458a93f0364230549d84de16823dec7cf0f79526e04880c0a93306f4985549784ca0a32a4ac0910055524e045809122110a6e30e829a87ef16d41fb54918bbe13f42358da88ee71c1429c45cf8d4a15cc2e740d181a21dca3e6c0e70bfe1f32657c09b195d523e00a80230181436686c8234a35346a410c531f864e4c7aa46d2c9055d23a647488e1291718ec54d54898c56189c3795487a22e4ecaa42c5970465187e310861f0de55046100870328220e22a41c68f0675520619b81210d321a4c246526781a2499aa3fc28f01c617ec966845ea8fb0d6463154778e0a51daa3dc6ff08ee51dc3f987f5105e206433986d30c1951de10184770a7551d6011840ea447036448a83a30bde4424296870b04120f2c30a83db07a6040c63280af016a51d4a3b947b0aba158433390eb2445) (ReplayFast.packedGroup 6 0xd0c31d86f70d021aac41d878d06360a5416747e78d02551437b83430c761aac421874f108220bc917818d0052005c091813b2476194c451830d02c655149228c530b4654b433946878d0e142c283894a8d0f24ac284891883a3229c0c693b081df03bc0e894a5074e23d4a888025002e01f40628d0e81df0744a8784e3074e23d4aa280ef11162144380820324c21fec3d188710cb32414a9940ef83a2544407786591242237c48295508d0b5434433846510b91966aa285630aa2157c2ac86590e0222ea32cc65911460cfc0e8950f09c652940b895450d0a219c18187a48d0b158c2a8855f0ab2429445d4659920a225a32ac8cb043a2362077c1d12a1e138ca5281e903ce05c4a889545128e246442f94f70e0207fc8528473014603bc19f914d00de228c47081231b05182e1d083a5074e416483583e90b4f11fc49743c98caa55120e8c8b703a20f246c685a711460a1c6c6954503a20f240bb86870e02229c42a847304065314a7f88aa8b4f132492187ef0fca182c6bd94ff0b4d182eaa295531231132627284e712310f260e895450792104c0bb831107420e94222844909c6547c289809f09921c0ca1c8b1489930e941d084450a261124012801711460a1c05e43c9915e0e841d283c90a2611121e4d54522ce220c1e492410ca50f26aa2916729fe55441e4890511950f26aa2870106e224bc2f490fd120a54da0e8c8c103a222dc4b083712a8a149434383c92a5a251ca9188030f2e253c23f93090826547ca33448388fe4e6a1e4c9612a8a0f24241950b0c16177c264460b8c1622ba32ac65b127d182e4b083c90906182c235954509ca16a440b460baa16169eaa284c9aa9624b2241d54510be459c43043c982ee1a1c29283712a8a080c23b94770fde0f2432d8c0109050f26aa283c9127d120e40085df0bc2547449643c9a8ee1fbc3f2847704061494209869d09ca1324263848328ee1fd440c87ef08ee0e5c1e488010c16207432c85b50b4e45121e4c5df0bc224bca8188ce83a355149db95552a8a07444a4895f12b2459c4a841d183a25534a81896106e255141e485250d0e1954a9689472a46201427687e71092253a32ac6870a4a540c4b083712a8a0e8c1d284e708e214cc3fb86552a4e200a32ac65b119e195443043c986e255141d083a3074a0e9c4a1895711a2253443184f90a4611c429980cb219e17841018cb10fde1fd4935918f10021cf4213843904d61a1407a904d0792415a0e8c9610742551c32988d50bbe119c0e8894312ae234443184f90406363c658926b013e1fe2aa3c9612a9e07444a1895712b2218c27c84650a6608146c787f524d61cf4aa35551a482228a46ac95f12b223543e4c4650f914edea85954d2aae55449db85df0bd223529dbc961276d253632d894caaaf5554aa25551aa8a5544aaac91912422474aa9d16712355546329950b2a9a2584aa793b7916e07469db84e708ca07429dbc3712a8a54b49db8946aa9f1b442ef895f12b20814232817729895536aa2892d126e24ccaa5d167125d55261d283a709c2323c26c5547884e4b9aaa2c5630aa2157c2ac93acaa8715ac8a25541813e1122a9fc1351e6d54f61d083a720c212a485a551b837a1122a07cf4f093a3caa79bc3a3074a0e9c79f8f4708a23cda9aec3a5074e4d724f0c9e1281d47962b180290abe0d448f2951b23c536a62f08da899971c04665553b8cb6254aa9cc38b1e4d54de32d88e2aa6b1b648af5533a6da228aa98c30326d554be387947caa5b196c4a7531386a64c4a293c5270a4a2532a90c0cd019654829d8c413276148e61a19238aa57197c4835529868a531aa1cd439111543c630e90f0aa4f176422d48d386de0dd432988d2aa4b0324a7b55238bbe1784a90c9372a06234aa8fc88b0a262482a8ed5031199546e18582b09897312c86554f383da1bca8e5c65311992f1601b8bc4a1e3043463cc313053a43c48e547bb88a253843dd8c78a18b005c20990c4966353cc59851ed8aea47b2899c5750ba244cc41455198dc21afaa8bc0250abe097c96c47c989ce1f22a8ace6b0e564182a88c50d2a1d542e1d183a527fd52961d283a72949542610180f2a647032c976c203264614e26b9c50303fe1bec6b992ed24c14ec61d083a52762106aa7fc3a3074a53ea9a6d5092a22223a329c6530502228a226c3a1074a02e4289844ca18b00940604c4f85d208ca462c5230a5224da329c8a30ca6215427182832a06158c2a8855f0ab222ac46088bb189e16a44624ea1848a3a826c6c5630aa2157c2ac88ba99cf0e94862496583ba0e5240bc8170a65194e45186532a15258667389610e0a2592673c6ff0e02257a493c3a5127a256c4b1934d1255211e7cf8dff0d523e0a329c283124e53fc2b192770aa20d6432993151b1a211c0dd88af07420e9c77e824319cd211e1d083a5074e211aa7fd517026a225a93bc20b06ba478a493c38b0726249c00f85592a2a082c012855f02ca071c0f4817d04c209fca7f93ce924f0e2c14183a50742005c012820b124e49dc0e44927a62a0e841d283a72a2e0694423c44d108e36344935517804a0e8400b83a524ee072aa8ac30b0465544e20f9096aa17009400b80bd2a1554464b184eb12b5543e1d283a7199154362398469126d542e1d083a5089a211c4535509aa1213dc2818956aa13)) (q (ReplayFast.packedGroup 6 0x11dca3388588d0f24bc23f89328c1709b407795450c761a1c483426d875a03bcaa2826d0a2a182c31d88e9093a12a4483896302fa0d4c10381351e6e070c49e80b90f1d182e1368515075a098c2b185510c960764305872d007e048c1d383a1074a1d4473d81570892081c1d183a7211611446d68daf0abe06b486381f923621e9c880924f124a3efa3a8c3a3074e422c228801f0742431c8d887a70e2a440464287c1124a3e6c7cc8ca31f7d1cb61d683a30ac6154432583a70c16422c0c6826303b23d5c0de8ee7010600ec0b18e7b01d6015c396460b84da14541d682630ac61544325849f0ea60e841d183a508a2546c79d426d83b203bc1d283a704d90eb60ec80ef074a0e9c305875104da098caa283a107460e9c3ba863b12b6258c1d6905108a224f4a85878fa9fe21a423b8966875b18ec1d647758ac6154432583a1074e41c41d283a320a61d4e3ba847f0ea653fc4974753925e542c4308753129d1dd6499950b29fe255c431875388ee2eba3a8c60b04c6158c2a8864b03b20e841d393150ea21a1c83b9071097a519c48e468782fa23a41a994f88c17098c2b185510c9655141d083a70c161a1c3a887530c76223c9ea84f1075a41aa3a9c3a1074e41dc83884bd110e14249ea47518ac6154432580ef2a8a0e8448388ff0c7613bc83b46878ac6154432580ef2a8a0e841d183a5074e197c983890711f218ec829460b8ac6154432580ef07420e8c1d283a70c16414c28c865f11f22404342d50b29fe195642b84771205182e0779545074a0e9c31d89070cbe1462131c5630aa2192c077954507420e941d3826320ae417c31d89070cbe256c1d6c47f12a509b6287865f11ed098e2b185510c960e941368263074e428424b83ad093e3d140de8ed9074641fc0ec81631cd203ac02b85a78afa1caa136c263074a0e9c474849d095204d479f42638ac6154432582630b4e128c13645a784c6158c2a8864b074a0e9c850849704db14641d642638ac6154432580ef2a8a0e841d183a5074e197c48388750c761424850849f12023d140ff816307ca23f42d1865b243d076645785a703b2158c2a8864b04c609b4a7f841301de55141d083a5074e182c32f8515124e0eb431d841520ed169e131826d29fe104c07783a5074e169c305865f0a2e4b6434280250abe0a1412f460b9202119447c45a7aa1e09b432a826329fe22bc34384651266169c20a860a8b4f543c131826d29fe1a1c23289330caa22bc1d283a70b4e427a343c26329fe543c4578957126e4d744a74655915e138c27c84ed2a1e255a1d6c3a1074a0e9c82c909f093a429a1d5c7010a6509b613688af01de15441d083a5074e415484a855907560eb424f909d1e7a2c6c1b68fd08ab30e841d283a720aa127484a43ef874a4272136c26d01de0e9c1d2865f113d09b613194ff04da22aa1f4c65d05fe19d218dc17d0ac600a41ab92dd29f20ac2136c3e9116d098e67390c501fa54120ecc4130d0e14140ec888e834703bc44f8355112d041e329951681df22bc13681a30ac61544077864b06225514014801f004a157c1cb83a10ab20e8c1d283a70c76141408382b50caa194c131823507de55140d1826d0a0a041c32a88a30ca60c440148563056a18ec209855101de192c28f875106351956356952d0ca91d461d083a506b2149c0de82d08cab1bdc35693a911e2210417f94ba863709b407781070ac61544325831a8a4f36dc909905f084e3b3a1f7d0a7218641dc8478fdf1f823e7430e810d07560eb42c785bd07dd0c6e1d083a50836007c2ac823500520e841d390d70ca9041e18d8527262a041a293c31b04da068c28295450c76104c37b80ef0052147caa4852711461ab49d4894f108220bc3a0c3032681149e36b875084db09b4083c10710dd09b60d18741262a09b44a3895709de149a136c741115e4c5413647518292517c18591208e830e941d380ef0e82145464486d72a8a068c48c89210d5a228ca2f88de8e83138c28785268d5b1a0410294ee8a4f55140d186f70d020dc4293831b0792251c4a1893f02ee0e1c49686ad100617a4466865306824812356c7f70fc61e5c93085332526073c22884b8870f540ca8594ff119a217c4a494770bc2473a18dc3a3074e149caa281a30dee1a042b1855101de192c1b883a50c7609b44a7952d12ae52f423f87972142422c40184552a4624dca7f895e84db22ccaa29167116d0766271931529f90746a33892a834703bc464410781de23240c695070fce041c0ff8946820f041c46287e7125a0f241a195450dee07440ec88cd0ca6068c2ef85e30bca0e1c1a195450dee1a040e88413072e2114355916f0d5a18d48a441a386861bdc340817306e21b549dc87510f461e3c31c81a324724afc5e2831a83b30d0c340817306e20e841d285e90daa1d44aa081a2820f1f9c1e483432a8a1bdc340817306e20e5ca81950b29fe233442f894903f6032c2f0875303b21b549dc87510eea1e3c31c81a3247246dc136831b010200dc083824b04461d023a9c753128d1f9e2b1855101de192c34095450dee0d0c31d86ab10761e3418d818d06220e841d387e7205a1fe41b2837f0ca620141d083a7052a491491286558caa3e62402c37f0ca60e841d3816d1dea49145cd47f98dee0d0c340863b0d5621143d187f905f60c3495f88a28ff3) (ReplayFast.packedGroup 6 0x1c0429b921b040621420d1d545128622046658946827f074405095112a8a1fec3d1813f033e22cc0d182631286217c44089472a4a4f5c476953304db083c185826c834722cc09f847f03a20284a8881a311c909b638683510729068eaa281d1014254444ab87fb0f4619620cfc1d10142544407788fb11fe11fc47e413f8ff61e8c0e880ef2a8a04fc480865911b5041e41787db03b255141cb8106827f551409f894f0ff61e8c0e8865911c504fe3f787e50fe620bc3ed87e103a20284a8881d92a8a0e5c32d84b5096e050c09f89471116255c4788d61261216ec3648683033e041e33984af09561624083419f83a21a3c31981a311cd04fe09f819e83470d541848d190db21afa0cfc1d101425444aa287fb0f461964472413f827e068c3f987e12a8a196c25b81d30fde1f9426283ab095218f43808141039e04f43f8874b105e0e841d1819f0cf2168c5e9826c833f551433883a7033e0f8c0b18f52833f0bec0e881d92a8a00a400b819f02760eb648283031145067e1d183a5074e3d1c79b8de902de1cac0f080eb08ba067c43e43ab8c66551438087e10cb612dc09e84b5105e1f6c1d083a3074a0e9c25681232a7a1144136867920da0bec1f1816f03c2083c22e890c84db18cc1d083a3074e168c33883e502da3bf20d1c7ef0fca1fcc3f095450cb612dc0e984c70d060e841d3885f0346418423b846d129253fc49641a383a21a740ec85790e3e0eba09fc7ef0fca1fcc3f095450cb612dc0e984c70d0613142dd8701096a20bc0ec83970ce6162409f81a30ade0eb20d1c1d10d3a07641cb83a1074e550c837413faa8a196c3f9882f0e021f8425a86730b121fbc3f284b703a6131c34184c50b761f6c0ec8397095e12ac083c03f0ade477a050c1d103b203bcaa28025072e0e8400b83a5074e23dc48c8921088e197c264891b04da196c0838859040614dc3f987e10fb60f0425b88790a2e02fc09f814120d63b8c01d80a10e361c4c0d187350f4e40f41d88d150af212ba083c1d91236248422384c901de23dc0e883ab07821fcc92181068783076407788f702fa0744aa2865b088e24643f0848311d64d8c46f43ab83b201f407395451236196c1368921088e132438083a7074a03bc47b865f07420e8c43c85171996421c8358e750fe6015c395882f0af215bc3394387920a4792136c1d91232436c22341d19b1a0fb425981d1061211520e8c3a3074e55140e8826d078213ec1d587f3105e0e1c38085630aa2192c1d086730b4641a485a83e5093e058c7a744b38966194caa281d104da0f0427d83ab0fe620bc1c387010e82238a259d5450a520c0c2594529896609b41e084c189f603b2259c3ed2a8a074413683c109f60eac3f9882f114612cc9d99537060e1152259c3ed2a8a074413683c109f60eac3f9882f070e1c042b185510c960bec22a8673248a08f47cb445581de551432b865b2a6e23f414f92ae87db55140e8826d078213ec1d587f3105e226c32e830127650f061c381d104da0e9c1d280ef120e197c4ad85630aa2192c5928952870f551438083870a5209b40e880ef07420e8c1d283a70c7618f431b88e9120e54ec32f895b09ca0eac3f987f70fc215641f683c111e60dcc259849d0982413c22a880289670e9c1d280ef120e197c1c3826d03a2158c2a8864b215e54f4a9f851887830e9c1d289070cbe256c1cb83a3053e254c23f9081096e3f541e0813f0efd111e0ec80ef074a0e9c47b865f12390fbe25b81d324650e1e13681d10ac6154432580ef07420e941d3838707de41a485a8497093e42eca0784b311f2197c22344b3870e0e841d183a5074e117422d81e90dc61384223d51b0a310fbe13681d101de55141d183a5074e18ec31e8559120e24f44b1865f2a06542ca7f845b12b6235c43489670bb21394658820316da49aa1c3c26d03a2158c2a8864b03b203bcaa283a5074e23dc49589210cbe18ec27d8515217509b60779545074a0e9c1e488fb1296197c37b89430a4a19fc131826d125a0e1c4a3426d874a07441d0826d20aa09b40e8954512960e9c1d280ef11f6197c4a1894709d20eac3f7867f0a4a1bdc1e48263100217942f181d9072e111c0e885630aa2192c1f7426d928e55140e8894b074e0e9407788fb0cbe250c27483ab0a4a1bdc3f7867f0792098c40085e50bc6158c2a8864b0746115413690852a8a07641cb84478c7218d41d6c759096509b61d083a3209d098e1b783752395074645783ad0c16127c223826d03a2098c2b185510c9603bcaa283a107460e941d385190cbe21d4480868511f2114479d816307ca23f42d1865b2441182e223826d03a2098c2b185510c9603bc1d183a5074e422c22885190cbe240447c94ff27fe1952223c1d12a8a18ec1d383a501de241c32f851904db07441d682630ac6154432581d92a8a00941d083a3074a0e9c13684510d0e182c31d849d095224ac49e8f51088e4ffc985460b83a2158c2a8864b0d0e0e9c30590c28d0f03bc1d283a7269a541ca95460b875a098c2b185510c9609b422880ef074a0e9c24b860b11f2197c343460b87420e9c907816329fe5412136c3a3074e09b4251849d210d09b61d183a72116125c84741d183b209b41d083a52a02076413681d10c164c5413185630aa2192c1d183a5074e13ec84790c308a21a1ca7f93ff175e))) (q (q (ReplayFast.packedGroup 6 0x14a445088b510d60bf427b81fd298e074c68f80390af646a48e946538ca6226232ac6351131194e10b8213042a0cd419986e1267118e60ef83948c6b085c10994ea8c17084c10a82391ec914a629488928c0f05fca7c45f584ca44ba2f1c20f23c516ee2d4860c8a53085c18689051b71120e1848217042648921c3c8b90bea14a4109821511220e1c2f8827f0192080c30387090906213429c8dfd0fea01bc93c4483890621ac256c4fd1159120e2718213042a17c413f8709050612b424188c709f622b2241c0c903de07a42a980230ac2005438586150c164aac04f90df06be120c20685e28907084c2dd83e10906512a305c33d29f2224a303c891070e0a0c45045f5912217d41c3452991220e1c29485f5850a214a2ddc0230ac211249d2844e8907159410b855304261944241830e8a53224425685291171157ea4183608a5311b445444af8e1618521c3c8910a52157c1c385f511720cf42b084ad00461034109855b0b760a0406b8d710bb2182c07e942b25e6181c0e0917d192e12ba305c8bd114249f4102860b250d16ee2b084ad00461034109948f0526106c1c5944b07c216ea305c42308763b422fac5291149157e44884ad0abe247c48b846b1245157e44884ad0abe24e4232895c8abf2244256905c870f22442b084ad004614a42068553042600542af838725e603f42f1d4b911490e1e2948561112212b4011840d0abe17d417d80d71ae21b8c36d82810ab6168c8be86bf0bc6181c8d084af122e0e1c4914607842647422fac213289616ec2f1c0fd07c2106c452455f8abe178a2ddc5bb04263dc410994248b77084c2d182431ee1157e2fa8292870f0e1c48445298a5216ec45e855f0bc617d618688928bc7159410b85530ac2084c2ad92250b623dc49d683011131157e44884ad0bc6157c43245e3912212b423b846f126916ee29482928abf11ac42d45298abe178c45e8891050214a425685bb1152228443588c7117211ac281927c8b77224406b8d710dda0df42dd4529867a14a428794308b7702e4104850f0b75179630392711abd178e2af850d1122035c6b880cf027e1b8c37686db05020df43618361017208242ddc17f29d2040a2afc891050212b410985bb013e03f405c85290bc6158c6ff855f0b46242c48988771222524448745638bca25542b188888bcb179444284e510fd179627584fd1281178e448852901ae35c42718519019e23742afc8bd112212b4383855f250249f43d0846b0e9e21ec61289308abf25542af88888b77224406b915d11220a04695456389e225122afc175162914a619e852911421566435833f1139154610094268a53085c10a8333066a07a43718d7089930f7422444c79d42371225ace990472371a259c341219512be45e85cb118d12b607185fb1ae112ae3ef88488907483417c445588e2140493e444d9f0e08e4724413f831204fa223c3f926190fc62fa827e87db005c1068133254a4d540578102879316a41c343c3860e51f21e0c6e10db20d344b28336875f0aa419d43ad802e343c05a92e087571c0486a43a7802e03f499443a58bf64fca1d1c35d23710e8619b8333072f17145f14387840a11ac2ef8106863709bc145427b81224ab2131c4a5093e40420ecc47708e226120e9c6fd190e0e0a0e8c4f10a1213f461f41a386862cf20cfcebd206a066478f414183fe07f40fd89ba827f085c10a86990675041e383898a81df1cf43cf838081431c244f040858cc2120a014d2c307e100962be919a803f0d3c63140179b1a55143808085004a02840e8844d2a220e841d1807d07ca168c01480170792068c3f9882f060619e200bc1d1004a021401480a107460e8403e83e50b465514380844d2a22007c09f92430fe620bc365801711de05244718355053e3dd41848ca305e1005e0e880a12a220094226813f010a00a410283a3074201f41f285a32a8a196c00b921e8053083432983871145005eaa2865b03a20284a888025089a04fc1d183a100fa0f942d1870100521fcc00b882f11ca0eb433c4029a486486c451890510e1005e23f95450c7a196c0e880a12a220094a85844d027e0e8c1d0807d07ca168c07381d90052005c1d387f30fde1f843ed882f0fca12d425b8679027a074c0a082fb245a1314091813b095a24143958e6b08a22432042c02501420744a85844d01ce54440ec80ef2a8a0e841d183a711f6240443a88ff033e23e4380921b00fa1fcc3f788fd07ca1f843f2865b0b4612d46b092210786114431e9514804b0744050951101de5514012855f07420e8c1d283a7010a144c4578263120223fc42b819f04c21c042728203213e421c8358fbd0a6e23f42de87f30fde196c3f087e5096e074c2638683020e12a446d81351ea1098e04281d10142144c1ab817d04c653e4473426383a20284042851304c60154012855f03a24b6412f817d06ae1a3c1bc85630aa2081c18d94f91276071c0a4865122721b0413d81652a69098e0e880a1010a144c0be8357115e544427294f911c902160e880a12a22021409f8943110213ac4a3413f827e139427e8886827f222c2788956810b074405095112a8a04fc0d1826311a654b4433888b12ae54844a7817503f614941cb88f10906050c0424397872e0c24473439783a203bc48088e706aa0744077890118ea3dd4137924484c7) (ReplayFast.packedGroup 6 0x14ac20b8ad509ca2b62434c12300b1219e4318be517de13bc5eb486390c613ec2728be890cb218452284e91481218e5ee84e917a92186275850317d1217e4288b4a818f031c52084e5147d21760078c6e90b7186430d8d6f1686349220bc85b082e10bc2118d88882f364420b8d9e90b714ac296919517ea216c6bb843b1921216e21a84371941216627f884c8bcb0c0c2d485e4843f087c05646398cc24e6a1e0c30707824f7417a86d70c71215e236846f185120c60da9110904b15f4020849d10491c7e2bc84a3086a1a8c38f883090ab0ad415882b71a45214e220911a90a34f645a384f316c12126346926e8253032c0944845998e43e49cc48178a1e05fc40b484180d233c241dc1890d324d5c2488336903b1e5c0e24817841247ca402c40f0b861b0a400c20723fa070a3fec21b23d6165c1e247f981c200aa3f8c2031da51f9e10381e703861f7e05780b50cf904a623b82032405002621f91850a9a434a000c001001204a23dcc7b9078d16562ad85970b2a01b401542df8d1a1afa09ec703027a0bfc32e82de8fb702349f047c9a6ae36f432f43ed825a0fb22cec0b1020516662cc859c895712ac0424017802e5252348c0170d21060e00b81828f77005c6994797802e4b823c7c01728e11e3600b94528eff005c77f4775802e51423a9c0172781027600b809c8ea3005c9e5474b802e32e203ac01700e91d0600b93528e77005c9aa472d802e4d2238dc01725491bb600b91648bf3005c2fc46cb802e443a364c017244d1b0600b916c8d0f005c8c34685802e43aa33ec01721d100ae00b802a8acf005c2b346738d4614fa1c0d2b72361008e461802310a6224c00a838704ca0a241ac886b03f60d6c4638673060222e492688ac804719cc01183011185008e01182870d09008e33e8673002a0cf41c3826505162284011886b03fa0e043ce8783269622c2339c67311251a16461867d070e099400a8213117a0a2c6c085a907163dca33ec893070e0874339c483113119662ba872a8cab3da46f9460b819e12ba013c027089115960f594f289671bf425943c986060f222b0c5750f7515661bf8b30875f06041d7452986161ff2292c091297d148e0a58d4c895b0d547ba4375802e09941c3924685b70ea49ce4267a892527a125c5c1226d05de37e93a882e7188c688413f8a0e40c209ec7030d95009e227850f0821008e45c8023050e2282011c023002a0cf494087a10fee081446393771159008e00a833d0aca009c011856106ba04fc91188a1117222a410292810e121e843fb92050a76138c23288a5017204f4225413f802a0d74291413d8a52104200ac017027e099c25681772446214c45c813d114a11cc38580150aca154c2b0855b22f251d40b9813f095a099c0bb9223002a084c3428f7a82ef04fc2568561027a008c20689990ab20e1c45288a9116a1f2445c413d84ce156400a84ad027e0e1c1ba82170426144c30588b925aa14940bb865910a6032c1018673013e092c45485e908da4b9c96d873b027a463c3c682f91072458c16d8898849719cc2568267027e144c38586c30dc6468c32a824b087e0f4c22d46558cb20e1c1328289002a084c10a86551ec9092e09f8659070e099414485590826005434e8213049619547c28efb1ef1195632a83868ce704fc256851304ce1c2c36186e322f2008c2b090df0ce610448d1846107a6113a339c13f095a144c2254659827e099c38584ad22f2144c0118561244602e4208844a8a53478447a42678a52196200ac267095a005445280b904ce12b409f80150ce6229200ac4ad027e005445c826708e2119445e92231151005613384ad027e005405c86738a264d6403e8d0e802b229410b8215027e48a444e8023042600541898f6b1fb63f64755913d0472386a00ac8a50aa6085400a8fb90ce63a9c21c87b31f6119ce10a82131ece008c89e82391c1918d606c91088c1704fc38584ad22f222d2133c38704ce12b409f86730e16517c4494559827e085c10a9229113912b62568217042a04fc91488930ab2241445044ad917221ac0ff82130c1618d42568f810cfa22d42b28027042622b42498f7f08fe22c233ec13f0aa6084c00a850d285622943d98e9b1f0a10e47bc4635870e1a1c458867d0c6a196233ec287114208dc11d942d1185182e10b8215027e48a444e860b070e092c33e8685870e1a14343c21d11311a161c382650c6a0a2233ec015004602f4429886b027e1a741098e9b01464a347c24673a92e0e1a32ac21d0ca9182e2948217042a04fc914838704ca228414485590c1601f47044523870e099e132828882e7084c7be823b047240dc71f83e12072107c812413f82e604fc294838704ca084c45088c710d6227445c86fd06824a043cc918f0cb20a241339267115224547be821300fa31947c18df7114a0f4c339867c84cf463c1c3821504ce182c4e2823b1c1222a47d783db1229099e10b8213070e087444c88b90a46099c9af86570d07052417c467d84264c0a0b9c13f0a5206344398173118d19ce2158f7882e7085c450889d11721bf46ac868102e6140c3d0879b0e9e204c5fd86ab024618cc16888928cb30e1c132828a827f231c10b8215066605f44358529027e0d1445046538c3a324c1b6413f870e194c10e8213042e08547b2833302fa0cd433e813f0622)) (q (ReplayFast.packedGroup 6 0x5b444d88911a910f1e0f68059007e018412484bf0f521c642b7853d0b5646d4301861b10f90e0602c80610ade456a000c1ed00b200fc0308249097e1ea438c856f0a7a002c0008d910c0616ac43783c51b2a19c40b68d4480030184000823b0a8900060f68059007e018412484bf0f621d1c3d387150a7a029c1da845100020f1a124c05903da10ac20a8d9100b207b4216842b08f232820f6c05900160f8c030856f02c6121a093d33517a2272c2368bec80b3016409340a5832e0292093c00b07b2359c6b681ed1ad2224c0938d7910b635dc2b984190b6a114400583e300c214f43aa87b90e46001c1fa41ed9ada002c1ec8893024e35e442d8d7508f2342c6bb8c910b6e0f8c030853d1492202c65541e5a4ba00e49bf4127824e01640f28d4100c208f41e241e582da002a093c3e3001501661ef800a80ab029c22881270f6d002e02c805518a211e4635800b18ce07b40f28c7b0af631dc20f8cd680ab01640058c6703da079463d857b18ee10e44f9400b80b2002c17d841700aa12c462883dd10d247ea0f6c059082e0154020803918ce12c462841e58c3a016463b83dd18ce31b4092c04107020a5a02cc2410017016424a800b024a146c0b2857d07ae079402b848701d610b439541e59c3a32f4254849f1b0e34fc6bf412584920164005816518fe18bc6a5857d2415002e02c800b18ae0f740b28cba8017092424a81e5001614ac648400b801614ac6bb400b882600cc92e87630e8a1cdc0f6818d0156002c09241ed83da14ae1ee851a83db104c20b80550a5630d492e875f226215dc663928d1a1616d46ba8d6883cb048c20b805503ca07b429585150a2e070c1af833d06ba105c296ca8b0f4a2a5a24ac249082e0154628849518ce358c6358c771a0e31b224ac58d0492314424a852d0f621d9436e458d80b2059462a452d907e31da24ac4a9093e31ec69f8c708493092402c841700aa12c46b6857d02ca121e660915b1b2e34fc5a18da1113634b2124c24908f231ac20b8055096235a4243842b1b21121e20b8055096211e44e88d6888f3105c02a852b0a5a1f52124c41700aa12c412480610a7a15c43be841500820ec43d38245110e2fdc38a9101184611441e3892500a203dc62d42498492105c02a84b100b20f5c2438c671ace00cc228823919c635dc20c85b50aee08643ad9101124a0fd4685807f08f1121e20a8cda88f31b940f6826f23ba0a2412d82e107160cda124c41700aa12c40738249082611e463b84871aed11e6124841700aa02e420980e70962169c1eb849518ce359c01980570472338c23c945d0fa111e62cb84510aee16d41ce852b0a5a11ec23c85ff0c0a18046cc917d0fd635e4685885b107a1ee45068ae70b1a501224ac41700aa12c407382490826169c1eb85b50aea1254634804108a20ec4a2b87a70f52021c38a87cf18b6029c23d8c590bfe36643f545a780c2180c3be8245111a1ea444387cf1846114423d4249882e015425886f10b4e106420b80550962016429683d70492319c6b3845104722cfc5e68ce301da2e74183828123b909261eb85a30b4e10642968575092a31a4020845107622f245e68bd10f4e196c38086790e2a20d405387670491125624a91ec8b4f039c375841518ee121e24385a68de314b40308c1517ed1bae20b8055096235da36ed25d18ed1876030888707890a7630e829c83e7153c2d8405983e6079402c812302dd016662f8033082e015437886e503e61b743758cb500b235044128d550a360f5c2bf8d431636351c02b82f5047233743fe888f00e2039c075823319160064a4c488f80661cbc3d891b11aa5016620b805507ba12c402c8c8a904b105c02a8d571a921864019852b093a349c41282390f621a74605872f0a32015c0de888f00e1226e2bc8cec91330c0c51848978aae1942449c3990736359a448cb431a41223e64580eb1a8d0b5e16b829a91170d7414946538626194a442cd5d0821220e54a8a9709d22a72440c3f70016530243ec52b1a7234bc6d547cb8f96449a20bc87d082e0f14437c23b00c112161818b80882f105c43e848509c61b9436e86c310de220416491fa91032214441486f90fa15fc44082c50ca1105e2718417110a21bc444c44f088a02446c54881910a105c271888090af215c5fc488784362fda442c87d07be0f741e2821b110a121427186e50dba1b0c43e83df03ca0f740f9858302de340443e81e503e605bc16283c504361bac17c8c0c910b0594629488390fa105c271857f0ca222062ae844f180a111243fc4e509fa284a43ec48509c61b9436e86bc890b21bc43e848514b921f629581d110fa13942778a6a90fb14ac0e88a6509f62982242c86f0a5612146948a56890b14ac242487988da2e8a43ac077005521be437887510fa21e4277887f06be2c3243fc87d152d21e643c887d90ea21bc29584e5152a0d7c43b48758a562bc443a8af910de0d7c548487589d22bca437c52b10de21d443b887b95f213a4578487789f61394583487590ea14ac57e8b0308fe2bca43ac87509c607940f681c71aae365a43ac86f09c607b420b935910ea21e443b8af290f314ac581487789de2c3243ac52d10ea13942748bff08da279243ac52b0a5a21cc2368bde90e7277427d89f490df138c37286dd0d85105e20b886f15b521c622985e690df) (q (ReplayFast.packedGroup 6 0xd9c49b8b9897bb18043254bdba2aa343a3edc7db1a1d244e4898bb497ab3dbc11d8ffc973f090c11b8fa0954b2a94804842d1d6928fe5ee8b9f147e2f6ca988bd697a72d0c4344bd18a32113a5e4c94f13d52f161bc81f88ddf1c2c30a86e31e051b7e024858c80d3023c5f184d11882155403443cf8dbe1bbc30a406980d20f3a5d7c6d919c92e76687918d020600049278b9b8aaa0f3a5ccc29f06752e0620c8ed496db455445a42e783ce0b9c5b1c20d12792d3e026873a968701cc3a08b3d91220d9a598c54b0aae192a592c411099e113a583c96703f11ef604c8183082111ee228847b0f7a2492578ce571c4239e4446921105352b6605b802a94df299428c48e9916a0cec17788e894db02dc058867c94cb0dac1b382b70d3117362ba84a30d46173252ec37b0ace23dc28d93c294b72d1c0768b32949317141e24a41848239c2518c097005527d6a06894693e7164c33349eb841a255491549e5844a00aa4f0c70b0d7d2776300851b05a1274630e858a939723dc17a49c591ee4aba4c5c3e310dd259e04b913492cb0c7c157855d193925668fe946d12b11f2e25487ca92c717242b3494f86d6253c1b34961812e09824afc53d22f91ae694e802b0d720eba4aec6ff0cf11bde38086f71885256e05b80b10efd1a5e19d86930d2d25662cb85a692af013c39d4955826e1d423edc0490fb5254e14f836692a30adc161812092430de41e283c71241252ea4980c491cb1b844a544d191ca1baa194c32909a253b24a7c2b7067525361d7873a864f1714193494b8b9223da34cc69924d12526224844f07fe14624a3c61d0189251600083ce864f0c9c12e49438c0a47824a0c16b02ca07121fec3fd221124fe01080e4927b1fb4116493b8412071235cc6e106460be2359c6b30d7124e647b83c4926f1b8419182f490cb0d8c1558864926b018c119493386ce033c1b0493186124aba497c417046524b61e2841711ee08ca495c2e90789249e252878e92471e3c254920e92431a4c2b3491f8a06288248ec6810701246e4b889b513be4dac4f2491988da2e72439c2030fe21b3c68d44e990e6139427489e4922f002c3d2491394b630ac9b58c308d2f1a5c2b34911841e1632476c55511d9243e4e7846b13bd24362658d649217127c2548ee69213181408cc11923c1241e7458e97093a3a4235cc6b90789240e7998f4292033a2c74a841f1d1923fe19281ab06cd23f628f8a6d089123ee6158c310a06296a47cca6f09f629a247bc6650cc6159a479c69109bf060c26f48f184c2157415a48efa32223ba2e1c5c3078923be23989d691db157433348eb8cce0f12474c3c50676146c33348e7864a0d82472c32503f1238e1be867d108123860f081ef10b605ba46fc207038523764f5812a91b7054c0af81f891b3175c20d43a1811e0e8412d48d7811a02f246ac0150e161e3435f48d38b3e313a468c08d2755233e0f481e1038d23360db81ad03f1232e04785c723aa1f2420848c98cfa1bc2463c16702aa1872462c167118705540fc48c182ae05a40fc48bd8a36159a45dc61d018122e63cb81f8916f044c01548b581fe03e40fc48b38a6e4be481148b182fa0712457c1e903de0482456c6870d7922ae348889c91532a1c54582ff1535229e1b592b5059d229634884d8914322848ea48a38cba221a450d3571ac9227e5b18b6108d62d3a44ec5c30821220626a85648fff1aa429f45d58b6e17523ebc68d03151efe04181e48a9315cc2da839d097a18643ff85490f7e1f5c440489b953a280c5459531152d224e290836a91230614447c1810055221e10e8301223121f639d810290df0784959486986f605240fc48659a7a0cd242dc12f026e0dd2420c20d01ae07e234ac18923a9118e20286952952118a41fc30928190f0614f834d078120d69008448904b14241c0481586ea09fa3fec26f29991fb6033806303f11f560f4919321c217cc23047d189224892054c467015115e62bc92588f9f12a43f691c11a4d1ede2c687ad834a07e23c7c78f0f5a3d5c2518f2c8f5b125c24c8f348f1f3cbc7ad477d81c647223b3c09703f11d563408343245d1d1e206840b0b861372000c0011081166600085988e570004a4647238002538a38ac00117311bce00094608de30004a7a46ed80023262375c00127c9115e00084568dcb000466a46dd800250ba317c00119a5187e000878e8c3b00049f7460580025222300c0010c3d169e00090d88b1b000468b456d800244a22a2c00119d514f60008d048a5700048e245218002344a28dc001259112fe00093328963000437641198002046224ac0012305121e00092ca88f3000489c41cd8002073220bc00123d50f1e0009160821f000408743c580021bca0fcc00103f10e0637b93a683db0004a4490e6814f0c0c076405988be3102005d33d10c9000602c857d03da0004216803b19ad0006000800b014e058c63f40a7800207b402c800b08f20f141ed8381197e32f420a8451111a1e9c38a9101014e24946548cad00be03da1e2c0010a420e060b1800a8003002c1f18000849315e401f84a907661ec4030c76510350006030823b00020f9c0f68059007e018412484bf0f5644c42b783c50702370440a83b58c0644ea1c0c061076a0e0402c803f00c2092425f87ad100e19c42b68619078d0e0602c800b0702) (ReplayFast.packedGroup 6 0x20fc3c2813705920af409791e70e760bd4178914309a21b8494e85c900a249d4154857d28761744405880f0eee1ebc44682410b3b394414d8e188afb090457842a98afa0aa432c8e370b9a38c22becfff1c6a15f47c543cf8aea511c2e842a99f4e3f147fc8577271644ea0f8d46b101d078e07d837b00fa01cc2d68069050a08340a4946d17320af417840fb80fa01cc0348023050a477407d820d0f0a0f5c0a98137025e4ff439d859d0ea103ee142807323ba01f40348023050e08341eb80fb06aa1e340f893fd02de27ac3ed82c901a6512c70181f922a2078c271842b189d07c6309861103e2054c0a2852b08ae27cc080c601059d03ee1eb820d050a4774011828701f64ff4a06816f13d60d9c3ed80d306f2236a07dc5ad0b5e184c3088023050e07c40a993f10fbe2f741b382cf078e22f203cd19d1c4d01ce03982a900e6182c0118287020203ec03c8bd28553182c1438baf029220fc5fa40739276182c0348073079e008c14383b90f0e1e141548367025e0de439d88db03124d140e98741240a47324a2ca8324ce2bb249dc06900e60f3c142820d1185245e2a587b2879f008c14380fb008e0f3a461cc5319b208b449e800f17b501ce0398069050a221e1f285a118a521963d2927f14111d06567920516150f3e3058b4310c901ce1e7815700f201cc07d810100460a1c0fc8c2516861d0449984ae90cb0f3c46048178f2e2cf2296cebb0876406a125d2c7043107160b787df27e10226a0a926680d301a41438089061e07141b0868f06f21c2c17d824b0a56198c97888170d79092e0348287011207141b08159041a1c2c17d82850c2a092c40b852d26ae124434c46b9959629fc5548b0b0c1f087409e45e9843608bc20bc0ad082d0226034835506120b14067816502b205b410681c50e160bec0118287050a17a42d183dd0b5e16b43c689450d7a027c27180890c1e0f143d286570d7114b654b8a95140613ac296481789c614b23c4c103169e113a35ccac715422b3c5398701110d183e5658a1516162fb455c45e98c1601a20e2c06905f6008c143835f06ae0c3c1bd8149038a059416c8209252e144c91182090e160a1c14292971a1e040c27185110a8a034c627840b08360f7430a85d9202a1ae45658b0b15722ba45818afd0e06485a1e3c5550aba199c1e343bb942a54a458142d9835622d20e2c20d01f61d0446140858c2a468c67c406985f6008c143828500d201f41ee83d102b205945d783cf28b624540e283b9010a0dac1b38bf5056e0aa40e984e3127610fc307934485532c345658b0b15fa2aa45798a150cb64f220e9c0ed15422b3c5688ac527be2822042c20d0172343c081854501a61cec042830906c60ebc1548788810b0bec187808503a62b2a0e2c06900fa0f4448a83dd28b60f3c5d78159041a0a1c14281c517ea0b640258b6c85b3147c17d8d0f0206253c49e80d32552255c48b8adb161a14146ff41c580d201f41e8891507ba516c1e78baf02ca05641068023050e0a1416c830906c605f425f8545116a034c0e28515077617a418f8789996e0be22f4c36328b60bec011869910ca2f9c36489570c2a2c345658b0b15fa2bcc37a863b16510eee2a683bb249e253216cc2fb061e0d4c2f4881712ae152c16c45e994fe2ba42f487889277343c5c1844a83a724ec1a984e303a52e0ea66833a83a703b45868b0b15e62ae431d868103a5205e5cc8956810b0d4c40b893b09c61e94042495792ae2c665e5931c92af1ae46274789961a2b2c53f8afd15522ae437e821d0f111ae63d2944515850b0e2778b0280d3008c143828500d20dac1b1820906f205f4187807d029221a445a8ccf0a8a034c1f6894109c60b0c1f286110c2616bc2d6804f12421ae433194cd106a2e0a161c02307ae2e74a2d83af12ad01a617d8023050e0a1416182c500fa01a430886130b5e16b41eb820d02b20c248ee93fd128a027c07c80890dda134430e81ab06ce29940c081ed005602dc7008916928b184c30882c30046013c687918d02061cec4a88605091a27cc348852a80d30b1403e82c3050e0a141e7945b07ca1684106815900d203545f4810309a202e453286dd0a3238046ff8af326862be2034c30902b208341f285a1077e0b141618023128a03e445a861d00d206ac1b38a6503021b740158e01016e2c624a2c159041a0b0c0278d0f128a467c0818b9d0e76155c0698bc912a22504679848d09c6143c5c1c41b189d2c6656a8af3158a2e0c9024085958e2a845628a7316320212627cadb240a2b0248bcaf3122e2b1223dd02f1f5e40dc23d9032986b38ec71f8e3d08f63822618c231003222aa612c8911181308e0c184da981b390c1229042981700541d681c6980b0a7c1994945841a2512600c7db11b52ffe197811b05692c861bd8685005607e408d82f8963f0b4499b82b48f0f02e49f8940c8f0b256c9f8922a8ee338c41229016810b4d2c3c387850fc61dc40429267174d24ee05c8d0f12752c6610e8b19164212ac58f4bfb83561f7c45a4b83a50213fc3ce8b83183e1f842f349459a1e46348cf894497ef08749334bf586d60d9c5f2c29f12612f261b3833b042e2f241b54a55818e2f945eb84f11485031e52a80c697db1c0ca194be9801e2f6c0004bdf87ca16649f347538ea64fc25ccc231001e2f6c3f6493786d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a246cc41311b1105620a842b200510568028415201922f65eb8bc708da270a1e7c42b079d10a621488bc8fcf008c3f34485890a2dc41808bb4929b40ec81284a91e3d25167fb8f0f0952403a49dcb250891249e00a871b11bd248e4e5821305e124561d68b329083126c493907088532104214842f1ffd23a62aa88c3803208c2420d00d1fee10d48044431954a21042188eb0917b40647fd842b2011226e08d81f8854f0a9c19a473b802a1cea449ca3d060228a2420caa51ff520ae283850b18590cce15283328347068c596480f8aba17144f983c48fcf1b244b147bf884e1efa210c4211b9a107c6ea44218872108473347db8cb619e23c3d20f124648dc3c74781a676326c27d84fd14891d0654e8787151519d694d820d0fda210411846598e822b2a307c049026a0312305c5f10b351306167835505690fae04c840a874f248415a42878fda08c2142c5af0acd036605780b50055022620c8e4c80eb2aa410e8a7e80130a1c03a8a8b050e01d45678acb00120cf401180d915a20fac04483a71412168c3c68ac7158a278432d8f5881130fac2d18075050e03645688acb159e1c041428a731542022410e883310561fdc8c784c124ce28249118ac289831c0490d8ac4874f05241d3883e87d701d414380d90c162b4206cc28700ea00241428acb14e6008c5678701041a01f45638ac50c7603641bd8149061251b441f8137025e282439d83431ae607e4558818915910366567865b03c62a8433a821d0f01022656781e321aa2a8203ac00900460a1406c86110c2601d4044878d075a0cf436189e109c603b453f860f03fb1804978407581b2184c2d1820d00120cf40118287050a01f42d785ad01121e3436189e109c618cc323856700ea0f5c48a83eb02920c2488582c105e2086c2608a15161607f4a2644c181da490c18187ef231e25121f5c1e3078e03b4a1140758112002419e802300fa083403a40d98112002419e80d9075a0fac54b40d98c16022203ac287050a488c09a910b03c601d2044c00901b21d0400487db06060a1c04440d981b213041d6c303153503661438009067a008c1d3820d026a442c0f187e7050a196403a8a7f01b24bdc30783ad03f11f6e50c834516251e2619f8abe8f0f0d145014089840a0222260ca9d152e130454847858d1e27823a9c68d07891d460508b0a87d703b4271870b07d51966004833d00461d421f5d45b0d850226384916901da1e843fb865880eb01d453f8afd15522ba410e8089269501d68b480ed0f32138c8c7807507d602e427c8a7515a62fdc551475181da138c03a80b916311d065938b0c8dcb0d0455c465989c60cf49a2883b156e486c9bb8a1a8c1f0dec056821d15510fae53c8ae307d6499a290c65b0e06495c1c140698936129c820400980d20a1c142800900fa0834290937d0cb2078c307946d253a03541ee8c010826090435cccdb1c711966004807d0a4201a414285ff1fe20f7432c452180fa148232ccfeb1c4a3f9c01a8575085646c43d59131227644fc7d294cd1fd1183e12082371bed1486034800903a7074c10fc243048239120e9cfef048a3892004c07d00d2008c14382850012184430985af0b5a087c48a81d30436477494e80ad05d2003c00c801b01aa14ac490878d0d2230c410688690206062c05c81ad0f662e5c56d8863189d08ae25484a1204d074e10f80090b5a16bc309861100fa01a4011828704560f74106815902ca4ff40e983090c1e22d437283ad0a41183e0348023050e013c3dd860f0a561e3423d460f80d20a1c290c6e10cc64bc44f0847a83a7184c30885a305f601a40118287050a0c3c35c89dd0ace27cc1e381cd0a562f7434882d108ae046c45a8db1268a074a25acddf04723bda173c7030705087e1eb800880e704dc097802a801301f403482850bfe01cc48a83e51f06087c173820d02ca002488584b5116a1bbc1f68c0d152e2a4427d8a9c896b01a414382851a1e070c3f69015095e11ee44d8a9a8013087c7c180e716c608b41178d0f011a003c2a5855500121ecc12f8413186a091423d43ed8096110c4684073850a01a403e8072845702b411c8c6080e716847c1406980e601a40118287050a17fc115807d26fa083425a84130f0a19641b5869d0a42040c06a83dd253a113c70184e30a7e1d0440787af07da0c0c5454521841a03e405b858c87db0f741f644b5841a01a4039822b00fa4df414284b5029251b43ed83dd180222d406a929d2896380c5468eb9085610cc1208dca896b01a4039822b00fa4df430986110b46008c143828523ba22a470184b501f22fec1b583610a421a3c2c98c0123fa23a41e38be2896b512c25a843314ea2b0456f860f15450fb625a8e03289601e401d91b0855721a49049224845701cc0348023050e0a14106807d19b2314c11587510f0a05241f684af0dd2405432c92af0fda24cc155920887db0dac1b183ed01aa1bc2115cc5319b208340118287050a230c5cc814928da152c2aa85570bda199411583ed1396224c5804751850e0a14116859b00ce12bc1b5836302fa15122afc55f06d5196610680b9037e04b43c4457da02a1852154c2bd28d9078ea148acf05fa2ab207dc2371bf101ce03983dd00e616b42d786130c2201a401182850bfe039c03e80fb05aa0dec52e85b30aba078c2098753041a) (ReplayFast.packedGroup 6 0xfc0a98ccf0c3a187c06f8478807f0aac1eb82a905124cac14585af0b5a184c30880230bfe05bc8fe886f028a09fc4a1880f011e232c2b38c9d0cfa197c300851b090e4aec4548efd082a32dc1b592b1031a02ec01f886317ad0aae1548289051616bc2d686130c22008c2ff81dd03c2057c103827f101e159c64e8601090e4aec1b588a9196d0aa6107828318ea0ddc30986110012008c2ff85ad0b5e0aa40fe8be9244a457ca36814914ba198c1558b0102262744136801f063e04ec4a488e527d6147c202884b14aa33148668eed20ee3a044158fc097d30aa45f48cd995360c045434aa3817602cc33e42a998ea083c55182a924492a8e309890528be2fa40048cd90a3e030c4258aa299b32fa42098cdb01f5334e0a98ccf8c3a4c2a5f4c5ff196e334c2d78c7506ee184c308800917ba333c66b911b08522fa266bceb917d333145f44ccf8c26334c004945f01863ae46674cb78d3a32a20f8c1f1196d335634c94cd0cbd334e2098ccf99b601e21bcc37926ae2d4a665cf1f08563c92660c009166532fe56880a116191a9e97490210d4e406265eca1512d211b45064cbb8b6e324a65cc4391ca529268d38a49193931364c180a113192e364248d6495a711b45c6403f9ff6406c789803f1f8d1da63b494e094ef2b6c569846d13090f3e2248c4d12760ce2196d50925ce29da179c257127223dc19682f283e307c4a4583ce996f40847d690011c6e20ac75d4cb5804624843709330879f380c1e785b7191532c6701864301f532b6701944b085603ee8ce80fa99573c448094c499c0601e4a25842b00823122654ce0300f2512c21581f099430f3c0f8948b17d131267018079289615d462491b0898313041694c999ffa09147134c978c3a02fa649c57726ce0862648c605091926ce30094ae923326cc48c427b882609ec75c81bd085109ee20a827b1d71105620a8fff1fea3fda0f8ce0300f207c429f4c8b9ec608e47034c87803630d2642c2c923852a8e56f8301154531fe20b828698f706f40614c778e1e468a63ac20f0e1e0e52638c5ef0012524c9854c6f837600543ef4c6d87a61122635c225051131a61c783270789319e2b389f30b7d319634886f298b7316c6e34c61875a2a2a62fc25904fd316e1228eb68d8f17ec36380e3259917ce18e85f295db2c2c576899098b31184070929c879f380ca2583cf00f1315e0dd80c298ab160490c4c4b8bf6038c13f48e984de312c14483c104ba23a412d4c518aea456a44ec0911139313e28c84450185276e12b89da989709bca374599878a16643334c358032062c3f64c31994609bc6ce4c2585120a4c06b827e982f082c1494c13822e0ad2607c08f01892ffe048844495db11b45764bfba01609147164bf7a4ee0a4a5f6c08f17d709cc9f44be9a5ca38da5f3c7ed25392f6e0d387ec85170ddc1454bd39c621a8c71a4bcf8e1e318a552c117056510c62188aa51fed267e23a8471133d2f363a5845a911f336c4f34255866a0cdc12a888e965f2cbc1a08b6897974cac148428b86fa0a2614582889447288c5634a45a3aa117a342c01504aa00ac3428a448f7f40cc3df8ec0964713c42728a249097212c67a8b22976311d460749b3976211cc23289b2976353744dd4b239d9a41d42198ec8932b2c8c4ca49db86ea0fc243cc9b510f22ec244dc89b13b627ec2378c1293b711ac23b89da9793244c2d48a58827f04fc52b4bc788ce2fe25a8c47108ce2d425e2cac5109a2bca5d0d0af1f6a425c8788fd6973b536430a4b3385124a7c1494a21966628841a28b4a851700241454b99822e1b025b8cb7104fd2c965928218970732bc22f4b719d86500a518ca3103f10216042844896db0f2c1fd856696cf11b45614a7383ce29ca0dcc1b9035e07e25b1c1b5035607e2481c6e911c9226e4ff8c4308da305a420c46515d5045e08b889a8f1f11142308c2e8f0f1e1c3c784a7108124064808903084e10e47944b538b7e1022440cd1d0aba532a0f6c88103d92d3ea0086250237046c08b8bc5055d2c662df840e8f831f0444647538e1a1d4a2e1c5fd0c0116fe2df85c29393272458c4b4996b203b459b448f8996123a4e4d191139211b45e74b3f967e2d242358b46969b3fdc80792b91e1d2d0e5b3846516a52cf65a68b5908d62d6a4cecb49133a11dc5a34b2580822c9249cc37b12712cb681a8edb032e3d22594d32b11b12c9e28881ca906b15542a6855d1069199633292a08baf329c99585d692a70b4c4a982ce964b00e401e8e8a9633271c5e6846f17d5076656e81d915b5299e65794b7194d1f068a587c0921b1124486844e83e7155c0f94a4f936a03b44ef4979949e25e42368a6695fb1d2c2304ae38dc611824c4caf3131211b45714af194062a741a18a8894e7077c0e143b58ad60ed2415c43914e51eee00a87ba8c3f081c30f47cf8a0220aa01fc03f0f9d21862bb8cc68d27140443043e98e060fa2153c693054d1bde37f86f68be707fc8c544638be6118a41fc149107d2b5e380921a957f11bc93d4aad8c5a2ffa249c4cb087a153420780210a9e124a20bc21b082d2a0e2cf83c494eb07ec6254a738b6e44ca522c18129011cb69df872c8eeb00543ba4919936224645d04a2995b626145608ad308da02824e5c50514d5270e3c0882b14ad255e56f8adb130a2b5c569820308da)) (q (ReplayFast.packedGroup 6 0x4d428f489b958a444c579485f89363fe238bc89b0c761c5a273c4e71455214616292548fa317c480a469b87a21172273c85f10a2139c5b2419d96624e243e8400b833a002c5218a6b09e629822cdc22f0b361a6c54149cf939e277c2348bf8939f119423989ce8a1713fc2858a248a0b2d045ac8b690a0a2d1a5a0cb5d168213ec5a54b5d89f213fc5ae4cb19bbe32b61228f229953536c1694c7d945a11cc4d74bfb97f609041218e6e988709041218e7c915f09fc457881487970f2c57e4c3f812a2bf2613c3e50b4200b2605ce6d048a42da600c4e709fe309a276c4f909da141461f49118f2e0482349d2a3122115262118548833b1a4c0ce43b588660ed2581c34f23ad1d4e1bb87528b830d4463e427d8b8209f245bc217116d25660b18c008f730e6c3dc42098412302a488d36912b1152624c85488f6f01243db4805812220122e6c4350b99243e1bb8910915322a46214857a53605ba0e8d34503a228523acc5db0bba1d6227bcb0d160613dc50a47178e2e215c4874ca187fa326e1e689d492f3140c579496fa15a07de9cb81f7131911be4bc846f08ee25e44b7846e90af11dc42b4c8b9b9e091476e4c67953a280c2818a96965b2fac1e2419b83362cb262fd0dd2001313e66d8ff698932414149474b8e960f9258fd33f163d2e0e64a80c325b20ad223acb83189507660ec847508e611c44c74bb5976a02846154c47901e091477a4c4395222a2c54b9407140529569e28a8a84fb09f46be428f84f20a3a4d0c9a114aa2d62179c2f3169111d64c6847516112c1e5448a93151a2a4454a8b07150d2fa62ab8663278521d603d887497b738748344bd784064e8a572cae5237d2f4671b8e27093a38ba5d8c3030602268a0ced3f5033926be9399413135e0cfc4be4b61894e42fa2fbc3cb0bee116a277c4ef094e12647a3474b8e524bca070c45f0b4203820cfc74b2211066e0cd819e96b7425c7da90bb0b723d22277cf4f216a126c85d44e989d213ba5aac11d005527fe0f484610f790c8e1728323078927c65aa847108e627fa4eac7f908c10ff601587f907f913d66438230833b2fbc27a8c3e8337066c0ce8e8e8fbb19740a184b90fba0eaa154c2a9005523ee10587ba89df277c4fd84ef13e123e647d88f909fa1424622493fa2e2163449f813a93931c445ee4507991e249c28f42ad82ca0b4209fc2e10559031e0638507027d038622e845b01c24052477c9c911de27525abc1e903c2070a50ec21b045a02b45ed917093af0b8c172832f0aca07e22acce8504723e820d1c559034628724eacbb113aa119c4eb4b5593f611d46214b2b8dee1bec3828c468ff303743fc4b17822e115a4b7c46b12dd1a0e341830e91472d5458b8b5b11462caa5a2c51f191e059446f46318dba18c20d9c1b3035207e259bcf890472393a451c6ff11452cbe2bd938504310e661cc839f20c10cbe0fc832f15492c1e27684aa960318148f34ae5a71a394424c8e5894ab2d5c2738b40934326845a284e5168d04fe063813f14a9297e5978b38949b532479046098b521822283ca5509da141c5304a31a15e42ec24e9062945721445b449db9a1e24f24cfcce9133d270e4e18c9a93a3396411c8f90934313e42768b60933f08bc49e8aad082d11be4bc897708de293208dc11b0561267699587291895255e4ce899f134125265778ac306822ad2483c21b015a06dc0d687ed120d242e38d91e8920f06dc0d6871491cb297c2e847d7845e105c34787d69133152c2aa8557160227123ebc21b015a08bc116893d082e006400d87d6912746f472b843b1b95203e83d92351ea6127479847d18d2213823b3cac101422b6a34cc90712163b1c767452391260c0c17e8a2a890f26340518a14880b1e04a788bee85ff0a2c46d402d805a314a179ca9b166e0bfc59542ab8d0e1afa154c67d00d909ee1b382bd0d3107c633e91e88203226456940df81261d9a01fc01321f500b615486130c22008c2ff85af07ae0a24145803f244a457c0a486630dc223dc2d980df28da044c1558b0105e6276c13f802d026607a419c836b0d3a32a46568cb081bf002401185af007e457c47b86e10fa248941eb82a905120a2c309861103ba0784103827f0b8e138406f81fd15ca27846278bd11652245466b40df87ae00fc0a481e100da008c2d7915f11ee1844154828918be148c015815f009e0f5c01f814903c201b400480230b5e457c47b861105520a2462f8523005600b43e881dd0dc209fc2e384e1040e16cc2ff80c3189e104c34e8cb1189100fe14582a905120f5c30986110012008c2ff803f01be04040a982ab115207f413d840503e2203c1388b06880b002408082a9004618441eb82890516037c0a982ab115209ec30981fd007e4cac2d785ad0b4617fc7018957194213242d985b70e46319c645893b090e0982155c85b025e04dc0368a3104fd040606f803f07ae0aa4144828b0b5e16b43098611004605bc437814504fe250c594880f0ace180408088a9009e3bf433e809b09922d02080c28b0c22184c2d785ad00460aa4144886f04fe203c2b3851b0201037e1548289051616bc2d686130c22008c0f0815f04fe203c2b386010c0a037c4548efd1521037e3088613051616bc2d6802305520a240f0827f101e159c28d860102be0b3a01fc28b05520a2400480230556) (ReplayFast.packedGroup 6 0x2a6c5488a9714062a6454385a9103d11ae1f282fb01f208340048289093611ac255847b22160caa235c3e50c9e2cc432c830905761ca44ce827f27ce1b8c9ed8335082628bc447846b129111ee144828b041a12ac885847b24522952255c30f0e52033a24dc3e5041a3e0c39482e12216193c9148b4a88f70b84312827f065e47c20f6c28b01ae03e410681d102e618cc376800d002a059417d80091a6e012c9c78ad90b0634040f68309061a0a2423d849b095613bc5988659114a4d12277ccc924522af4a11853117765154a0f44ab9bfe09dc94a89c9199248a455e9423014e12aa24dd2f304ee2e844e48cc92452508c0508a27146911ee00a800912463e0c6588c0d043611ec24d852f030608a4452447b9c82091481f41ed802a00243278897199248a434391b914aa248c59e889f164630320e8c00d02ca0bec0e883e503da0c2418682d10e5212440678e0107eb290c48941ed87ca0efc17d800903da0c2c3948a9b25e63e7c5498a87152e2a6430187dc86f7348c53841ed85f607b4195c4e314a507b6362847a83a3056410680d70516187407c86ed001a00540b28d3707a2012c56c83ed128e0edc0e88309061a0b441448491022e2ab401584d927fa08a461a8277054e258a0e8c6c5001207441408c6713b501a60048923167a32c40348c0c83a31b141458015041a00241448711061e1d0448181d104ee08940f68c23110630320e8d3fd123d00360ac816505f6035c07c809f041a002419e838b001a0dec88588690c3a2d440c2836102e2003c00980b703121154195400d8716035c07c820d05162d441878265133a0b1415b8387001a0f942c2924904fe033c37486e30bf22994318400d96a209941c380d701f20a2c376838b061e0adc162833d02b2059417d820d0012039c69b83d100960fb44a38413102e086c0e881830dba0fd4277852f0ac600342dc85bd00ae2c522dcd1bb1bd900360068e828ac7191442284a709323d52297c52f146a1c1c6af879d105e274c2d4813d0cf2196c5be400da122015c00644ef8ac616e430b908d00ae39f21facb5b16b213bc5b441d18436099418782b7058a267419e82fb01ce01440e883f50c2e19142bb8b651f163a142538dec8c8b0024301852f1612285c91e8acc8a5f30a45d98c1d16fe14bc8a383828c2f039c2dc8e7d0b7b15dc7c545b9848a37ac7078e810b72398a1fac0510ac600344228617094e09146f7400d9f8642447f090a91d063d741cd81090b7a021c2288031001a1f141fa46178036083400485711792211434e8355186a1a3430b8645104244041228e671c264dc472e4845848a3a1a2b1ce7f048a43220e8c2c5067a0bec1068b5b16ce158c0e8889a8ac7006c34e8355186a12ec44285630ae22d847dd884521392d862538b6096d349442d48bb496cf39c412290bc96c309146f34817819e4ff440b4ad99a6e1a6a491d037048a38fa2b1cb611e9511562b18ad9018d0cae22a8bbd10c9035e106919f02060354491832b27e248ac1ee80d701a64634687800917ce3604a25895516ce138c00489da96cf113c0544b6580124a52518ca3115a9248e106810301ae0cac443832b041a040c06b80d501a64fc4915918d1a1e013445b8c530cea152c106893d0cea15544914b4b94aa2a4454b8a03247a2a2a2d3cffb04c63c4a056c21b015a51b48fe85a6956f0c44525477198861dc2478c4d7081d221655b8884819f002448280cf1849225e2a588968d2f0afc34b455fa8da47f408d855e8d1b1a3499748a9a8da22a2442caf322d62b120c2c265070e0612195c20d110a0c344204097812e045c19588f083a329940e84a718b821462442c88516960a041068009233e138c4edca8f1536280c54c8a71152e16a46d4488593b62d2c1c5864f07261b0c31086510b0622124edcb4b05020c2c145820d13b62d2c1c58165041a467c00486c516ca02a422783dd18ce37fa5b2c19b14052d2e1068840925709dc4954b47812e0cac6818aa496432f0c51c4a8f951e2a5c2358a98944f028451b491fa79a2c821ddcacb07762c32285c91f0a16289a48fcb4b123e2d1a5aec2371f1927961328386910b212c2278a8c87d7133c1f54185830a0c3a3e5c55d0b31134e791902b20963f2c81f810d0f9510de21b8ecb1dde10d4774443789a641e421b90c889a710ec21c9072864301b440b411d823a134a0c2c361064a06040c2832113ca4b02269c09909a62212498c90312612d461c5828896871bc45a181c703d605e4552830905692d0e15b81ab10d20aba513ca270a022da259fcb3f16a22d0a4a3c28b128d194e2db865296b342fc85891c71e95210608180d7051111565678a19161e2b7c22a8b0a81533b5c054884116112c568499089238e3ce227bd34509ed197632e940895931e34a2d453b8df614ea4d8c9b101da271a432c86515962c5450a4ab188563752550ca15161a0d0c55c40898112395a535cedf1e9a065c81c4a5b9cae39342138dca8c7f2c3431f89928a0b141452d49ef818606dc45d44ab958e2a8456484ab156127064f7846d180d2446011802b122202f23a3d26710722702279cc2d09e6308226dc74709b5294e54580ed152d25f65298a6b08da25f25a0c179038d2a0e5b38aca94c326044c6898313261ab44c84a43958a283c579953115f128ae04580e4944b))) (q (q (ReplayFast.packedGroup 6 0x3274a5783310312060412a813d08aa02dc05491d120c642bc6288f48815b083406b800b234e03e43768b47011e2fac058805902b20bec006949f00120f940f98d9905120c6c056830f02324bc464e93fd0db21b84465865f0d0a1afc28c80b70e822e5c2824059a34e239c4b3910b0aaa157408c866700b102c606b800b011e2fac07c91a70dda0564006949f042a002469b804b07ba0fb406283b701620c6c9fe8183005606047c192f31bfe508c43f929481630bec04791a7042a03e4106800901ce0cf426888e712ce4c7c16288ff04de442c2aa855d0d7a4ff447981190dea4bcc7cf8dff016215dc06385b9162a015c7c540c7847609148dd8dd8816328d44e9852f07061e7441782390476396c73286771cee163c2a44059a34e023c47f80b1153e0b7a006c0d7001603e4106800d02de051c0c283d704de314a006c0d70016023c5f591a7001a0c2c140839317c60e5c3e5400d81ae002c0478beb01f2469c376949d02b20f4410683d7060a07448858289012e05cc00680590a9615542ab82d1193a192c0c4832b018e37fa0b9c17305a10036106910b0012469c16883790e222cc44ee8667001a16621bcc2d1234e0854a0b8649065611145b688ca86571abc35a859883a3083407c808f17d60c14a4e82fb234e2d1c18782f9269e0a24331811900b2104c19587410c9e07442694059811e4f6c9f380590d2a11d2195c32b25a90c168d3808f064a239c4b388ff23aa442c2aa855d22124f9c08c866700360b7a179c08f17d60a041c983970ac90b7e19286b323aa33240c54185811e2f8c6208b9a827b1ad4357856481630c9435992ee815b2d1c341400d86622922005c00b02ca054c06b8049001a0f7407c820d0012039c056837706fe0a044878959021e18740f98d991b02033c48284130b2a0f5c8f3856712aa009402893fd23ba0b541e084f5284202c409e82bd19b6168c00480e71f164b4c72b8e3915424a543528a1b16225244577413d804a104c66d800901ce3e2c71392d31cae1674705877b0ef244c43c5929510c218ec18240b199b63e2c72740ad801a033c005815301ae01241068947041a035c07c800d0016059405683d702a602c409e848312aa31ac9fe413d801a002c10680d701f20f740b280ad016200941eb800901ce0a240f98d812656479c4aa8051027a078c94a8f8b17a104f620981e3189d02b614586de8017035c00683dd01f204f4005820d28da05bc0a39485050205142d1800903e6033c056939105a502b6106936902320834a368e010012228c54d400b827a035c00683dd07ae033c8fe820d28da0024005801505a6256c05684e30a3e145c17991d905be295436d894d293e2cfa056c6c50e82142c52682f2801708340b78147028a4da4a3680f9001207cc6cc8d81290a0a2408c855f0982256c62583670a3e1f243c3800b090a10a4056413d81ae00342d180f9041a00240ac83dd07ae0a2c0f986ed0232033c09e830d06160a048ee8a9b1c02228a067c00903e615fc978864b2432033a09ec289265604f410680f9051600240f981190c3a360417d80e7030a0c24168811710aa0de427185170a3202dc067802b243201442b483bb1f163bd21ddc009252a2f121bcc6c50f0e0fd20c2c20d01f20a2c08c82fb06561e1c548413d841a03e4145800903e604646c0838b16a24cac0c28309058a27cc09e921506f21acc5374379867a002417d8787252a226a09ec2c516a24cac132838b067a05c417d809f0012309406788170db624cc5328a6f016e0de40638b5b0f0e28fc09e8bc714b106165a8838b001207cc17d80f925e206141b080b70312145c063878716910a9e7f68f81047a410a09ecb2b240a49fc66140ad97b228c2006c00d015a04f4140888683db008c0c1413d81ae0034056828b07ca03e4106813d0092054c30e810f18a601ae109806b005504f61f2820d28da05bc0a382890e522dc2056c00d01ae03e41068d37051604f414081ed072a178c36b80ad054e2564221838709b212440b982cc870f13dc3b842a785a60b2c2c18ca483db04f4140828b01ae03e456c8009071e07b42c185c30ca2241432541ed827a0e3c19e82810516035c07c8ad9001a027c1068009015a24141a681ed12b2236c221817117f61dc447c86f7252a08a427d94e7143508a65868509142907b6a36816f059e051458b85fd056902b6025890f015a314a09ec28b01ae012c1e88d37001a03e4106828904ca0e1c09e8173271e160c3d980b112b629b447187b7025e0b2416089eb27fa08a4153413d851209941c3828b01ae03e456c804b07a200341068009027a07b416982cd02a604bc4ac88db0c3a00ac22193fd04521b1413b82250e22146c55688ea83db0834004858d12b62cfc454413d851209941c3828b01ae03e456c804b07a234dc006809f041a002419e83bb02a61edc097895911b60af430e881700560edc2218171126208a409e827b03da2dcc595846a827b086c19e80090d0e1af437a8bfb252a04f4a738a191b0a28341e48a16827b2c2c5748aa915962c242ef813d0c061792235c4850a46539c5b943bb809647f44ad87b30a9619d462942a7914a062c91482a70c9507b61dd8b2b268a2192056c21300960834056895b122d07460048e01179100360ac80d7001a059400481d10c6607b4235830d0616) (ReplayFast.packedGroup 6 0x1ae1a18fe300ce09bc7d1826500d6388c1f08fcf1fca20247ec946b0ed901ae1a1806b1fc511e60af847886870d0c1228e228687019c1378fa304ea099469d8fe5098613bc1a18eae89df017c109804301fa05840aa8167118e24445aa81f88987090c7e44343901243fc405834280cf084c14480671c464a849b0854b0aaa0c2c4e244c196a20b3a033c067048a3f8a23cc00b19a5019e69d8597045e4a7400c806700c6130c75784c105120c1c167800b08f1130626084e6896312c466d44e780160a32260c4c31d5e4a7403180670036003c2d082131a76002426082891866082c4838b6317ce3f7c362817f1105130e9518e2300d7130c03584d384823f22261cfe504ca09bc7d191af1fb901ae2cb806a898318444ea44b188563f72255c5750856239224dc413083e44f40488fd286870ed47ee40ab81021dac39a913123a602ac1a18cc6890b010c8f7858b011615b2241c6d90e1e1a0a240c7ed290911ee36c951888e31ad4357853d0b6111ae01180130036325440e44618d1e4b3a22cc5550a9a4bf44564455902a0a32223d36523ea1a2435e4429805a0a4a210d37325a2331a199c34d0315046e4eb811a84db05d493640f381e6285210ec00b052503ce0058969043a03cc23b8a16843b002c4b4820304da286c29d87f30f0610841998a01140a08745088a1906024d2a199c333142e10a41418a08884328642108a09001625a4101826d143614ec3fd87a326d910860058969040609b450d853b0fea1cf41998a17041e1c3c185839505060cf450080cb01ea28445078a190cb618ec006921f048e21ca136c333142e002c4b4820310d610842148a09120a09b418582831402032c50c93a10fea1cf407a806f0a5245c444c8231289510a60508303143110865028a03120a282417e80a086670ccc50c800b12d2080c99387fb0f464db42148a088667286c50c800b12d216a4a3d863b141d03ce00480f3066632f21fac61b021223721f6ce730952379a079ca1907da002c65e8a15141a25a4066820308420fd407943ed8bde17ec8ab83ec87eb080c2109197019a1c042ec93a11b1e1fbc3e3845900ae4e843f987e1010600bc4368a11141e196c1fa80ab09021cca1fac4f907ea029c50444218e7a1fd49d04333942a111c1998421142e11dc1f6c00b12d10cce1f68a0b07f2284c1fd886b0772283c650801b07a20f74230949f265627fc6be896908ee285c25791a31432286c387867f14121fc4356833d0e820ccc5034447942a18d422d896908ee285c1e88421942a002465e85ef07da282c4358a0f0842138c272800d14262b2422344219432284432d8a150e02283c2f7800912d2080c50585370fe61fbc41787e5084212bc50d8d1b05f6115488494fb03c207bc06e83d902de4c2c224445587ce0fe4509867f0985108697b85a30b5a0f5c1f186790efa0bec118802c87eb002c107896904060fd450b870f0852286c210839505f60c2c502924d141d0fd600583f5143610a64828a028843280c4b48203067a0d3450386811da6283a1fac96909fe1bec1f682030a721fd440c85cb0c1228621f6c47108e6285c0048968879b1c0437d8b12879307141e243bb9f123a747c74397a63e2cb21bcccdb1ff50cc61448b5124ed0cae83390550846418a18dc4352a250c16a9c8f1885e743b407842f18c764ef49bb42df878a0b9439542ad857a1f0a10ac2150cfa098412f83750de10a0628981ca84ab0174072422985d208ba106c5130d89082636c8b8e83071c040c141c58b8a097a0c1c705161d040e51b8b2081ab1b3c9d940d38096234445a40cf952e2a2c5468859153902e63a88ace816b4ed4566407da70e2b42005c28b001501a62518f48801701a40048d81019e01f400580d3015e02e405a820d0fbe242c3bf89f501aa1eda067c07d0016034c05780b9016a01a4106800907ae05940ac8d8103e6366408180f9116a1bc44668b4302f205fc3cb89610b2a4ff4067806b05a20894583410380160714069c069001601f49f88d0f0a8a002c03e8d0f041a040c069892727e200246c08183121507460f992f080d301f403441c582b20b62035c289061608ba034c00b041a01a409a8133025a0714637806a838b0834011887c80d301a401181c480d30594034406b8f6e456439d40698016083400481d1016a02e407c806b0f6615342a785530b0604643ef8b63119a22d437883d10d8a2d0c0bf87d512c2099c168806909ce2cfc5d0406b87ca002c0e880f902b22d8c4668209079a02bc05a86ed02f201ac05c800901524bca0e8c00b041a040c0c18b56838b002c10681c4830b0bc433292ae83070e2c420418184822b920b9c42114b504f690e895c81af145c42540c78486090472a40c5813223c42b240b787d6106a005c07d001502c67878ff7093e401a056ca451339025ea458a9c801b08a427e84fb1435002e006815301ae002c8d380f9041a12c436f88e927fa05941eb805991d2314a006c00d01ae002c0478215001201643bf804b012e0a045f18d9907c9025e06b800b042a0164006895b0016002418d80d7011e2faca4f80a92895016606b800b234e03e4376805906160a0417988ed17c5016600580d7011e2fac006949f041a03e48d386ed01620164056910b012e05cc0ac800906364ff4144821507ca07cc6cc82ad13e6)) (q (ReplayFast.packedGroup 6 0x2a5c27e84e501e623d454a419f96da067a334c2070f7519962548dec8cc700f43c9441d8d2e0d9a18dc31b2136107485c4581a6560a2213ed32b299a09f22bac5ef2656316225ac43f293503de07b8f1b096a0f7479144b58b4632c407b83df1e3503de7928f1f0b023c8c07b8e890cd2198a07bc5811e463c9478f8603085612d46ef866500be15d444687ab226244ec07b8f06895715d425546659dee160411d8f228b0312d41f18dde896b32b401a806f1e4a15d46658f1f23621eac89885810bfe18443098241096a3c2c1e4913b1e0d0f261458ca304de006428283c883fb0a2c0fe45819e4a3c7c01a91b10f4e43fc2c08f2100de002c79284b5051a09941378f071b320f5c404882326563a246de8f1c8b033c9478f803523621eac8988ccb00de15d400584b5051a165c137917d1e0e019c3518cc68947128c03344058b021eca038c28b00e10c9e202828c83d70a2c137832705120e341c781eb18fd097e145825e884300e42bb842080c310f403046638ade538232cc5b70bc907d60fa8be688d32f844f484691805194e77c816d04723782322cc2f089518d613291ae8baf10ac71f45438a8616aa2e9d3cf095d16ee4b8896b12ea25ec4bb916712e508ae115902c8a3b18eca34449b8416070a038c8c7227900be46888b513dd001e075802f0e5e1ce403880071019124e65794b723a9119e18985d484a343dc128406980d23caa232c43d14cd109e22885b50f710e76318886286ef4f4c1bb436d8dfe16ea082c5570cf608ca069c6870d85011e02b84131dba10bc77480471dca018624987b30022004c4404047820a3a4c76e842f1dd2015c20980611de243cc0238dd30b0611f401e857707a2090475b87311d823404756836d01a60c442eb8ea880c30414749803d1dba10bc77485770826018425084bb10361d8c3b08745100e447c28e9458820b0f7c0b28dd304823ada069c5770ca5021e054800908c90016002821880af109c069841f00ae1064832405788ce034c20c8413271e012c6cd90bf07be449489183d10a9a015c7a581bd0935015e737908300ae00cc1ce881b0eb6174c7db8087020a1c4a2e9c81b0ec2201c6cd85d3206e44b48588c0f249e18f22e9c08f22a5130e16a823488cf034c20c8423216d0dfe084861b18f1034e84c841320b6109c21790a301a64e3c85585730c6a130c7a085d3031a40cc352804b007a08643b0875f0f2a44c41a5834906fe0c441e8846713e217fc2e78dbb0b6e3eca31ec1b70231119e00493ff1292119c58846378016030a31ac427085e428c209800b2235174e213842f2146034c209851e80c3530c03087d881a7002c20c905b085e428c9c7841301a6446c9e740d38096104c25780d2884f109c2198b80884f109c76e44f1873e33da0f5c1e903d511e6145847889a70a2c269426d89e209b218dc42b0635007600e85d28c6313e4600432f8dce0cba316c0631965185e02480bd03620a2c3d645fd840a002c5eb45f983d21e3a1bec37d173109ee13d836a8bcb15d4472437786ee31a22e9c00f19350cbe316832e8b970a2c667455b8ab62262155c015055517162b383ff0fcd07560ea90a484bf037c12f45c3809a43ba2dec40f187e1022202c21105110cce1ac8332801b03cc006897915f10c16103881c820b041408591e1216108a6019803d1bcd084e20289c281a70304a4988ee80cf16f46f8806704823c62033c0d31ebe16f46f8806704723c12069c5bd048a37c2033c3e31be2019c132826f1e123d3c7b085b7235e3a5c01980d3049e1db43d785c480cf3d841828597045e0b8403382d5253a006c114821307c637c466886110c2614ac7a780330aee08643ad87630eee1ebc14d91b11eae3cd42c08c64860b170c7a740d38b6e174c2cb82fb19a20c442e5827704ea179403383131e4e0c145b18413085e10ac0618f5b01a63cd22f2c2e11a1a364c00d84570c264862182c57719a23c9c1828b6306ce1a7494582188b9708bc170806706262d4479345c587ba3d3c8d88f348b8731547b081251e690f5600583d48b7b0f8c7af824302da3c622dcc0432935109e21390988b3b005c016419b833603ca2cac1cb01e515e6016828c8acb159462f901a8acb1594808849d1ff5159686e84991ff1158e0de86c488ab157c6318bcf0db611522afc293051217c413f45498d4e3fcc7f686a31fe10b0e43b82c316190db6756836d1dc91516103802300f601dc0aa81b9103914ee1388b5088cb29dc29d898d08ca261a29dc46908e62ba229cd3310a6f09c414445318a263252041c427227e020c9ba427d88b609f422e452fa50a1122268c24317a907ae0f381eb09a1084638682110729046e28d811a8a4700e467042a385462fa2285c00700a2094413282308a0b1b8436c8417045113fe63a828c89eb18dc31e914489df1c0c181946289a706f423c44c3801631ea258c1270606246224dc00b02be054c64b4343895215e2035c19701e5019e0358fe300ce08ec7b6406b80d60f8c711406b80ce08e47b6406786863f8c033826f1f4609d41328d3b00d63f942bb849b1c460f842778fdd1f9e3abc255c7691011126e1a18fe31fca126c62a84b11f9d126e03383431fc63f94019826f1f4616dc2ff8fdd09560f747e7406b80d6134c711406b80d63abc1a18fe31fca0f847e7849b19b5) (q (ReplayFast.packedGroup 6 0x15dc0408039043246ac9468c9303ca1d6c3b1875f01961be487f82690e6e02ac8e993730d0206640c9818f0d56210c39f81db00a603d21b7c37306de0dc45b5457b8dd605fc2cd456d937a0bf44d445499d1e3cac21c8f4c829f053c334453198e644ea244d13b0bea2022092cf0f024a3c341ee812509123c32092c1251e2d12f6215865889130f7c6ee82451e290c7e105881e82970c7c64e808f12ca15740e382b324121ccc009814b0dbe20c216fc2df0a3d08be11786eb247e17a2230c3dd0059116635786b5078909ae368826a87fb2e7c1fe44178cda32021fed41d203d011602280fd0b1647bc1d3c08b0ad90e5e09a8b030ab500162bd8619294212f441088270fa61d94002848886572c248b58acc85e70bcc9d0432388ae0b4218dc0230d920e9a17bc02307f903a60748ac6817f012405f42ef806650fa16fc7270a310ac62a48a9c851f39cc3518e7084ff0c6c19542798f2e1b72031c15302be187401184790c2e018c38d425b8f8e193a12cc6c70519034e00582590d76034c425844f057e2a3212cc625057e4b5a069c0d306a20a4c01080d3007e30cc1a886b70d622ccc31282bf05620c7c10b857f0c2214ac19182ed120634dc2ce40d38c4a0afc010803f0565017620b82308043189410b805d06ba1ac41af86b70d760d5c88a8a4b05660abc010801b0296096c069871504b221ac16f82ed04fe51fc13c427f93162eba13cc4590821096e02e862506be0d5c15982af0036008435b86b106ba096c57d82e505be0e5c2af825984f20964147425b8c4a01741af8357055e0acc0a5835d04b621ac34382f684b701741ab862506be0acc01082af0296034c38a81c7192a1aec10b89030b0611120e3c27104b5034e02e8357149618941af86bb0566004c00d821706090176312805d0c92034c15981791496081c46f8531038d09662f780e481a705f496c805d0c921534103924f10d22d3a02ec05d16362d5c53986f10c4a2204385805d01a6194410b86c90d5e0f146808b1b05420bbc15a893924ee2d5c289828904fe096423090f3005601dc016446194e601eca0642ef8026006c33442a185da167c119801b08ad034e2308a4b0395017631288810e16017423080d326f20aec43e40d380ba22043858461149647dc312821725aa034c441865105761a1417b405d8c4a085c44086c90e161abc0db91231a0219441e2880d05de0a8417687510c3a00b402e8043005520360db81ad0a261c2c406802d008636ec5c1488384161c346808394910334045fb44558016115243fc00b189121f609a820706be4b548fb88cf262647e430e87a700861cb402f82f68b4b042c2d2487795be2b040538ada90db52cc88241dba966076a36ad4b30da9200ea59880290d71adc35883c490cb4f1c54646e78dce08ca304c4770c111e26a36814900861e22431c1490cf1158e0dd856290b3002c4c645558afe18042b34487890e2b6a05fc0bf02a2057430e43bb883e336a197c1bb08f10bd6370832f05e90dde3dd83ba84bb09741bb86970aaa1574a3c4851a23a2a6233dc8510d6e19ea42ace351c5a10cc6e3484599820872420d45b22a1207e0be834f038d13be10084ee8b4b00f42d2481d84024d420a7c0230266053c33c481787ae0f742ba83e30059203637386ec8fdb4cb461547df92e2291c2368a568fbb17f490f47d993122f123eaca8313051f2e0e887c78e1607f20a0c14101e51f1606f931e8f871ee47b844d189a22f523ddc7bb085a10e47ca47bb9d4610ac74f44d189a22d723dcc23704863e4a3dbd13d011b022c04686f285174b5492f845b0ea61caa017c28b005d18f6145863c8f5b0a2c46247a78516304a2a2c28b0a891e4e14588c6890b0a2c24240df8516037a238c28b08e112061458480872f0a2c1cb42df85160b7a08dc28b02351e3e1458b468f170a2c495432385160c8a3c4c28b13dd0a1e14582868b370a2c2cd477f85162c020d9c28b03651dee145893e8ef30a2c58b476b851632423b4c28b13651d4614588cc8e770a2c45d4739851631fa2ccc28b0b311cd614589428e670a2c552472f8516321a395c28b1631045e145811683730a2c0dc471585162d8a2dfc28b0b7d1c461458b528e0f0a2c5ee47018516277237bc28b17bd0b6614582d88d670a2c35946f385162302376c28b125d1bae145893c8dcf0a2c3f646df851622d2000c28b00011b7614587148d5b0a2c37946a785161bb234bc28b0dd5115e14584568d2b0a2c36e462f851618ba30ec28b0c39181614586048c030a2c300458d851616322b6c28b0ad914f6145853c8a570a2c295451b8516146a0e6c28b0399043e145810e878b0a2c1e241f9851607e2307c27727f110a61458908854b0a2c49641198516046210ac3d108890166005808f0c9e4b143279383193a002c02c821519520d34047932127da1fac21442158016023c02c932127da193c9c18c9d166215fc10a834d11d210a210ac00b011e4c840058c3305960a7c1198c5280b301643279383193a023c05d821506a60a9416540598c9e0a2c005808f018201ec3078beb00b226cc309857f0e220e3c65445038a0607fc6a8918921c5128e25284a28d0f09dc1444685844e0a2203ec0f30f1201f233fcdd704723a9233dc28b12be1ac442846478c8e19242b346798516081c45c46759522) (ReplayFast.packedGroup 6 0x14245848d510fe61fd43f0882f0e7a2c3c32d863b27660fdc90f81d7048e03d21fbcaff15ea2c246b98b050df61424005898f03f6196c31d921f097212dc3aa85a3077e11f455d93570cbe10f41fc8aeb25c630221cbca9906b20a1c079419f833e2bf2158c90515310abe27d84e516224a3c5824287917e2a642f9834d157502d65668a99286a02d4079828703122c1427580a7161d0a1e9b182fd155509e6588851f191e2c3c03a820301ce082c54c830d06b2237c3c48aab060249320f2c1e515b909ce1398a8c84c3336c83342138f0212fc109423f8e5e01720ddc07525f506ce37d81d5264905761ee85af0b5a124400580230c22184c28d828513e616fc1e3831b08b61e9c157862d1b0638040ae8131088a00fc4258a2882bb138ca1b4151801605740a885ca83530aac0e088ac834f008c13c419986121cb209ac8930269063e04583e4826b374465c8e7e82673e1c724823f209504b621183f680eb04b4099815302ca01d4378837505120d3c0cc4075826a04b40a98165034e04cc103818f03f20dd40d98363050e06a40dd81bf0d2e0634130864f012e2a447d690211eee406c75d852d00ea13ec2104261826a04b40a98165034e04cc103818f03f20dd40d98363050e33640d4d31922bd069e0a98207025a04cc0c781f906ea05942b7418f82ca04cc1038023034e1e5c0c78199072a1b640d4822522bd06a60d98135034e193c0b281a919b20ac20c7c17f034e06a40d98165026a36fc630818f1fd906ce0b28153026a04b409982070016008c93b828905260dd430f85f1038e1c2c0fc81b30032069c0bf86c5088e4b543e582610abe017c33a8770850f069c0dd81bf026a081c50e8397050d15be0cc82888a97081410189bc8a8f15744f985be89b317c440a43cb8b9a151c38f410f813e043a017c443005d0bde2f782f680c7002c03142a18db20a82062c5bf01890d5e2a583ca838f0d5c26c40938126071a177c04105dd13460f484d0803b006c00e42e380120b8a2b6c0230b89035e20980d68ac715bc38e419da96206720c2c14903090f2e2ab83ca89a307743c743fd87fa158c25484d08ad33bf4121880e81c30fe40704563824a090c11b8f00820b193c082864a845f1f5c117443783ca2642139c1e512fd011e7778047086d098613982610d160f12108c70d18c6084406144d9a5ba0024010878487870f745fd40d981b20f741ef8bfa81b300241ee83df175e516c2b185d90db617b42f785f1024e0364629821b00ba182c1e1800f00364f0c87987b30a9e1d1c8c78799092213642e99381067a12c4173891889b3323426c88670ee1158e1ee86150e1e0f442c080868ac3026ca51419b8396066a2a9c3e308c113fe2c18d0089b703f406144bf8f9e272c4e144b58d621adc376878b00b90a162d6828488eb18442aa43f5808200e476243c38be217b42f788c327e50e8600485a30962506c093439f885638b21cece350012389c0168e2d073a381c21585ff008232ea1cec7fd293a328c7158e29186615846e3437fa53a15f204cd35b013207e21b9c9cf11790b8e2f885ef273d0b6625d939883632b340048982834b02ec0274097812e2a420ccc00b09fd043e09184e30332165200ac01523fe023c0d281b1116e00ac1d08271021d0b0e654864e856b40dc1218fea84d30fec5e642679c8e38e42eb86b884c7072c6e180f283df01dc03d889083cb028c07941e188ea09bc4ce41db801602aa0dbc6910ed50536131885e823733f48f440ff8866011a06cc997132902a626c8cff0a49022e02590f307ba18dc06c80f902da022c01780a923ee498c2b1854b13ee03fa054c0a90096002c6dd863702361cea07fc0ff25e5046e0f0820b0abd03fe6ff88471f3e0e742178bee8153002c07c80d90c6e012c879869f0152152c31680ff03620b4442e8c8281ff07e425f81a51b260b4207cc0d90c6e012c0ac81da81b318dc02580d907be43cca0580a881b318dc02581bb036a076c0f7869f07be43cc2a6854f0aa602a41a982cf193a045c15a814d01b207bc1ac82cf05d6157a054c02f01160f741e8869f0a9a45d405489a1181502a6054800904ce2cfa054c95729f6021a017c08b0a2e022c891854d22ea012c87983dd07a2070401785150dde4f3c22d80a8815f39a42288e5e805f012c017804b011643cc89291230a9a002c6dd81c1037a08a40d681b7031a45d42b487510c7a1a6c28a869d23b203e439980ff023602bc0f2411b90ca427207fc8651e7902be25088652129022e005808b009602bc017c1ef005d03065f9847717dd02be060808b0c6e07040de804b21e644940db8dbb1a461d4407c863d0a220f7434d8c8928b623bc05740f985a60b4408b82e3056902bea2d8733015d0306060808b224615341e88091081a47245e540c18156022c89286370c7a07040258dbb1a4614440db81bd21e60f7434d8c890dae1b8ca2d88ef01820b441e187a681830e546dd811b015f214481c8fdb1f723d34860837f2135022e13483dd00960f4434f854f0aa602bc05580c110ba308c94c808b28b6305c08c40af82fe03e407f80af023233fc57184da84d3012ca1580c327b634dc07c80ff09be308c315811883cb1c941fa8fd483b70b640da873a832700f467d418f858621ec579410b976215b2055c04b0969014e085839f0b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x6b40e38021037a18440a787cb0b9250f404986a68517021c06e83eb05160c9c06e826d0b5a002c0cd83e307ba030c8b9824104723ae41bb862d0d4d0c9e06e826d0b5a008c28883f685170374136819b07c60f7428a8409232a102c0e691730032090411c8eb911a60dda06ec0dd03ae16b41fc80dd80160374011878d07ba066c42592f50b5a030c1af92fd029d0376005819b07ba15fc145870d22fa164406e884b0b2609fc3a980910e550a2e005819b07ae0f746cc884b05224cac477918504fd09368728e708337066c1eb8327049a002c14584b12656205c148428b88460c9c00584210516066a126c00b0842108c193819b049a0a2e06e8817010d0376386802307ae15fc8be859111de164c1ab886b01ba0a2a126c023064e108c0cd83d70afe18cc1d0917d0b2236640f988ef0b2609321d0c3e307ba168c40b802d024e2464a6b83a128d2097c2fe89c68843108c193819b0c66168c271826d0d76205c0048c75024e12c4210442383ae16b41fcc02307ef4e0c0a7432787ee075c1fb917d0b2607cc6cc857f0b22008c0cd83d700160c9a1fbc19b07ae18cc1fb84e300120bec2d183f9024e0004210c9b128d224621fcd32b02b90fde30885ad0046184c2aa92fd058a15fc383839da5aa0732193c8ef049b4cac148845b0ea616f20cdc3d703364cac2bf8023049a0c9c8be85911b3207cc2c985f7293e16f4148875303ad0c9e193881686cb178437f860c8337336c0cd83e307ba0d561208e4e83370f741268c4f00460c9c0b2826d0cf60f740cd8cdb1e564154831819320490c9e0b283e30bfe184430985ad0aaa16cc1148c92849b0f74130419b9b3209b40b2867b230a066a02ac05507ba0e74108c02d29ae097a02ac1f3295e0f74136824d0afe48646fa917d0b260f5c7148e270b2238b471a886b064e099402a8211043901566e3826300aa12ac58d8e2b0926381a126c24d089d0b6e55b8e14849b0b6c220824c85b711141368611073a184c2898768849b38c4713824d092e129471792df024909367138413049902268bf82db01110c8e191830e855b453c10c42ab86aa1e12154c50125d90a3e005888a84bf01d48f4422d858a21ac1b2421580ea19a20fec0750559069e03a85c282a301d40a8417b848a42620aec0010511053e3098474826701dc03d814e82430a3c736406d84ea21a4373402f828a0482000c2830e1e0c34185800b02da000409980c310ba325403a822d011600bc30881fd00d904ce099802f0b5a0e2c3878611061a07f42d782ab00022d144258a8c82670f74017c00102da0a0c387830b18ee516c2f4808725e500060b682830e1e0c34185820f001600bc0008151186604cc63b945b0dee4fb40ac861c8267002c619822d0c2207f41ee800b007e01b639a81a680030594017841302da0a0c1c5870f061a0c2c10785ff000201b4a2d861507ca17a42f5815904be04cc34e85d309fe4bcc7c18f9f0caa131c29f806b1016204487f800726de376a099c0f30c9e025c0338133032e19fa036c3dd07161844186870f03fa2354185828323ba0004017816d041e0bec227815911fa146404b815d19aa2bc4226400187ae1c3c1078c770c2a17ac1e88b9d003224ec000402f82da0a0c1c5870f0616083c03a802f09362d5c9298281267e05fc0bd857b00da0f441eb808480db01d401182a907720692017c07502da0a0c1c5870f061a0c2c107800b00462a8c30e80bb042a00bc30a83dd04b64774036850f0ed6069e7008a9080db01d401181bb119e05e4154402f8c2217bc30583e5034e00bc467806c842b1c3c1eb8c770c2a2e742f58001035a05fc617821487df025c7764017802e4f421dfcac506062bda1cbc02305090cae21f845a863f45ec3d0431d860630aa158c30317f90abe4f18303136902de05b884a850f0ae409d4279991e067428a426d8afe11c40eb426b8b4215d2123c7932641079603e8c050e81075e598917c8367090c1208dd282eb277c21289708277044c03a813a81eb372c5589172816b2c2405a8af50016263c57f820303b203d458893770fde1fec3f287a302ea03cc0eb8abb297a12cc5828acd0a1e0e5c0d941d782ea03cc57a800b131e080c57f80f516224ddc3f787e50fe61f8405a896f03b22c3c32d81e5160a143c366417595ea002c4c7820301ea2c449bb87fb0f4602d44b781d9117e05d46ac8b05159a0fe418e8abb050e52d207ac00b016a25bc0ec80f501e605d4582850d07f24c3c3468cc90c4621220bacaf5001602d44b7898f08da11cc1018b0f02ea2bfc23f84fd15ae196c8b388b30fe61fbc1df87e1231e1f9499584b7098a09b454081d7107a09aa07ac00b016a25bc0ec8aff15ea263c10182af251e139c582932b08fe0efc4598b0e816b002c14980b501e603d41ac8a9881eb2bfc57a80b501e62c24005898f161e196c9d087f30fde1f843f280f515ba06cc2878b0503ca144c58841e588fe13ec1f741b3961e2c2403a8af515fe0c7c0dd8abb02fe459c58240f595fe2c3c32d800b131e2c24101807515ea104c1588b1104f2346c8fb81bb03960bec8f4817b1b6502d657a800b131e2bfc0c680f515ba079458480b5048e2c4413c8d730366140c582833d10762aea07ac0f51622091e57a82b1016b2c240c68acd065602d4a0340f58016263c0fd8af515fe) (ReplayFast.packedGroup 6 0x202c1a491ad031a104c26d40a580360292022c01b014a01ac727804500a101ae035805580a201540a88ec480ab006c02a40a59d8a01563f491d280a30144727805500d709047fb40559e5601548328051037d015617d801b0b6e15dc2d1803120d2206c3ad87610ebe43fc3ca9131049e09945a890250d4a173c33183470bc20654083405182da3cac01e801b0b6e15dc7fb82190eb643fc8e982531d8a01fc029802300863cac01e8ff704321d6c3bb906900d6369c8308fcd023e00ac02f82371f11006e0288055003601ac248906080d741a48e38f2a803701ac7fb801b048208dc1218e4f1f12492c832401b80a2044c00d8ec5009201ac7fb8217048208dc7278f8900be056c175861d005501ae028801b1d8a01ac024828680d70154834805106223cac40d806b0eb61ddc102816d166d01ae350825a80ab014418880310c4a014c7fb82bb15f6279a029c03104864192028c3111f9a0c4c81280551e560424029803120ca014401e857704321d7c89887630e8a0e2c162836306c21a7435d818d10c22a5c83184f90255014e7e680551e5600f42bb82190ebe44c43b0880700363b14189902506320c442db8d6b20d2186c86890630382014c7fb838b06ce1a7443084130c6d014e17d82cf06c2014c1b4405580363b14189832f2049014e2bb82190eb61a741ad8055165e22543ac823c80370684834803120ca006c028c2431fed006e0d090690102027c18885771ad60bec028902506263f3415d8a4b22ee2d7c79590610026006c052806b00a623ec07380210826033a028d06900624194040838b00a20994404876d0e6e091472789e702c2183c02f82751e56234c3d68235035e08b2028d069058a020401c85b70aee088c795824b027e16847e6904f02120e6c10c875b21fe1c4c028850b096a1932125c03113cd08d601c809f20c6212c8954223a0d200c48328161037f091472741a18622088c79581a11f9a06fc15c931705c2058459b41bf83423f341118f2b0072027c18885b70aee35ac7fb821923561d6c3b0875f04ca44044039131109e418c0df9025062a1a942e785e1047a510411a9060847b19ac337867110d906fe08982bd05664c5c2ab862922be3fdc95083548343088c7958081007216dc2bb861b043246ac3ad876504ca1ddc0b28ff703420e64830875709e20b5c14d858700a2130c7c441a196ea40941118f2b007215dc10c875f2262213c83181bf01e604543b18737062e027c7fb823d034207ec291848f083508f601c857704321d7c898884f0ec61cdc8d5861b16ea027c2db87490e9a1d3c8c788191086092c34e823d0ba2104c9bd841a847b1784a0c90f519c208f441c424b8aee08643b0880700aa19043388364844715dc2db8039010246ac12d82650496409440d875f2262213c831875b2202027c1118fcd046b5344697905508360b62111c81b0eca1d8c3ad81230c660a5411184c11129088e3bb8109221a0b5430d87210eae088c0288587046a3e2212dd1c720c1092e40d875f22621d843ca85770d4a02940cb85cf0f9a0d2a102c2d505c2368c7e641d7813e075c227884b15c1075e58682fb09c621345688001016a46cc3f9882f05f60c2c5898aaf0b520eaa0e8cabf263646ca046c08d2641035606a8824836706cc62d41cda3ba15e20d6c1e703d20c820cdc41501223ae20bacb7905fa2eaa058c2af04f202c20a7c03d1975053663e8ab281bb0804102898c8127288c56740558aee092a018c00b012615fc1ee803107ae01549c4827d121a037422285130a1a00fca7240dd87ba00c4049800b004615fc02a938907ae09f4486808f0c46171c90082850b26037202ac3d707ba00c4049805504da1114227810384fa232a02ac5ad004601542ae814e80ab16b41ee803107c6002c01180930afe0a149008835088a4bc432581cd0a2623a48ff81ad08c100c61eb800b012615fc018826d22fa075c2c98445089e02440cd403187ae0f8c0058023012615fc31985a30b5a1844309814f04b61da43008269039a1a2ca5385c90cae100c0e8802d0c5a2414333876b107e12b40c58031089e0e7404f833d00aa040c2d3828b02ea05343ee89bd172228f42368534829b2edc0a68bb882eb48141818c3d18720536120847f1ce9040e0818175029a04920bac175060629a42728a6282eb0c0c903405580aa274c51a84ef02e901561df94368063184412d86130ed2024c00580230b5a053ca53868b0b92100c1f181d1005a18b40e686010cce20fc256818b0ed6241432b869d07ae15fc13485b30bfe104c31985a309c61104149805500621f62149c293063a2b2c3ee8ace863b4814158c30316150a4ea1187dd15790a2e14582930fba4814528833f17250a4e1818c1085172e945c58ba91756459c5d3427990f211b418e40b185622e8a018c125006232ac058853f0c8620440038eb083170bfc097818a83a318443098769004616b40a781cd0c02096c1f18165035b05ac88586668337008c06e878d0a5503762c88d99051a0a4c99587530821024e1eb802301ba024c0cd81ad0a3e145c35786b50996118c29e85550c8e17bc0e841ad81ba06b49c18b310046053c13641ad87ae0374049932b051249dc000826c83370f5c049932b2955024e06e828b04da03742bf82790336002c1ee841b01861abc35a853d0046)) (q (ReplayFast.packedGroup 6 0x8d610d8283044e42f45d785ff2016078c8af826f1f6e08b665d804100a5086e0ae822c808f089c85e8057044e42f400484e3087610d402380ab003505de385800902ee2ccc000870b253e08b20bbc70b0012008c018861102ee0a242e080010b5a16bc1ee878d11aa22b400d838d06b6086c66c825d14ba1724429805482ef00c4011817703531e348a84177812600c400481770826446c46a417781260a0c0bb851310ed05de34e80090bfe030c029844302ee2232068c0d1046a1c2c00482891666024c018809f0e1600240118acb131a03742d685af11aa2c2c0d4833d06060e1418f80f281a308d4141800100a6092c11680d12012086c46a422d845a2fea125c633006208b403f4235846a000411a824b00620a0c586805301a2403480786a51fd6402410dc055075200c400481c1223630cc209929d169a121401640d180a60ea41418a7f0e1e00241f18dfd1482086c135929d15d22a5c068947d07ce107c619844915b5092e38782270c2a000480587b90c1e2fea11ac289046a0ac45654235959608d4049809f0012263458686fd103a033457483d7265508d6049809f044e0024a2d90b7253e1bd45858acb131a0374181881d071203343d08ae90e7e117c07888530882510c81b80c304de4cc40ad4227801217fc2d18235050617c4049929f095e027c37a82270486092c565898d01ba0e24122928284972134127423d8362092c5684227847a168c11a8093013e17c4257822700121aa45898b0d13260914179423d8b4608d414185f1095e024c04f8009253e1bd411e424f83622b44122824b81e2080c87692bc847b0914121823d159626349418382847b17fc8b58acf03622b444398ac48473015402942358b4608d40ae8bfa846b168c116c2890e1e185430780010f8508ae01184df253230ca114c07508f1089e121900d02da4a42110c2491e99036e3b2914080ab036c02a820504462d9a06dccdb01b60ea402a91732302088411c87ba8443212c209809304d61414266852a81b701541028cdb0872029202ac3e300aa024c0ae4055840a036c02a83a91dd6090c75c40db99b6014a049c09307ba024c1f180310036081406d84391de609242a481650149036e14180930062036c46a82210e1616b400480230b5e22b42f886b30cae168c4c28ac109de2b7a110c69d23320fd400d85ff08260ec40bbc7ab226214fc130411f971a112206dc0db012600c48cc83f50036047c0bb8221076505de1028093006205dc30985f1095212741118f4d0efe42ca111c43919b505de2ff90c11ce620ac7dd411f81260f5c99580db0c2616bc2d680310be20a0c1378b2908c20bec08f876709c611244868bc5240235948ea8e010a36143c1f994b681b70f8c04940a199b6006a049c0a102da024a050c5ff040a02848068039042e006ca2785e50f8616dc1378fa88143024c2f884af175e0a0c0118c6103c601dc03d814903322f9406d867917ea01f415a409397f6024c13792f281270bec2f884af0506002410b80b9197e31343a592f3044a089c641811f09c602845e28acb0c76080c049411f9096113c3b340a185f602e40048c4d04024e4c3cd8813014232fca2d84e3178a18ec0bb811f15720a6419a42178752014a102c20507ae0f646454205842e00c41f18dcf04823acc0b28204842f014c1d483e502da3b741218eb2840b3b8402982491d1d07ce0a4800105061c3c49483c4838b038c62584d110d1046e03a811a837f3bd40758698836f524c6d94195a40a2eaa013c835004d060604c8410815f08ac07b40898c2614ac2d781b680b71acc0dc8518805302bc0c08025047608e410d816d0ca6380472a89d11cae0f5c2538e4b1ca6006c2c7805b005207cc2488cf31c3206fc7264029847208ec72a83d71c96163c1cd801b1cae18443098605092212346798e1909763934044861b0b6a11440144181815e086c0ca40af838a08ec11c821b0302081425182390436085c0b68e0103e602ba10bc6110c26128c11c821b02da380430280af87ae02bc2548def1bd6378c21587c108a233cc6f240af9cbe3a1c740842b0f8233cc0574181843606020e2c239038a2512102c16d0cca15620e2c16d07d906fe30d8426834308dc702419587fa0f8c03c4181824a12a41fe92e507c638da0bdc74102fa36fa0adc6e5161904fe0c08564821b043414e412b887a2b52084c62d0b19014e029801b02ca0422073c08f01cd047e85f82451ce504261ee816317f5014e00d83df00a5041e3c98d8a80a7014c00d8109001608a4979826f020e2d9c2bb8265023e086466f875b015643fc4118e60823f08a45b392f304de041c1328577043246ac3ad8c8b21fe02ac411817a82130f7400d407f97f600c403f41079f6e091470640538036015402983c281cf2fb414481c507260f12067d4d51fd50296520900c80ff39cc120900e80d70b841c88393133d01561ef801a80a70574273405198ea0a2200dc01b20ca09141218e4f02da3fda022c2e70f3a20bc1f4401b87c6006c2cb8b368037011430886131c9e006c7d88241166e0f247fb40459c9e006c7d885b10a9a30c411c8f888037419c00d805100d6393c0229025014a03f402a8ff700fe014c834407f8b6e15dc35280cf21fe094c001807f04321d843af879522620d248d6818d08264ab2067c6a50f22) (q (ReplayFast.packedGroup 6 0x1c68b8855b0461010e629803f8e16468c00b815707be00d442080870a1a112404c8084802f01c400480170186110c6198043019e00fc94e815d005900fe06780430b5e01c4004801700462b2438580c30a1a110461985f10062278401f855303d61724152403f8012134c2f883c50cae00fc35680c30882117c14185a3006a110c61984e305f6234c70080d18fda21e42778a4e819f0f8c021c0710012005c0118ac90186110c619870b23464a7c37b8a2b0086235c3794071802e144c067807100a9033e06780010e16005c0e08289253e00c446a40cf802e144c93b8289011617c401682750ea2535c2574017802e497c06886c4802f005c00480c30012005c077870b038e0cc40da81ab06be32542f880e90c5e21a40a4827505f2033c90640ef802e00240778055018503be00b870b0012030c19880f9005a09d438a94d7253d03a6000830e81a300c425740178e16008c5649151002e00c494f401780462b248a880310e1600240118ac90d860cc48a880cf186600fc02e801718a5033e3858031253e2d42022c703008a0b9c3ce882f26822e144d2846d16ed03260a4805504bd02ae222889d089d023631d865b0e8501ae71a885519b6180c6838e271c6638ac21e854080c703f40464033875217942db8e09293a0f92003c00707be40ac81b8cdb08564122003d0491f0603240038e45206e002c0e9806301ee00cc76080eb021e410c0358faf0c6a0a32035c00b04de0a4403584650f7d00ce03180f7019215dc0038e45006640dc00591071f5e08643ad90ff2202033c0558057085e1494821818d00c2169481f40ab801624940559032819f076c819882308a209942d0902e819315dc7229037205610ac3b740079c8a00cc81b85ff209215dc064902b085620a43d887ab1f0644c42f2913b0b663ebc3f580068193412481b800b0192033c06885b520661ff47c140d1801640dc82480c90bfe39140198c92819f41242ff8e45006632ec7d740c981fe02ac02b401580920052003c0071d81018e0b281d280ab0154015841307be018a02ac05519b201ec03b80750046218c4c5945b175e07cc8af8275051100ae03b802300f61e5c37980c907c60f7c9ad802b05c618543878055095e193c144827500ea0ff454840cd897604b2065c0870069032602a8a8c81732eb44df846d1781024e3ea8aed131218fc9c9879d0f4220bc3fb863b26ee0fa45544055806a54bc004802300ee01ec3cb805507be0f8c1ec86f326b6516c5d78cc10512024c0cc870b0efa51cc0f1863f0faa2bb44c480dd14c218eca088aa7272901561038075006a0154a978009010e17bc0db933707c62ebc144915f015902960ba830106062dba049c07b00ee1e5c13886f2811f2edc4db846d1749018e004819b1b663ae202ac02300be54bc144827502ae01ec33c40518e162122023c1eb0296120a01ac009008e00c401a805500a208e404f808f0126018c4bf804305a606f4a4c88d7074d024e11c809f011e00d427180d100120bec42680011305023e01a84e300a2034410192bd0fea1cf402a80f100de018c17d8001006a138c068884d044e03a45674063819e01fc35280a480a30154023803509c605dc06880310012264c028809f00c62b44384884d25da0bec63080cd05a62bbc0de8c7080c700244c98283150a0f349914051801200d427181771326015402983a9040a024c0eb805080ab00d4271817701a2014c00480630506023c4c98a8501960154271809f079a4bb2047c03500c6138c0688009011e08e404f81c101e6140c4c0834d12fd023e01a84e301a21bec0298203257a1fd439e805500c60a0c01a84e301a2002404f885325da0cb406494a280c700d427180d1067a49f40bb80090bfe0a2456881b101261bec04f885325da117c0668ac2806b011c0188023035200d419e80b9011e018c586916b15a100d602980b9006a01bc0478047006217fc3628b0d01de01fc0528c7507964bfc56840ef85f6000465f40b9811e011c01880b905f603bc362800100a6015404f8009132603c439e879f15a245a458640ef81720bec0298055013e023c004833d071604844c98ad101e208040774121808e00c401181a88173014c02a808f0012048405c80c304362b841af8a8c84370ea4004827f0b720932090c121008e014c02a809f011e00c400486c513262a7456880f105a6080439e87f500ea2c340068a1e8243014c02a8c75011e002405c80c306ba54bc54e40b9808e014c1d480b908260f8c7368d351bcd02e6004858b17fe315a047c0470062023c1f18120811f023c023803100a6018c1448093017205440e684fb04360884860421b87521a8c5ed41cda17609247a440b980de02e2031c06f00a60ea402380090506000410781cd005a0294a3680630446081205cc07f014a1a8c1209008811f011c068803100a61a740068af300ea128a023c04701a2086c94f86f5044e002485e808f00ae024c20985b91cde42dc63d8f4b0156006c29987f3105e0a5c3b187af0506090405c83430ced023e02380d1044e42dc10d8093013e17c42578283217a17fc11a82fb109a06c45688acf158208f41018053088200cc1788c5d2131011e10d8093044e138c0238235045a3edc1378271011e0024011805325e60ea40218071048e111446491d4845b089c85e85ff0459) (ReplayFast.packedGroup 6 0x21242f8877d0d661dac08f84110a8e0b9417488ae80b716bc00085ad16a21df43088b5100b61b8403e81e90c5a09c44a781a503d20dd4457895105ca03a203ec1b903f24ebc28c405b96a21844309852b03c606d43e2836706c6016c0d281af12a21362013c5a303e603d2005c6110c2600c446a815902d6004c00083dd07ae16bc2d6816d05f6168c01a8027036a14ac32b80df0aba356c1ff932f04d215b4a5a84e30a6e002c03e8429015d037e2d7839703ae1c0418740278c22184c46a800105f61dac0138787089e187406f84f7286d03d600586570a55037e222844f0376069446782af02f206c42fc828902060fc41128322804f184430988d50b5e16b417d85a3006a1464144877d004e32d406b402784e2037c3a8802681af0b5c12882b305b218eca34825c80b714ac13a805b015502de08280f50866395a009c165102e035c009406d8892026449d40138452058c1ee8165005a165c03a803122e208c4141806d002606246988109016e245456a85170ac9042603a917102c60f740b2802d0b2e08cc018822902be08c4141806d002606240a981e905ea168c01a844f0a3214ac4f08657067a31840a082d924ca0aca009c3dd02c605940168597045201d40af810922e208c403680130022046422494cf089d01b60af806c823305940af816307ba00b42cb807522e208c4036816307ba0594016859700ea45c411882830452048c2d1803502e202dc48a8ad501e62acc093821b2462148414540d782ca205c114816307ba00b42cb815f00ea00c401a812f026e1b2c17f817101ae04ac05b8ad5029e04fc34a811909aa189c295414f80ea03cc093812309c6289448282911566086c142870314e904ae17f815f02a601d4224844f0132133c0c540d783120aac698851901ae113c09f8ad48213165c0844101945a0404117410581ea10b48b940ff86e21a049bb8ed30fe61fdc095814f020a1f8433085e71006177c229803501fd0bf65e08c450a4230ea17cc729031d0bce00b887e83573f6c8598fb9277640e2068c3d5006a2d4431b81ab0d4e038c0434023804621d2005c00b01a101160058044802b002c00a40b9801602e2049c00b0125023e005808e8113008c04442e78016270216cc00b15d908ae005822a85af002c31f40dd801603720d6c02303590536005814c8163002c05842d58016152a15cc00b18ad0ad6005843684d3008c13442b380161f520f7c02303dd02a600580a884e7002c13942b18016122212cc00b04b102fe00580be855f008c4644021801600820a0c00b02810ab60058486854b002c3f6429d80161f7a14dc02308390a4e011867883e3008c0f8419f8046067a148c00b09610a3600585ba8517002c234428780462242142c00b136109fe011830484f3002c2af426d80164fb2135c00b08d501ce011807284ab002c12a426780161c5a130c00b06e509760058a6084b7002c4be425380161972128c00b1311093e0118ca083b3002c0ec41f7801607da126c00b09d1092e00589f0848f008c3fc423f80462db2085c00b021508f60118aa28473008c3de41278016049a11ac00b186508be00589ae845b002c43c4227804624e2110c00b08dd086e005891883e7008c45541e3804624820ebc02311ed074e005891a8383002c46b41bd8016214a0dbc00b12dd06d601186908363008c3cb41a98016325204ec0230139068600591ee817b002c05e40e5801603920cdc00b133506660058992830f002c4bf41858016260a0bbc00b135905d6005898082df002c4d5415d8046159a0a7c00b13b1052e00589f8825b002c4f4412b801627b2090c00b134d043e00589a2821b002c4b64105801626a207fc00b13f903f600589ba81f3002c4de40f7801627ea078c00b139903be00589b881cf19f44f28288819f0ab443040c38066021612280068103314c01892e5034238da007c08121e60044007808b07a2160c32793892706192c310851f0016141c646873106b2103406c8bca810300c41ef8081010a084c3b84085810203cc2c190f3001e022c01883df24b60a6408291028103496c04581cb19fa0f7c3278299281901c6276863109e501062198c928067099c1ee8e3f0066001c020805d1b9101060388041175e074c7c1826f01cd01060038e3f1c8e180c05a40339c8e38fc71c8041000e08ec6fb842b0c0600ca038c0071c7e38240388e390082391c30184bc80e3391c70480071c7e180c03881d302ca053c07b40719c7e104c219808b1b91017601c85710b460f7c02e82450c0610cc0e98f8300e238ec2c484171c7a02042db8e0904de329c18882190eb61d7c3ae877722621c6429f85ab0d3a021472486730c7604ac721408587be160c27f93891c2e043472040818866180c01c8c9280e31684a4e82651c1202042db8251076901761ef82451c8d00fe0118ac8801300042f18283007e00040698009030a0a0c01f80d3000200245f4835b06a21ac41c692770e164b5c016823f0e7201740c3800f0ca245c461b4009807e00c45d7800124ee1c2c141838d0fae00fc358835b0d7600c400b8009078a17bc01a8087089e0ee43bd804302ae314a021c3df02dd00fe01f82830b821c2c0008c75041e241493b8043045e01c434940438002154c01fc001041e010c385800124ee24141078c75050608bc2e0803f0a52)))) (q (q (ReplayFast.packedGroup 6 0xec0168c15006252144a980608073005c02581db00720f74a2d822b070d01ae04480bc80c30eb4086404d812a0392020c3250d4d00e62218636806f03740494033977e4c1407c401581a6193a002c3df000738b4001800500c2003e0f58c52800b00146e38003001e0cbc092400f9c6a381c2db811f007a003c0188e330c06324a007c03d1c6a15dc703800f023e38dc5e980ce800b046471383dd007238d470385b71c66180c0204003802a38dc08c8e271c6a00dc71585b5001e38c401986a9023e064c8d68125000a33bc4058e2f000644040d380cd1b69005671a80371c56003c7188033002a064c09240158232389c08f800f006e013471a80311c66180c2b58e2b1c6200cc35480151c0e119c16d85d4802b2fb400a80b5003a005c16b404d8896496c13140378066003c718811f0232389c71a8037024a013421f8dc700c238cc2b586030ffe036c408406182320f74713404d801e38c408c8e271c6a00cc354811f01b2496c36280c0806f003c09181191c4e076c131400f823e04647138e3500c24e3c01885831b8e38cc2b58603009a049401b800f0066065c29880831c0e38ac04d85c7087a103c0798b270585003e08c8e2700c2047c35d806b1c5610f4007406b8232389c0358060809b046471380610b0601341de8e2b00d74e3c6e38d071c69018608c8e270242371c01c81191c4e018471a8e370ae6047c683821900d638ac3af843d2262036456a853f0c762fc2030c0610232389c090c443011501866e381251c6e047c08c8e271c6a341c715843d00c238bc2508ad4823f04647138e35083221540ed8e2a823338d41d48e27073e336c7134115812a1eb2087c5a9021d0446086821c821f41f499386d30279043659c8035033611b423b8b3500762cea084c10d147211b423b8a33007628ea082cc15005902a654b80a9030d035e06b813280e301c443340c184960302081c075100103fe01a821c817f01d405f40f18dd20a82074c07511bd038e1ae870d22f1037e14d836a81af05842a240c1818203c2002c4990009022603a81f080b701d413f40458612081c03a821d008a0b4402d81c7002e1c2c3ba933f08ad016e03a804505a2124414a821d00760c2401382fb00b602245658c470752014c05c80d7039e0b541018253021e4ecc88b82dc81130874022805b0112080401d830905f6035e0498034811301d4168829506120bec04480ed09c6181c1264089825a052c07b812127ee521c988405b80b60872022c21d008a016e01d80d6808b0bec184821d06be0d4c013803b067a211401a86f500b6022405c83830f3a1f843c1804518323112022c0b9008a037c05382e708da126431c8b7a81bf0bf45c48c3b028608ec9a34089811218ec4398045159502261b780891596304461c8b87172a0e0c33086810f3a1e8c36a87e110e1022627d846d0329016e19e819900b605dc0a582d501fd016e129863b276601144168acb02de204c27d891c804f087430986110b5e16b403a816d004e0c24018820701120b44380839713e62c7c1e3831b0d420514098805b0351035e12880348113009c1a9835f006a00ec2d182fb01ad009e0b6820700ea08742d685af0c22184c1448027011210a43b587350c0a1b84138856d0fce33cc135402780ea081c1878149043a009c01a803b07ba00c43c3808700b70f5c1ee8075040e002c289805a804f0a2401a86130c2216bc01d85ad07ae0f74187803105f6098400581a50a5e1c8c01381f309c61e2c35e83c5044e06b41b182e504ae1ed2023c30f28b633041448047075e0dd2056c1ff03f62162054c4770169021615a8ade80e70f64995403b807617bc00484af05120f5c3be403b807617bc00e8073010a2ebca2d8c77015221bc8e494a3295a0f4401687fd10ae077c10382df23fa08cc49b92af03ca124426e84f7043e3fb2054c08518ee01cc0ac82890efa038c35380a906121ca405686f103120b7c27b8dfe8153021463b828901c61a9c3be816b28b617bc30a8073061e05ec054949d05c2353c06140a9838a120a042c81700020f5c2c04073807605b403983db13164722039cc7705120f643be405d8c26146a01dc07301d21c3c38585ef00ea040c042894b0bde0074074870b010a041401d870f00e6040c03a86d7006a084c93184050a9e001c0a68287066e0ce4089813b053e1b04a6682472211001e75f805d000d021601d80e90e161c3c039810300ea1b5c36c85ef003a0bdc1db8111025e0454089864f04120cdc0cf83df0346038c01980a901be0212054c5ef22460cac05485a107a613dc34182a6807703a43858075007631c48ed403b81d21c2c3878073020601d42f78105129600ea082c0750a3d00ee074870b0e1e01cc08180750dae17bc00e80351096042401d8105144205341608287066d04163098165000e090c7f6403b8bde0074074870b109604243878073020600d4082803a821301d4109410580ea28840a6812f050e091c17f403b909600d42ff8ebf2052411c82286131b4a00ec1d88165000e1ea47f685630e3219c42a1410380ea0124026813723b6084c28f864f10963314510904680e703a4387870b0dae17bc00e807506d60d9c0978073026e0af414382470ac20cea074c5ef0026185206fc5af072e09a41fd8c6c815f005c2248099009e0a2400b84490e16) (ReplayFast.packedGroup 6 0x3461383b702ba004c2f487d1054645c429440138016314c006c3df0052002c003870f0c2a17ac01d8017001a07740f3806c801b001c014801708920a0c01d8077009a1bca003c029002e001c2278449004e146426784010076004c17d8023001a1bcc13a82548047002c5d782fb22be00aa006c00b00760412003c029076e009c0038519087a00340ce81e703ba4e2432f802d00460a6464280428047002c011400d801a00bc0138029000e146421e94b4805f00340058023005b001c2718027006a00ec0808a2d045e03b4569402387be030a006c00d004e001c28c802706ce00e4532400d804e001c006836b059e057c0a9828910b601f2006c0290016009c0038519087a0ee4a2d801703fa003415b88a7013a010c0ee849109c10036013836a800f0034014801708960edc01d9389114200a4006864f16620edc013800705320b2406f836703de47f2006c0230052005c22580270512001c1b5885b001a171c4b382fe801b008c013800b0052001c1b383b903fa00b4a2d827b067613dc0f78770800f002c01380350076005c00682d701e60acc1a28006805b0594011c3df00260bec8fe800b28b6009c3b884f711f213741818491059e0442009c0270111002e005816d0059002e1ee80130046002c1cb802d000200a401380170892113c2018519009e039c016803111aa00a400b844f00020f5c0b580ae8047002c1cb8029002e0ffc264400b805a00a401d80170aba002c0b083e100ee055403d8167089208e404c87ad0046104424582e300ba00ba005c031006600f4013802d00020504014803105f6168c01a803b002e004c00583dd00e20cf422788fd1dea1a6404d80eb01fa03dc096808d029500ce2ae802d005200ec00b83dd02b205ac0c08448805b0f742d18027005200d401d80170892113c01683e30aa6004c01891fd006600fc28684cb006d00fe01683e30aa600a4009803123fa00cc3088613002e113c27185a3004e00d401d85190ed600fc77e80f4806718443098029002e113c22485ad0b5e009c01a803b016200ac02085191aca00fc46a852b044e0cf417687b500661dac0df4033807600d40588027051a0114019923d0295011601a803b0606023c07e816f22ce03ba020c1b507fe089a01bcefd00e100b60148017089e112401380090506083c28c84cf03ea154a015c03500762dcc085846d0149009e02083dd0052009c02084130056005c08183b904be046c21e800f0139009e00080170076009c01b8731058a250497e802c806f009c03a802905f6005c01a803b0502193c18480370565009e1038075004e005c02385d324a6072c0b6804509c62a6c54580a714be030a023c289067a081c03a802705f6005c01a803b0be24a7c25782b304a20b5c16c86f5006e03741c4863b06121e6c3a1836310261b3c45884e3070101060238041004f000401340478052010400b84490076113c2878d65008e01441f28001040e056404c94df00ca09e2028c16d0081011e0148041002e112401d804700be081c06b8155013209d4072404780763052020c029082600ac02083e50192020a020c029082600ac108403d80a200a201cc53b008100b60f481e70052005c0bf81b90c8900a601d80ca804704540114017802e00a402a8062805305b400bc03d007200ec01a802d0062168c17d8017013e015c02380610026002c1eb816b067a01c404d809509c61104014809305fa0bec04d8141017204240198ba9234a196c31d87db20a6019c419849f0e9e1f8c98084b681730bec04688370f3a1e0c9a58b8706122a6a04ac2fb0b4600d40388031088a1e1c08e803105f6168c038878708fa026c01480948137050404d82f109f61e94019409b81724f8c12d409585f6168c038809305fa05040188095021200cc59c85090c760c242408f9c812b0bec04688370f3a1f8454d863906122e1a049c08f012604b461c851d1875024e3d284fb05cd01c6152829d045a074c277865b183e54c460d4061805a009c01c4047805a011c01c405787ba00e2023c0270c6d00f6000802c807300b402380bf00720c2400080170bfe00ec01e80610116323c28f82ef0d4e01145989383126a46147cf85371ed2091402b8cba80c300b402380d1002e0184038403d805a011c05f80390002005c0498e831bda15dc01e82190ec61d1404a809b042639f204dc02d000200e40498047017e37b401e8e830aee08643b18745012a005c28f4095807a063402281910576387a049c03b005a011c06880390612000400b823b011601840388c8f0a3e1a9c0228b31270624d48c28f9f1bf20eec6fd4071808e00b401c830905f237fa030c4e3042601c40bf81ba808f011c01a802d00720c2400082fb002e050401d8092808f516c01a803b005a00e40008017047a0114162806101862524023846d033205d41a08184808f056c5654039805a05640008017007202540688ccd0e2a02ec0234095805a00e4000945b02b2005c0308dbf0185018629c86f0807300b400080170e82005c016800106d6030a016c039019200e403a820704be47f411e808b005a1ca4240818e8073018401c8017011300d401d80f305ae0acc16c92bf068a1e743cd882f10260354128408387a21ca40164061846a018201cc23500720186387828306fe00b41ee8c52807308d423c80170072)) (q (ReplayFast.packedGroup 6 0x74629800b11d209941148002801300040068005000e00cc00582650022003a002c007003a002c132800d000a00cc01a82290c6600c4040826f000500160068413000e00140048229003e00c466d803c80130024005801d001a00140008265001e00c4003801f069a2384095400f803a003c0014005801a00640028000801b00dc0044003803a06cc009800d0005001e00080070032001c004830d000b002c13283dd003a314c0d988e9002600340024013803a090c1208e1123563a0a006c01d0366091480e91ab1f55001e0008023000e00c400682d30056002c00e83d709224cac09f8e1d04a2006a003c00100460004006801300120b04312800b001a00744708d83041e14a40a28147072a008436b8007009e0df2009c01d05a608a4016803917f5003600682bd0001003600682bf00290036006803b007e002c004801d002e2fec03f83d70492336c70e932b002601a46de93fa802f0e3c0148017004e117c2fd83d7037a146c2c2802e807f00ec0048007071e0e34005803f000207ac13a827701e20d6408b8779078a18dc17584950c3a0684194833309ae1112008c0110c6d00fe00e80fb00f100ee006803b003a0a5c66d8e1d0ec6011425187af048200fc02394d11df9011e48083430a4d011609a817329a23bd201dc025003a2c943ad875f21fe44c401d4043808602dc8b9403b808200ec021c2411d7100ee6e58e57086600ea020c041048246747588fff03d60ac47d34041803a000c6e58e57046e0ac46fc81eb1c1500f600e803c807f10c41bc402d805a00040048905144900b603a8001001200b44828518805b0594005802b02c64a2400b8bfa805705941ee80010056165c3168009002601d40a9815f120a0bfc28f851901c2134c036402b87ae058c015802d002e512a015c001007e04e4024803107ae002400585c106f64cac015403f806200d408983d709a6002400585c126560dd4015845506f500ae1ee816311b2028401580808073113c01440218072008201ec0c7193100ee0298439040900e6a328032806b0b3400040338596000200fc2cf0001001e01b803302fa00d40038021003e1b5c02c83388067002c31b80350066348ca5b928904ae12443e44033801618dc00e8007003200cc1f28039002e117c22084f71bfe1ca41e08000807313dc28c8c0a8067002c003803107ae4cac0194037861a0002019c019006613dc0fb801b0a32073201ac34d000100861698000800f0d44347870d0d7e008400385e28043008496e400786a21a3c8dc800b0e1a1afc0188007271e08d4083845f0ded00461ac800880032a440198a970022061c8d987fb0f4600040888c610aa1000654b8187040600cc0008a9b0b5251ec01e8037012d000654b8187000203cc19e8035069e2a7454486810fe22a6a008ca9709ca13ec00080f3153a004454a4001953600e42098a9703fe00cc00084fd0ee61fd440c8187112a16a4304836d28f617742ed863b09e900e6004803b007e0bec54b80330e0a00040c38a8d0bc600e419e81d4807f2a5c0ff803d8066000454b810f030d00ee0c68a9709fa147c32782730c6e0fba01cc0a3055100460088998806f0bec2f1402f847e111200ec3e302da00743e183d90016009e9958016803b058c005827502da017c004801d07be0f8c03d815702d21bcc14981ed0382222428c86950892241400385691521007600e808700e6002a00ec16d01fe1edc102801d24ee178c1ad8272803b1edc1f1816300f6055c03b81690016007428f8c8f038606e413a87c2803b081402d8085042642dc2d48032802300241ae870d01c6009c106847b279e1c44395801d0022024410a40278012038c1ae92770416001c1d1925f0d12009c01781db017601d40558b41049d00bea698281058e4b5a013c35d25aa497c071870d0416201406281c880330ea4029808b07a2006400b843f08860cac684932b08ba1b6c1368289119e0544631401987a200bc00c800906b6009a00cc3d107be003401783dd011609442218037016600643b84037809601aa017d32b001500ae01582d880470c3400440198046142416b4007800e241400440078062002c35d86b5006e1434003843d005e1abc97e8845003217ec30085990616178a00cc41100321bda017c3d9000f00e401b843d0a26110428686af0d76138c03792fd01e62a5c056800707ce00bc93081870fde1f9401981d1025200ec9958ae7079e4a9c55a403b8fde1f9453c8a7d1ac229ea01cc037087a0f9201bc6b50d7600dc8bc8637006e00e435a86bb22f218cc01d803d08b200a432b84e3006603cc10280ad010a0ab42d4921e807b0e94005403b880e021c139820480731ad435d803722f218dc35d86b5006e132c8bc8649007203cc0148a6b040a085c111801a80732c6c92d84930052081400d83f500624bac11181aa806f145c03a803b0072145c01880210d6a1aeca1e8009093600dc8c9403b85e600e697e86bb193e45d40748516806f2114005830703c1000600080a8806b00041474033800202d2017c001030500b6000825880570004133402980020762013c001151d008e0008220802f00040db401380023662006c00107a9002e00084e68013000410e400784fa3592000c00b00021c2c0048cc08003001c00080290016001c38786150bd617b4141945b004e) (q (ReplayFast.packedGroup 1 0xc400f803505720f74006801d0085000e00e800107ba001400680070062007c01a82b9163a009410c875f22621d6c87f8cdb008100060048001001a) (ReplayFast.packedGroup 0 0x2000c002800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32574 : (runProg 6 (evenMask 217) (s32574,get4 s32574 0) p32574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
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
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h26 h76 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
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
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,Z7651,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z5073 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1906,(R Z5823 u107 107),Z1906,Z1906⟩,⟨Z2862,Z6776,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z200 1),(R Z4164 u106 106),(R Z7776 u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1216 88),(R (R Z5324 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2087,Z6038,Z2087,Z2087⟩,⟨(R u63 Z3128 63),Z6880,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4500 u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1403 20),(R (R (R (R Z5406 u22 22) u86 86) u107 107) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2363,Z6292,Z2363,Z2363⟩,⟨(R u63 Z3270 63),Z7065,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4787 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R (R Z5636 u106 106) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2570 113),Z6588,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3572,Z7349,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,(R Z7687 u118 118),(R u65 Z28 65)⟩,⟨Z935,(R Z5106 u26 26),Z935,Z935⟩,⟨Z1931,(R (R Z5843 u106 106) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2943 113),(R Z6816 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,(R (R Z4270 u22 22) u86 86),Z7807,Z249⟩,⟨Z1264,(R (R Z5341 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2146,(R Z6096 u118 118),Z2146,Z2146⟩,⟨Z3192,Z6929,Z3192,Z3192⟩⟩,⟨⟨Z455,(R Z4608 u112 112),Z455,Z455⟩,⟨Z1479,Z5459,Z1479,Z1479⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3325,Z7124,Z3325,Z3325⟩⟩,⟨⟨Z694,(R Z4823 u26 26),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5721 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6652 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,Z7396,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3876,Z7722,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u20 (R u18 Z984 18) 20),Z5160,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1959,(R (R Z5869 u112 112) u124 124),Z1959,Z1959⟩,⟨(R Z2987 u26 26),Z6833,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4304 u22 22) u86 86),(R (R Z7832 u104 104) u118 118),(R Z296 u86 86)⟩,⟨Z1324,(R (R Z5364 u22 22) u86 86),Z1324,Z1324⟩,⟨Z2312,(R Z6144 u104 104),Z2312,Z2312⟩,⟨Z3226,Z6989,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z530 15),(R Z4654 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1504,(R (R Z5552 u26 26) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z6456,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,Z7149,Z3412,Z3412⟩⟩,⟨⟨Z717,Z4868,Z717,Z717⟩,⟨Z1782,(R Z5749 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2739 113),(R Z6712 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,Z7485,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u107 107),(R Z7748 u104 104),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R Z5183 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),Z5986,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6856 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4396 u26 26) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R (R Z5389 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2347,Z6254,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7021 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4716 u112 112) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1547 u86 86),(R (R Z5577 u26 26) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2536 113),Z6524,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R Z7172 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),(R Z4886 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1860 100),(R (R Z5803 u107 107) u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2815 63),Z6738,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,(R Z7630 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R Z7669 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z5077 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1918,(R Z5828 u112 112),Z1918,Z1918⟩,⟨(R Z2882 u24 24),Z6782,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z218,(R Z4174 u112 112),Z7784,Z218⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5328 u22 22) u26 26) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2108,Z6054,Z2108,Z2108⟩,⟨(R u127 Z3151 127),Z6890,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4518,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1423 76),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2367,Z6310,Z2367,Z2367⟩,⟨(R u63 Z3274 63),Z7081,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5649 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6604 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R Z7355 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7693,(R u65 Z32 65)⟩,⟨Z962,Z5116,Z962,Z962⟩,⟨Z1935,(R (R Z5847 u106 106) u112 112),Z1935,Z1935⟩,⟨(R u113 Z2953 113),Z6820,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4282 u22 22) u86 86),(R Z7815 u118 118),(R Z270 u22 22)⟩,⟨Z1273,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1273,Z1273⟩,⟨Z2156,Z6108,Z2156,Z2156⟩,⟨Z3197,Z6943,Z3197,Z3197⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4616 u124 124),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1483,(R Z5509 u26 26),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6418,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3341,Z7129,Z3341,Z3341⟩⟩,⟨⟨Z704,(R Z4836 u124 124),Z704,Z704⟩,⟨Z1712,(R Z5728 u112 112),Z1712,Z1712⟩,⟨(R u20 Z2665 20),(R Z6666 u118 118),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3633,(R Z7427 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7730 u118 118),(R u65 Z66 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5166 u107 107),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5882,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3009,Z6838,Z3009,Z3009⟩⟩,⟨⟨Z300,(R (R Z4312 u22 22) u86 86),(R Z7849 u118 118),Z300⟩,⟨Z1333,(R (R Z5368 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2319,Z6158,Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z6997,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4664 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5556 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6472,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3451,(R Z7154 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z721,Z4873,Z721,Z721⟩,⟨(R Z1789 u36 36),(R Z5790 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2750 u118 118),Z6720,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3682,Z7577,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R Z7753 u104 104),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R (R Z5188 u112 112) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2034,Z5996,Z2034,Z2034⟩,⟨Z3073,Z6862,Z3073,Z3073⟩⟩,⟨⟨Z360,(R Z4420 u26 26),Z360,Z360⟩,⟨Z1376,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1376,Z1376⟩,⟨Z2351,Z6262,Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7031,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4752 u22 22) u86 86),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R Z1551 u86 86),(R (R Z5583 u26 26) u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,Z6540,Z2541,Z2541⟩,⟨Z3517,Z7304,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4890 u107 107) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,Z5810,Z1873,Z1873⟩,⟨(R u63 Z2826 63),Z6742,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,Z7635,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,Z7674,(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5082 u22 22) u86 86) u107 107),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R (R Z5833 u112 112) u124 124),Z1923,Z1923⟩,⟨(R u88 Z2892 88),Z6790,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4254 u22 22) u86 86),(R Z7794 u118 118),(R u65 Z227 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6064,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3162 127),Z6895,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4538 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R (R Z5416 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2384,Z6326,Z2384,Z2384⟩,⟨(R (R Z3316 u112 112) u124 124),Z7112,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z677,(R (R (R Z4797 u22 22) u86 86) u124 124),Z677,Z677⟩,⟨(R u88 Z1649 88),(R Z5661 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2621 113),(R Z6624 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3598,Z7361,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7708,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5136 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,(R (R Z5852 u106 106) u124 124),Z1939,Z1939⟩,⟨Z2961,Z6825,Z2961,Z2961⟩⟩,⟨⟨Z277,(R (R (R Z4290 u22 22) u86 86) u107 107),(R Z7820 u104 104),Z277⟩,⟨Z1285,(R (R Z5352 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2203,Z6120,Z2203,Z2203⟩,⟨Z3210,Z6972,Z3210,Z3210⟩⟩,⟨⟨Z491,Z4630,Z491,Z491⟩,⟨Z1493,(R Z5531 u26 26),Z1493,Z1493⟩,⟨Z2469,Z6434,Z2469,Z2469⟩,⟨Z3366,Z7134,Z3366,Z3366⟩⟩,⟨⟨Z708,Z4850,Z708,Z708⟩,⟨(R Z1735 u36 36),(R (R Z5734 u106 106) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6690,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3641,(R Z7446 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3980,Z7735,Z88⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5170 u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1978,Z5956,Z1978,Z1978⟩,⟨(R (R Z3015 u106 106) u124 124),Z6842,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4352,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1339 u82 82),(R (R Z5372 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2331,Z6166,Z2331,Z2331⟩,⟨(R u63 Z3238 63),(R Z7009 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4684 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1530,(R (R Z5562 u26 26) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z6484,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z7159,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),(R Z4877 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5794 u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2776 u22 22),Z6727,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3696,(R Z7605 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4136 u26 26),Z7758,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1158 88),(R (R (R Z5313 u22 22) u26 26) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨Z3086,(R (R Z6867 u104 104) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z376 u24 24),(R Z4456 u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1388,Z1388⟩,⟨Z2355,Z6272,Z2355,Z2355⟩,⟨(R u127 Z3262 127),Z7035,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z618,(R Z4761 u106 106),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6556,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3540,(R Z7336 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z752 79),(R Z4894 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1892,(R Z5814 u124 124),Z1892,Z1892⟩,⟨(R u127 Z2841 127),Z6747,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R Z7641 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7683 u118 118),(R u65 Z24 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1927,(R Z5837 u124 124),Z1927,Z1927⟩,⟨(R u49 Z2920 49),Z6808,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4262 u22 22) u86 86),(R Z7800 u104 104),(R u65 Z238 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R (R Z5337 u22 22) u26 26) u86 86),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2142,Z6086,Z2142,Z2142⟩,⟨(R u127 Z3166 127),Z6920,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4596 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,Z5443,Z1465,Z1465⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6342 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3320,Z7117,Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z4809 u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5706,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6640 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,Z7387,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3868,(R (R Z7716 u104 104) u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z5144 u112 112),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1943,(R (R (R Z5858 u107 107) u112 112) u124 124),Z1943,Z1943⟩,⟨Z2976,Z6829,Z2976,Z2976⟩⟩,⟨⟨Z288,(R (R (R Z4298 u22 22) u86 86) u112 112),(R (R Z7828 u104 104) u118 118),Z288⟩,⟨Z1317,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1317,Z1317⟩,⟨(R Z2214 u44 44),Z6130,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3219,(R Z6980 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z502,Z4638,Z502,Z502⟩,⟨Z1497,(R (R Z5538 u26 26) u112 112),Z1497,Z1497⟩,⟨Z2478,(R Z6444 u118 118),Z2478,Z2478⟩,⟨Z3380,Z7142,Z3380,Z3380⟩⟩,⟨⟨Z713,Z4854,Z713,Z713⟩,⟨(R u100 Z1751 100),(R Z5743 u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2712 49),Z6700,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3649,(R (R Z7472 u104 104) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,Z7744,(R u1 Z103 1)⟩,⟨Z1065,(R Z5175 u106 106),Z1065,Z1065⟩,⟨Z2002,Z5968,Z2002,Z2002⟩,⟨(R u63 Z3023 63),Z6847,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4372 u26 26),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1345,(R (R Z5385 u22 22) u86 86),Z1345,Z1345⟩,⟨Z2342,Z6244,Z2342,Z2342⟩,⟨(R u127 Z3249 127),Z7015,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4700,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1538,(R (R (R Z5568 u26 26) u106 106) u112 112),Z1538,Z1538⟩,⟨(R u113 Z2532 113),Z6496,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7167,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),(R Z4881 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5799 u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2806,Z6732,Z2806,Z2806⟩,⟨Z3706,(R Z7615 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4156,(R Z7766 u118 118),(R u76 Z178 76)⟩,⟨(R u88 Z1165 88),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2052 u36 36),Z6026,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3096 u44 44),(R Z6872 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),Z4484,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1393,Z1393⟩,⟨Z2359,Z6284,Z2359,Z2359⟩,⟨(R u63 Z3266 63),Z7058,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4765,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5630 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6568,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3555,Z7343,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4899 u112 112) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R (R Z5819 u106 106) u112 112),Z1899,Z1899⟩,⟨(R u127 Z2850 127),Z6769,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,Z7646,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R Z7660 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5074 u22 22) u26 26) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1907,(R (R Z5824 u107 107) u112 112),Z1907,Z1907⟩,⟨Z2871,(R Z6777 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z201 1),(R Z4168 u107 107),(R Z7779 u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2089,Z6042,Z2089,Z2089⟩,⟨(R u63 Z3136 63),(R Z6881 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4504,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u20 Z1412 20),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2364,Z6298,Z2364,Z2364⟩,⟨(R u63 Z3271 63),(R Z7066 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4788 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R Z5637 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),Z6592,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,Z7350,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7689,(R u65 Z29 65)⟩,⟨Z937,(R (R Z5108 u26 26) u106 106),Z937,Z937⟩,⟨Z1932,(R Z5844 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2946 113),Z6817,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,(R (R Z4272 u22 22) u86 86),Z7812,Z262⟩,⟨Z1265,(R (R Z5343 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨Z3194,(R Z6930 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z459,Z4610,Z459,Z459⟩,⟨Z1480,Z5473,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6410,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,Z7125,Z3326,Z3326⟩⟩,⟨⟨Z695,Z4827,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6658,Z2647,Z2647⟩,⟨Z3619,Z7422,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z7727,(R u65 Z62 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z5161 u112 112),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1968,(R Z5870 u112 112),Z1968,Z1968⟩,⟨(R Z2989 u26 26),Z6835,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4306 u22 22) u86 86) u124 124),Z7839,(R Z297 u86 86)⟩,⟨Z1326,(R (R Z5365 u22 22) u86 86),Z1326,Z1326⟩,⟨Z2316,Z6146,Z2316,Z2316⟩,⟨(R Z3227 u118 118),Z6993,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4656 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R (R Z5553 u26 26) u107 107),Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6460,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R Z7150 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z718,(R Z4869 u106 106),Z718,Z718⟩,⟨Z1783,Z5751,Z1783,Z1783⟩,⟨(R u113 Z2743 113),Z6713,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,(R Z7486 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R Z7750 u104 104),(R u65 Z126 65)⟩,⟨Z1075,(R Z5185 u124 124),Z1075,Z1075⟩,⟨Z2029,Z5988,Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z6859,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4400 u26 26) u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1370,Z1370⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z7023,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4720 u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1548 u86 86),(R Z5578 u26 26),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2537 113),(R Z6526 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z7295,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4887 u106 106) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5804 u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2820 63),Z6739,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3722,Z7631,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R Z7670 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R (R Z5079 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1919,Z5829,Z1919,Z1919⟩,⟨(R Z2883 u24 24),Z6783,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4176 u112 112),Z7786,(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5329 u22 22) u26 26) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2128,Z6056,Z2128,Z2128⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4522,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2368,Z6312,Z2368,Z2368⟩,⟨(R u127 Z3292 127),Z7107,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,(R (R (R Z4793 u22 22) u86 86) u107 107),Z669,Z669⟩,⟨(R u88 Z1643 88),Z5655,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2598 49),Z6608,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3582,Z7356,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,Z7694,(R u65 Z34 65)⟩,⟨Z963,(R Z5125 u124 124),Z963,Z963⟩,⟨Z1936,(R (R (R Z5848 u106 106) u112 112) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2955 113),Z6821,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4284 u22 22) u86 86),Z7816,(R Z272 u22 22)⟩,⟨Z1274,(R (R Z5349 u22 22) u86 86),Z1274,Z1274⟩,⟨(R Z2157 u44 44),Z6110,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3200,(R Z6964 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z484 u26 26),Z4620,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1490,(R (R Z5514 u26 26) u106 106),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6422 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R Z7130 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4838,Z705,Z705⟩,⟨Z1729,(R Z5730 u124 124),Z1729,Z1729⟩,⟨(R Z2668 u36 36),(R Z6668 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3635,Z7431,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7731,(R u65 Z68 65)⟩,⟨Z1038,Z5167,Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u118 118),Z5891,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6839,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4316 u26 26),Z7850,(R u15 Z308 15)⟩,⟨(R Z1335 u82 82),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2326,Z6160,Z2326,Z2326⟩,⟨(R u63 Z3233 63),Z6998,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4672 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5558 u26 26),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),Z6478,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R Z7155 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z722,(R Z4874 u124 124),Z722,Z722⟩,⟨(R u100 Z1797 100),Z5791,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2767,Z6721,Z2767,Z2767⟩,⟨Z3684,Z7585,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4126 u22 22) u86 86),Z7755,(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z5189 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2038,Z6000,Z2038,Z2038⟩,⟨Z3075,(R Z6863 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z366,Z4436,Z366,Z366⟩,⟨Z1381,(R (R Z5394 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2352,Z6264,Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z7032 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4756,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R Z1552 u86 86),Z5587,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2542 49),(R Z6541 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3521,(R Z7325 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R Z4891 u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1881,(R Z5811 u112 112),Z1881,Z1881⟩,⟨(R u127 Z2834 127),Z6744,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R Z7636 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7676 u118 118),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5083 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1924,(R Z5834 u112 112),Z1924,Z1924⟩,⟨(R u88 Z2903 88),(R Z6791 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4258 u22 22) u26 26) u86 86),Z7795,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u107 107),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6070,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3163 127),Z6898,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4542,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1452,Z1452⟩,⟨Z2394,Z6334,Z2394,Z2394⟩,⟨Z3317,Z7114,Z3317,Z3317⟩⟩,⟨⟨Z682,(R (R Z4798 u22 22) u86 86),Z682,Z682⟩,⟨(R u88 Z1650 88),(R Z5685 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2622 113),Z6626,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3601,(R Z7380 u104 104),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3863,Z7709,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z967 u84 84),Z5140,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1940,(R (R Z5853 u107 107) u112 112),Z1940,Z1940⟩,⟨Z2965,Z6826,Z2965,Z2965⟩⟩,⟨⟨Z282,(R (R (R Z4292 u22 22) u86 86) u107 107),(R (R Z7821 u104 104) u118 118),Z282⟩,⟨Z1286,(R (R Z5354 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2204,Z6122,Z2204,Z2204⟩,⟨Z3213,(R Z6975 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z496 76),Z4632,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1494,(R Z5533 u26 26),Z1494,Z1494⟩,⟨(R Z2475 u44 44),Z6436,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3372,(R Z7135 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z710,Z4851,Z710,Z710⟩,⟨(R Z1736 u36 36),(R Z5735 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6692,Z2700,Z2700⟩,⟨Z3642,Z7465,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3986 u22 22) u86 86),Z7740,(R u1 Z90 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5171,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1983,Z5958,Z1983,Z1983⟩,⟨(R Z3016 u106 106),Z6844,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4356 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1340 u82 82),(R (R Z5382 u22 22) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z7012,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4692 u107 107),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1532,(R Z5563 u26 26),Z1532,Z1532⟩,⟨(R u113 Z2529 113),(R Z6488 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7160,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),Z4878,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1847 100),(R (R Z5796 u106 106) u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2777 u22 22),Z6728,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3697,Z7611,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4142,Z7763,(R u76 Z172 76)⟩,⟨(R u88 Z1159 88),(R (R Z5316 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2045,Z6016,Z2045,Z2045⟩,⟨(R Z3092 u44 44),(R Z6868 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z377 u24 24),Z4468,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1389,Z1389⟩,⟨Z2356,Z6278,Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z7036 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4762 u107 107),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5604 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6560,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,Z7340,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z753 79),Z4895,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1893,Z5815,Z1893,Z1893⟩,⟨(R u127 Z2846 127),Z6764,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,Z7642,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7684,(R u65 Z25 65)⟩,⟨Z917,(R (R Z5087 u22 22) u86 86),Z917,Z917⟩,⟨Z1928,(R (R (R Z5839 u106 106) u107 107) u112 112),Z1928,Z1928⟩,⟨(R u49 Z2921 49),(R Z6811 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4264 u22 22) u86 86),(R (R Z7801 u104 104) u118 118),(R u65 Z239 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u124 124),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2143,Z6088,Z2143,Z2143⟩,⟨Z3175,Z6921,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z449 65),(R Z4600 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R Z5447 u106 106),Z1470,Z1470⟩,⟨(R Z2398 u112 112),Z6346,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3321,Z7118,Z3321,Z3321⟩⟩,⟨⟨Z690,(R Z4815 u26 26),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5707 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6642 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,Z7392,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7717 u104 104),(R u1 Z42 1)⟩,⟨(R u20 (R u18 Z974 18) 20),Z5145,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1944,(R (R Z5859 u107 107) u112 112),Z1944,Z1944⟩,⟨Z2977,Z6830,Z2977,Z2977⟩⟩,⟨⟨Z291,(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7829 u104 104),Z291⟩,⟨Z1318,(R (R Z5360 u22 22) u86 86),Z1318,Z1318⟩,⟨Z2295,Z6132,Z2295,Z2295⟩,⟨Z3222,Z6981,Z3222,Z3222⟩⟩,⟨⟨(R Z510 u106 106),(R Z4644 u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1499,(R Z5539 u26 26),Z1499,Z1499⟩,⟨(R Z2479 u44 44),Z6446,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3392,Z7144,Z3392,Z3392⟩⟩,⟨⟨Z714,(R Z4855 u112 112),Z714,Z714⟩,⟨(R u100 Z1754 100),Z5744,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2717 49),(R Z6704 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3661,(R Z7473 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,Z7745,(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),(R (R Z5176 u106 106) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),Z5972,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),Z6853,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4376 u26 26),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,(R (R (R Z5386 u22 22) u86 86) u112 112),Z1355,Z1355⟩,⟨Z2343,Z6246,Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z7018 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4708,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1539,(R (R Z5569 u26 26) u106 106),Z1539,Z1539⟩,⟨(R u113 Z2533 113),(R Z6506 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7169,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),Z4882,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1854 100),(R (R Z5800 u106 106) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2808 63),Z6735,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3710,(R (R Z7616 u104 104) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4158,Z7767,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1167,(R (R (R Z5321 u22 22) u86 86) u107 107),Z1167,Z1167⟩,⟨(R Z2053 u36 36),Z6028,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3097 u44 44),Z6873,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4488 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R (R (R Z5403 u22 22) u86 86) u107 107),Z1394,Z1394⟩,⟨Z2360,(R Z6286 u118 118),Z2360,Z2360⟩,⟨(R u63 Z3267 63),Z7059,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4766 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5631,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6572,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3557,Z7345,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z760 15),(R Z4900 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,(R Z5820 u106 106),Z1900,Z1900⟩,⟨(R u127 Z2852 127),Z6771,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,Z7648,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R Z7665 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R Z5075 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,(R Z5825 u107 107),Z1911,Z1911⟩,⟨Z2873,Z6778,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z212 1),Z4170,(R Z7781 u104 104),(R u1 Z212 1)⟩,⟨(R u88 Z1218 88),(R (R Z5326 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2095,Z6050,Z2095,Z2095⟩,⟨(R u63 Z3137 63),Z6882,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R Z5409 u22 22) u86 86),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2365,Z6304,Z2365,Z2365⟩,⟨(R u63 Z3272 63),Z7067,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4790 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R (R Z5639 u107 107) u112 112),Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6596 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3577,(R Z7351 u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7690 u104 104),(R u65 Z30 65)⟩,⟨Z960,(R (R Z5111 u26 26) u112 112),Z960,Z960⟩,⟨Z1933,(R (R Z5845 u106 106) u124 124),Z1933,Z1933⟩,⟨(R u113 Z2947 113),Z6818,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4278 u22 22) u86 86),(R Z7813 u118 118),(R Z268 u22 22)⟩,⟨Z1267,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1267,Z1267⟩,⟨Z2154,Z6100,Z2154,Z2154⟩,⟨Z3195,Z6931,Z3195,Z3195⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4611,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1481,(R Z5477 u112 112),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6412,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,(R Z7126 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z702,(R Z4832 u107 107),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5726 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2656 20),Z6660,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3620,Z7423,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R Z7728 u118 118),(R u65 Z63 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z5164,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5871 u112 112) u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2990 u26 26),Z6836,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4308 u22 22) u86 86) u124 124),Z7841,(R Z298 u86 86)⟩,⟨Z1327,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1327,Z1327⟩,⟨Z2317,Z6148,Z2317,Z2317⟩,⟨(R Z3228 u118 118),(R Z6994 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4658 u106 106) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1516,(R Z5554 u26 26),Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6464,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z7151,Z3418,Z3418⟩⟩,⟨⟨Z719,(R Z4870 u107 107),Z719,Z719⟩,⟨Z1785,(R Z5752 u124 124),Z1785,Z1785⟩,⟨(R u113 Z2744 113),Z6715,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,Z7568,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4034 u112 112),(R Z7751 u104 104),(R u65 Z127 65)⟩,⟨Z1129,Z5186,Z1129,Z1129⟩,⟨Z2032,Z5990,Z2032,Z2032⟩,⟨(R u127 Z3062 127),Z6860,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,(R Z4404 u26 26),Z349,Z349⟩,⟨Z1371,(R (R (R Z5391 u22 22) u86 86) u107 107),Z1371,Z1371⟩,⟨Z2349,Z6258,Z2349,Z2349⟩,⟨(R u127 Z3255 127),Z7024,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4724 u124 124),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1549,(R Z5580 u26 26),Z1549,Z1549⟩,⟨(R u113 Z2538 113),Z6530,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,Z7296,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z746 79),(R Z4888 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5807 u112 112),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2823 63),Z6740,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3733,(R Z7632 u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3813,(R (R Z7671 u104 104) u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5080 u22 22) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1920,Z5831,Z1920,Z1920⟩,⟨(R Z2884 u24 24),(R Z6786 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z4186,Z7791,(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5331 u22 22) u26 26) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6058,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3153 127),Z6893,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4524,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1432 76),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2382,Z6318,Z2382,Z2382⟩,⟨(R u127 Z3294 127),Z7108,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,(R (R (R Z4795 u22 22) u86 86) u112 112),Z671,Z671⟩,⟨(R u88 Z1646 88),(R Z5659 u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2608 49),Z6616,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3589,Z7359,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7696,Z35⟩,⟨(R Z964 u84 84),(R Z5134 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R (R Z5849 u106 106) u112 112),Z1937,Z1937⟩,⟨(R u113 Z2956 113),(R Z6822 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7817 u118 118),(R Z273 u22 22)⟩,⟨Z1282,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1282,Z1282⟩,⟨(R Z2158 u44 44),Z6112,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3201,Z6968,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z486 76),(R Z4624 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1491,(R Z5521 u26 26),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3353,Z7131,Z3353,Z3353⟩⟩,⟨⟨Z706,(R Z4847 u124 124),Z706,Z706⟩,⟨Z1730,Z5731,Z1730,Z1730⟩,⟨(R u100 Z2679 100),Z6670,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3637,Z7433,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7733,(R u65 Z70 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5168 u112 112),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z1975 u118 118),Z5895,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3013 u124 124),Z6840,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4344 u106 106),(R Z7851 u118 118),(R u15 Z309 15)⟩,⟨(R Z1336 u82 82),(R (R Z5370 u22 22) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2329,(R Z6162 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z6999 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4676 u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1527,(R (R Z5559 u26 26) u106 106),Z1527,Z1527⟩,⟨(R u113 Z2526 113),Z6480,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R (R Z7156 u104 104) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z723,Z4875,Z723,Z723⟩,⟨(R u100 Z1798 100),(R Z5792 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2774,Z6723,Z2774,Z2774⟩,⟨Z3686,(R Z7590 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4127 u22 22) u86 86),Z7756,Z139⟩,⟨(R Z1154 u24 24),Z5191,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2039,(R Z6004 u104 104),Z2039,Z2039⟩,⟨Z3082,(R Z6865 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z371,(R Z4444 u106 106),Z371,Z371⟩,⟨Z1382,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1382,Z1382⟩,⟨Z2353,(R Z6266 u104 104),Z2353,Z2353⟩,⟨(R u127 Z3260 127),Z7033,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4757,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1553,(R Z5591 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2543 49),(R Z6544 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,Z7331,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4892 u107 107) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R (R Z5812 u112 112) u124 124),Z1885,Z1885⟩,⟨(R u127 Z2837 127),Z6745,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,Z7639,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7677,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1925,(R Z5835 u124 124),Z1925,Z1925⟩,⟨(R (R Z2906 u104 104) u118 118),Z6806,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4259 u22 22) u26 26) u86 86),(R Z7797 u104 104),(R u65 Z233 65)⟩,⟨Z1235,(R (R (R Z5335 u22 22) u26 26) u86 86),Z1235,Z1235⟩,⟨(R Z2135 u107 107),Z6078,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3164 127),(R Z6899 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4550,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1456,(R Z5419 u26 26),Z1456,Z1456⟩,⟨(R (R Z2395 u106 106) u112 112),Z6336,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3318,Z7115,Z3318,Z3318⟩⟩,⟨⟨Z683,Z4804,Z683,Z683⟩,⟨Z1655,(R (R Z5703 u112 112) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2623 113),Z6628,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3602,(R (R Z7381 u104 104) u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7714 u104 104),(R u1 Z39 1)⟩,⟨Z969,(R Z5141 u106 106),Z969,Z969⟩,⟨Z1941,(R Z5854 u107 107),Z1941,Z1941⟩,⟨Z2966,(R Z6827 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z284,(R (R Z4294 u22 22) u86 86),(R Z7822 u104 104),Z284⟩,⟨Z1287,(R (R Z5355 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2210 u44 44),Z6124,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3215,Z6978,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z497 76),(R Z4634 u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1495,(R Z5534 u26 26),Z1495,Z1495⟩,⟨(R Z2476 u44 44),Z6440,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3375,Z7136,Z3375,Z3375⟩⟩,⟨⟨Z711,(R Z4852 u106 106),Z711,Z711⟩,⟨Z1737,(R (R Z5736 u106 106) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2706 49),(R Z6696 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R Z7470 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3988 u22 22) u86 86),(R Z7741 u104 104),(R u1 Z91 1)⟩,⟨Z1063,(R Z5173 u106 106),Z1063,Z1063⟩,⟨Z1989,Z5960,Z1989,Z1989⟩,⟨(R (R Z3017 u106 106) u124 124),Z6845,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4360,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1341,Z1341⟩,⟨Z2340,Z6234,Z2340,Z2340⟩,⟨(R u63 Z3247 63),Z7013,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4694 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1533,(R (R (R Z5566 u26 26) u106 106) u107 107),Z1533,Z1533⟩,⟨(R u113 Z2530 113),Z6492,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R Z7161 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),(R Z4879 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1848 100),(R Z5797 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u22 22),(R Z6729 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3701,(R Z7612 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4144,(R Z7764 u118 118),(R u100 Z174 100)⟩,⟨(R u88 Z1161 88),(R (R Z5318 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2046,Z6020,Z2046,Z2046⟩,⟨(R Z3094 u44 44),Z6870,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z378 u24 24),Z4470,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1390,Z1390⟩,⟨Z2357,Z6280,Z2357,Z2357⟩,⟨Z3264,Z7055,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4763,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5607,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6562 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3543,(R Z7341 u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z754 79),Z4897,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R (R Z5817 u106 106) u107 107),Z1894,Z1894⟩,⟨(R u127 Z2847 127),Z6767,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,Z7644,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R Z7685 u118 118),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),(R Z5103 u26 26),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1929,(R (R Z5840 u106 106) u107 107),Z1929,Z1929⟩,⟨(R u49 Z2932 49),Z6812,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,(R (R Z4266 u22 22) u86 86),(R Z7802 u104 104),Z244⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R Z5339 u22 22) u26 26) u86 86),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2144,Z6092,Z2144,Z2144⟩,⟨Z3177,Z6922,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z450 65),Z4604,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R Z5457 u106 106),Z1471,Z1471⟩,⟨(R Z2399 u106 106),Z6348,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3322,Z7120,Z3322,Z3322⟩⟩,⟨⟨Z691,(R Z4817 u26 26),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5717,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6644 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,Z7394,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3874,Z7719,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u20 Z979 20),(R Z5146 u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1955,(R (R Z5864 u112 112) u124 124),Z1955,Z1955⟩,⟨Z2979,Z6831,Z2979,Z2979⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4302 u22 22) u86 86),(R (R Z7830 u104 104) u118 118),(R Z294 u86 86)⟩,⟨Z1320,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1320,Z1320⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨(R Z3224 u118 118),(R Z6985 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨Z1500,(R Z5541 u26 26),Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6448,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7145 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z715,(R Z4857 u124 124),Z715,Z715⟩,⟨(R Z1763 u106 106),(R Z5747 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2719 49),Z6708,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,Z7475,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R Z7746 u118 118),(R u65 Z115 65)⟩,⟨(R Z1071 u86 86),(R Z5177 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),Z5982,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),(R Z6854 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4378 u26 26),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R (R Z5387 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z7019 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4710 u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1542,(R (R Z5571 u26 26) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z6510,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R Z7170 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),(R Z4884 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5801 u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2811 63),Z6736,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3716,(R Z7617 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4160,(R Z7768 u118 118),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1171,(R (R Z5322 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3124,Z6878,Z3124,Z3124⟩⟩,⟨⟨(R u88 Z391 88),(R Z4492 u107 107),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1399 20),(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2361,(R Z6288 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3268 63),Z7060,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5632 u106 106) u107 107),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6576 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3559,(R Z7346 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z761 15),(R Z4901 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,(R (R Z5821 u106 106) u124 124),Z1901,Z1901⟩,⟨Z2855,(R Z6772 u104 104),Z2855,Z2855⟩,⟨Z3765,Z7649,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R Z7667 u104 104),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z5076 u22 22) u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1912,(R Z5827 u107 107),Z1912,Z1912⟩,⟨(R Z2881 u24 24),Z6781,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z4172,Z7783,(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R (R (R Z5327 u22 22) u26 26) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2096,Z6052,Z2096,Z2096⟩,⟨(R u63 Z3140 63),(R Z6883 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4512,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1421,(R (R Z5411 u22 22) u86 86),Z1421,Z1421⟩,⟨Z2366,Z6306,Z2366,Z2366⟩,⟨(R u63 Z3273 63),Z7071,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4791 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R (R Z5648 u112 112) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z6600,Z2594,Z2594⟩,⟨Z3578,Z7352,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,Z7691,(R u65 Z31 65)⟩,⟨Z961,(R Z5114 u26 26),Z961,Z961⟩,⟨Z1934,(R Z5846 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2952 113),Z6819,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z269,(R (R Z4280 u22 22) u86 86),Z7814,Z269⟩,⟨Z1268,(R (R (R Z5346 u22 22) u86 86) u107 107),Z1268,Z1268⟩,⟨Z2155,Z6106,Z2155,Z2155⟩,⟨Z3196,(R Z6939 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z481 u12 12),Z4612,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1482,(R Z5484 u112 112),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6416,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3335,Z7127,Z3335,Z3335⟩⟩,⟨⟨Z703,(R Z4834 u112 112),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5727,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,Z6664,Z2658,Z2658⟩,⟨Z3632,Z7424,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7729,(R u65 Z65 65)⟩,⟨(R u20 Z990 20),(R Z5165 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1972 u104 104),(R Z5872 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2998,(R Z6837 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4310 u22 22) u86 86),(R Z7842 u118 118),(R Z299 u86 86)⟩,⟨Z1330,(R (R (R Z5367 u22 22) u86 86) u107 107),Z1330,Z1330⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨(R Z3229 u118 118),Z6995,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4660 u106 106) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5555 u26 26) u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6468 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z7152 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z720,(R Z4872 u112 112),Z720,Z720⟩,⟨(R Z1788 u36 36),(R Z5789 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6719,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,Z7574,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4036 u112 112),(R (R Z7752 u104 104) u118 118),(R u65 Z128 65)⟩,⟨Z1142,(R Z5187 u112 112),Z1142,Z1142⟩,⟨Z2033,Z5992,Z2033,Z2033⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6861 u118 118),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z353,(R (R Z4408 u26 26) u112 112),Z353,Z353⟩,⟨Z1375,(R (R Z5392 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2350,Z6260,Z2350,Z2350⟩,⟨(R u127 Z3256 127),Z7026,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4728,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1550 u86 86),(R (R Z5581 u26 26) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3515,(R Z7300 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z747 79),(R Z4889 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,⟨(R u63 Z2824 63),(R Z6741 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3735,Z7633,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7672 u104 104),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1922,(R Z5832 u112 112),Z1922,Z1922⟩,⟨(R Z2885 u24 24),Z6789,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),Z4188,Z7793,(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5332 u22 22) u26 26) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6062,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3154 127),(R Z6894 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4526 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R (R Z5415 u22 22) u86 86) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2383,(R Z6322 u104 104),Z2383,Z2383⟩,⟨(R u127 Z3299 127),(R Z7111 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z676,(R (R Z4796 u22 22) u86 86),Z676,Z676⟩,⟨(R u88 Z1647 88),Z5660,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2610 49),Z6620,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,(R Z7360 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z7702,(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z5135,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1938,(R Z5851 u106 106),Z1938,Z1938⟩,⟨(R u113 Z2958 113),Z6823,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7819 u104 104),Z275⟩,⟨Z1283,(R (R Z5351 u22 22) u86 86),Z1283,Z1283⟩,⟨(R Z2159 u44 44),Z6118,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3209,Z6970,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z488 76),(R Z4628 u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1492,(R (R Z5528 u26 26) u112 112),Z1492,Z1492⟩,⟨Z2468,Z6426,Z2468,Z2468⟩,⟨Z3359,Z7133,Z3359,Z3359⟩⟩,⟨⟨Z707,Z4848,Z707,Z707⟩,⟨(R Z1733 u36 36),(R Z5733 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2685 100),Z6672,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3639,Z7441,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3886,(R Z7734 u104 104),(R Z87 u82 82)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5169,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5942,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6841 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4348 u107 107),(R Z7852 u118 118),(R u15 Z314 15)⟩,⟨(R Z1338 u82 82),(R (R (R Z5371 u22 22) u86 86) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2330,(R Z6164 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3237 63),Z7000,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4680 u107 107) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1529,(R Z5561 u26 26),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6482,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7157 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),(R Z4876 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1817 u107 107),Z5793,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2775 u22 22),(R Z6724 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3690,Z7596,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4128 u22 22) u86 86),(R Z7757 u118 118),Z141⟩,⟨(R u88 Z1156 88),(R Z5192 u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2040,Z6006,Z2040,Z2040⟩,⟨Z3084,(R Z6866 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z375,(R Z4448 u107 107),Z375,Z375⟩,⟨Z1383,(R (R Z5396 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2354,Z6270,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7034 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4760,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5600,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,Z7333,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R Z4893 u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,(R Z5813 u112 112),Z1886,Z1886⟩,⟨(R u127 Z2840 127),(R Z6746 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,Z7640,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,Z7682,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5085 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1926,Z5836,Z1926,Z1926⟩,⟨Z2912,Z6807,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4260 u22 22) u26 26) u86 86),(R Z7799 u104 104),(R u65 Z237 65)⟩,⟨Z1248,(R (R (R (R Z5336 u22 22) u26 26) u86 86) u112 112),Z1248,Z1248⟩,⟨Z2141,Z6080,Z2141,Z2141⟩,⟨(R u127 Z3165 127),Z6900,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4590,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,(R (R Z5424 u26 26) u106 106),Z1464,Z1464⟩,⟨(R (R Z2396 u106 106) u112 112),Z6340,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3319,(R Z7116 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z688,Z4805,Z688,Z688⟩,⟨Z1659,(R Z5704 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R Z6632 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3613,(R Z7382 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7715 u104 104),(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z972 18) 20),Z5143,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1942,(R (R Z5857 u107 107) u112 112),Z1942,Z1942⟩,⟨Z2968,Z6828,Z2968,Z2968⟩⟩,⟨⟨Z286,(R (R Z4296 u22 22) u86 86),(R Z7827 u104 104),Z286⟩,⟨Z1315,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1315,Z1315⟩,⟨(R Z2212 u44 44),Z6126,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3216,Z6979,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z499 76),(R Z4636 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1496,(R (R Z5535 u26 26) u106 106),Z1496,Z1496⟩,⟨(R Z2477 u44 44),(R Z6442 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩,⟨⟨Z712,(R Z4853 u107 107),Z712,Z712⟩,⟨(R u100 Z1750 100),(R (R Z5739 u107 107) u112 112),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2707 49),Z6698,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,(R Z7471 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,Z7742,(R u1 Z92 1)⟩,⟨Z1064,(R (R Z5174 u106 106) u112 112),Z1064,Z1064⟩,⟨Z2001,Z5966,Z2001,Z2001⟩,⟨Z3018,(R Z6846 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),Z4368,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R (R (R Z5384 u22 22) u86 86) u107 107),Z1343,Z1343⟩,⟨Z2341,Z6242,Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R Z7014 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4696 u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1536,(R (R Z5567 u26 26) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6494,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,Z7162,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z735 15),Z4880,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5798 u106 106) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2779 u22 22),Z6730,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3703,(R Z7614 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4146,Z7765,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1162 88),(R (R Z5319 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2050,(R Z6024 u118 118),Z2050,Z2050⟩,⟨(R Z3095 u44 44),Z6871,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z379 u24 24),Z4480,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1392,(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),Z1392,Z1392⟩,⟨Z2358,Z6282,Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z7057,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4764 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5626 u107 107),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6564 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3553,Z7342,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z755 79),(R Z4898 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1896,(R Z5818 u106 106),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z6768,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R Z7645 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,Z7686,(R u65 Z27 65)⟩,⟨Z934,(R Z5104 u26 26),Z934,Z934⟩,⟨Z1930,(R (R Z5842 u106 106) u107 107),Z1930,Z1930⟩,⟨(R u113 Z2940 113),Z6815,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,(R (R Z4268 u22 22) u86 86),Z7804,Z247⟩,⟨Z1262,(R (R Z5340 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2145,(R Z6094 u118 118),Z2145,Z2145⟩,⟨Z3186,(R Z6925 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),(R Z4606 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R Z5458 u107 107),Z1478,Z1478⟩,⟨(R (R Z2400 u106 106) u112 112),Z6402,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3324,(R Z7121 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z693,(R (R Z4822 u26 26) u112 112),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5718 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R Z7395 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7720,(R u1 Z44 1)⟩,⟨(R u20 Z980 20),(R Z5158 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1957,(R Z5865 u112 112),Z1957,Z1957⟩,⟨Z2986,(R Z6832 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z295,(R (R Z4303 u22 22) u86 86),(R Z7831 u104 104),Z295⟩,⟨Z1321,(R (R Z5362 u22 22) u86 86),Z1321,Z1321⟩,⟨Z2303,Z6140,Z2303,Z2303⟩,⟨(R Z3225 u118 118),Z6988,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4652 u106 106) u107 107),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1503,(R Z5551 u26 26),Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6454,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,Z7146,Z3397,Z3397⟩⟩,⟨⟨Z716,Z4858,Z716,Z716⟩,⟨Z1765,(R (R Z5748 u112 112) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z6710 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7478,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u106 106),Z7747,(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R Z5178 u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),Z5984,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3036 63),Z6855,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4388 u26 26),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1366,Z1366⟩,⟨Z2345,Z6250,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4712 u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1545,(R (R Z5572 u26 26) u107 107),Z1545,Z1545⟩,⟨(R u113 Z2535 113),Z6522,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z7171,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4885 u106 106) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5802 u107 107),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2814 63),Z6737,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3718,Z7629,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,(R Z4162 u106 106),Z7775,Z194⟩,⟨Z1181,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1181,Z1181⟩,⟨Z2084,Z6032,Z2084,Z2084⟩,⟨(R u63 Z3127 63),(R Z6879 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4496,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1401,(R (R (R Z5405 u22 22) u86 86) u107 107),Z1401,Z1401⟩,⟨Z2362,Z6290,Z2362,Z2362⟩,⟨(R u63 Z3269 63),Z7062,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4785 u22 22) u26 26) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,(R Z5635 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6580,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3561,Z7347,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z762 15),Z4902,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1905,(R Z5822 u106 106),Z1905,Z1905⟩,⟨Z2859,Z6775,Z2859,Z2859⟩,⟨Z3767,(R Z7650 u118 118),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32574 ok32574)
