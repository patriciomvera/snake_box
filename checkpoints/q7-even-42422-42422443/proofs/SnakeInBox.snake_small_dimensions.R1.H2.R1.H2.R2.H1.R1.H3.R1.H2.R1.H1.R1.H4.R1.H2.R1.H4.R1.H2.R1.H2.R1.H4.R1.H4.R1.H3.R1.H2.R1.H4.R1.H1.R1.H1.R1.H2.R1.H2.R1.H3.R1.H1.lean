import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s40024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 765703200144965670) (lf 57349)) (node (lf 990879889489084564) (lf 918841538581725238) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023109831) (lf 1008923975952810030) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564549) (lf 7248535620) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 3178821) (lf 9002839868166017318962) (lf 84122371432583)) (node (lf 3825541159) (lf 1135043458626453624) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 1008919579651063880) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 630578718649188360) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 3195253) (lf 1044943972181000252) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 8855247886883911794712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482323) (lf 666609717040283660) (lf 16443482323) (lf 16443482323)) (node (lf 16443547829) (lf 909801898767892488) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429905047) (lf 107212853018652) (lf 127550597431376) (lf 14429905047)) (node (lf 101717107974297) (lf 1080987066341130268) (lf 101717107974297) (lf 101717107974297)) (node (lf 1567320846287601692) (lf 1004400584847409194) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 114852675792889672658419804) (lf 891789699281633292) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597575) (lf 3490077) (lf 990883183661121574) (lf 1597575)) (node (lf 1319063) (lf 1080971125435793466) (lf 1319063) (lf 1319063)) (node (lf 48933166964745) (lf 7600959377255090946100) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1099000917913403462) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3457359) (lf 9003001997752602951730) (lf 5033517067)) (node (lf 129205167022219) (lf 7379508356586416799760) (lf 129205167022219) (lf 129205167022219)) (node (lf 14765629642) (lf 1117015866581385292) (lf 14765629642) (lf 14765629642)) (node (lf 13577380161132323242088) (lf 747672312182259720) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 3416479) (lf 134148203937852) (lf 5570207763)) (node (lf 4094074901) (lf 8855355973274968883224) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215052822) (lf 122604942622732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 666609717912698892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094462601) (lf 1134996726765027356) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109979) (lf 1135006070465789992) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353229) (lf 1004403883919212594) (lf 16980353229) (lf 16980353229)) (node (lf 1007711) (lf 747678906030800916) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 1098969576329019430) (lf 9463472261)) (node (lf 15100813469) (lf 963882483530252364) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325832) (lf 1008916279908171830) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803303) (lf 14966161488) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5167620109) (lf 3211609) (lf 1044936275599589432) (lf 5167620109)) (node (lf 1433647) (lf 1008926172962832400) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 1135030266030424154) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 828737102253850632) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 819744752043212816) (lf 111057922768964) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 927827290380107804) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900403601495359512) (lf 909808494965243924) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775456441) (lf 8117333081340843999244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361555) (lf 131954482479144) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 927853678659469352) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564941984) (lf 1004411580903374904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 9002812830075578630164) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 93463857627178) (lf 13355901063)) (node (lf 56628540153895) (lf 123159665205334) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 8855337977568157040698) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 134148203995224) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3506535) (lf 1098979471933505592) (lf 5301739535)) (node (lf 1974417) (lf 927825091356852248) (lf 1974417) (lf 1974417)) (node (lf 101553901283135817486237712) (lf 122604673859592) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13724936103172250566708) (lf 1098953083654209544) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537312389) (lf 878297595049787416) (lf 1044943972181147718) (lf 10537312389)) (node (lf 1107986675685277846) (lf 9150422815860589019164) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 120410684874907) (lf 1004403883113906214) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 945832893065166860) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 900827139937992756) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953832472922519257092) (lf 138553498501160) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892547) (lf 122610311200828) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 909808493555908628) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3490067) (lf 801731997163995174) (lf 90119)) (node (lf 270363) (lf 123158390030390) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 1135030263077634094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16376463589) (lf 1004413780866187334) (lf 16376463589) (lf 16376463589))) (node (node (lf 110510650499205) (lf 3293509) (lf 97862440943666) (lf 110510650499205)) (node (lf 57728185999399) (lf 9297843639466133225488) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132727140421) (lf 1008926176720928840) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194319) (lf 6789068426640514777096) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512712200) (lf 3252619) (lf 945866977925742652) (lf 10035389081661512712200)) (node (lf 31339638579221) (lf 1008906382290108440) (lf 31339638579221) (lf 31339638579221)) (node (lf 16376365266) (lf 1004403881369075724) (lf 16376365266) (lf 16376365266)) (node (lf 8121147479) (lf 945830695786921992) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 878301993364799516) (lf 134148204101720) (lf 48929945346057)) (node (lf 136901614297241) (lf 9298275991627431346204) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853197) (lf 1004411579963850794) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245789) (lf 8117477196528920117260) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335443) (lf 3440927) (lf 91264834371622) (lf 1335443)) (node (lf 1269903) (lf 918844286085726280) (lf 1269903) (lf 1269903)) (node (lf 44535120437257) (lf 9298059832039456702516) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 122609103208522) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3211601) (lf 101159633649720) (lf 11476770955)) (node (lf 1053944578863022218) (lf 1008906381753237520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027404) (lf 1008926177123582030) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132188991568) (lf 765686708812726280) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10403094675) (lf 3539325) (lf 1099005860212703292) (lf 10403094675)) (node (lf 101716973740181) (lf 9150512885654113337368) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1004393986301149204) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 747674508521160716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101715631349897) (lf 100066497314856) (lf 101715631349897) (lf 101715631349897)) (node (lf 137451504287898) (lf 123157516566568) (lf 137451504287898) (lf 137451504287898)) (node (lf 9298167940976811278492) (lf 1004411580500721714) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138689183988937637950) (lf 6789167512429386874900) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3162411) (lf 828755793951522858) (lf 1105927)) (node (lf 1319057) (lf 1080976071694614604) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9150503894947532996662) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789388489) (lf 122609640079442) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720901) (lf 3440987) (lf 909828285167910968) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 9150666003643397701648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523156041) (lf 9298276037806919712880) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 8560117987306438590472) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931263069331460) (lf 918841536031588368) (lf 7248412740) (lf 10182836931263069331460)) (node (lf 93696104730989123407757334) (lf 1134992876326158364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 945837291984273428) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185273) (lf 828739301277106188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 138551552344104) (lf 12550627475) (lf 12550627475)) (node (lf 1515681) (lf 1117004865827602472) (lf 1515681) (lf 1515681)) (node (lf 876647) (lf 1004418177973239864) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 828743702544842772) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541129293831) (lf 3473719) (lf 891806191956049962) (lf 22541129293831)) (node (lf 10847144912193109426215) (lf 123159933378650) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8634058124478226456770) (lf 1008923976758116410) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 122610311331932) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3260777) (lf 108856349327420) (lf 9731956875)) (node (lf 11289920815357227335731) (lf 1080947480969150488) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 12470404365078690807826) (lf 122604673957896) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 945830694041976840) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 878301993096364056) (lf 111056580640842) (lf 1237015)) (node (lf 31339772813353) (lf 8855337961075482624028) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 1004411579695415334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 76973062193164) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 963877534721294388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 7379508373079091216430) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 134148203995196) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 909808493958610964) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 828753596807315494) (lf 1106053)) (node (lf 221199) (lf 1116999922186387510) (lf 221199) (lf 221199)) (node (lf 44535120453701) (lf 7896026217641687826484) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1004418178912763974) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 3227975) (lf 1098976173398392882) (lf 7379382255801213173892)) (node (lf 7046766601) (lf 900799095143464976) (lf 7046766601) (lf 7046766601)) (node (lf 51132727140365) (lf 1135030264822464584) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911055) (lf 666607518889443336) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 3449251) (lf 120952453726268) (lf 9731940489)) (node (lf 3557187605) (lf 1008908581313396760) (lf 3557187605) (lf 3557187605)) (node (lf 134155184259220) (lf 1004411577950584844) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130791) (lf 1098953083654438920) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 927848736091652124) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622809) (lf 1116988373152940072) (lf 16711622809) (lf 16711622809)) (node (lf 121510733389981) (lf 122606955659306) (lf 121510733389981) (lf 121510733389981)) (node (lf 1153060609606975708) (lf 76973062357004) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 909818391442309158) (lf 1409359877)) (node (lf 1826959) (lf 963880284506996808) (lf 1826959) (lf 1826959)) (node (lf 57730333810761) (lf 1008919578308886580) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642281) (lf 1098989367538212938) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3195219) (lf 1044936275599523896) (lf 11476885643)) (node (lf 892971) (lf 7527172381168909221904) (lf 892971) (lf 892971)) (node (lf 44535523139599) (lf 9150666037728258162766) (lf 44535523139599) (lf 44535523139599)) (node (lf 1990771) (lf 6789203534629336137736) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 3441023) (lf 108857557303364) (lf 14161207443)) (node (lf 101167217918100) (lf 1080987066072694808) (lf 101167217918100) (lf 101167217918100)) (node (lf 1108007568553853078) (lf 828743701672427540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 747674511205515276) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 828746454143238280) (lf 109964249595944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 900822184887795752) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 1004418177570586674) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 765693307761541140) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 828755797172748330) (lf 4765048839)) (node (lf 1400995) (lf 963883583041880142) (lf 1400995) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 1008926175512969270) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465828) (lf 122609640243282) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 702640716170477700) (lf 3244381) (lf 101160975990840) (lf 702640716170477700)) (node (lf 11745419407) (lf 1008892088638734360) (lf 11745419407) (lf 11745419407)) (node (lf 44535523123217) (lf 666607518017028104) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 891787497708158984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 123156242235408) (lf 7248478276) (lf 10537312403)) (node (lf 101717107859607) (lf 6715425576528734748700) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1004423673115541524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 828739302619283468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 918841538044854318) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1080977167783411752) (lf 565315) (lf 565315)) (node (lf 13060808272824844976194) (lf 6375899196) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018097) (lf 909808493555843092) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40134926016521) (lf 3359035) (lf 93465736773674) (lf 40134926016521)) (node (lf 100617059360903) (lf 131956429054064) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 9150666026733141884986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194661) (lf 127558314983528) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745222795) (lf 3375473) (lf 5906137148) (lf 11745222795)) (node (lf 100617462112403) (lf 7600842268271616311320) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309215443) (lf 122604674023432) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 1098953083654275080) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 111057922883658) (lf 10268893331)) (node (lf 66524279136297) (lf 1008918477186629660) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605901) (lf 122606687289382) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 76971183210508) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 123158390014004) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 1008906383766503470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 111057050353732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 1044916484390387732) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 91264028999718) (lf 1597573)) (node (lf 516111) (lf 927848738104918074) (lf 516111) (lf 516111)) (node (lf 48933703852103) (lf 7527109350565335220276) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 1044943972181205062) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609028) (lf 3244363) (lf 9002920932959310135346) (lf 900803498022609028)) (node (lf 10994736881380318601226) (lf 6641611572038928285712) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 59928551661581) (lf 1008923977966075980) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 747672308961034248) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3187075) (lf 115455969345596) (lf 1204243)) (node (lf 64325524332597) (lf 1008916277894905880) (lf 64325524332597) (lf 64325524332597)) (node (lf 65426915254355) (lf 1004418175020449804) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 666609714691473420) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107210772) (lf 1080953531236483100) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 918833285130780712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 93465736896554) (lf 15101304989) (lf 15101304989)) (node (lf 1056887) (lf 990868891083964428) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 1098969576328790054) (lf 4630618117)) (node (lf 2214797329) (lf 1080973874818842696) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147913) (lf 1117015864970772532) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 14965997648) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3359063) (lf 909828284765208632) (lf 1155085)) (node (lf 892989) (lf 9298059812248247402512) (lf 892989) (lf 892989)) (node (lf 131405532717255) (lf 1117015867252473942) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 7748434226463977652232) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 878285499884830736) (lf 111056043720772) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 810733698323644444) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426882073) (lf 81370236354580) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 7305676342096147333132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378251) (lf 119857706909736) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 918844280247222312) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 1099000916571226162) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 801722102901522452) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 990885382684377130) (lf 13355786375)) (node (lf 827433) (lf 1117005970372755534) (lf 827433) (lf 827433)) (node (lf 113813212455051) (lf 9150666024534118629430) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621449416) (lf 122610311200856) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 918820095354028164) (lf 3162467) (lf 1098979471933440056) (lf 918820095354028164)) (node (lf 1071952929991475342) (lf 810731499300388888) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418129) (lf 1004403881100640264) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936103172250681444) (lf 74772696760328) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537345173) (lf 734172511369134104) (lf 134148204101700) (lf 10537345173)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1098959680724262932) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 76970377838604) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521685) (lf 819754099167117364) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630403) (lf 1117010363385823272) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 122609640030268) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 990873288056471572) (lf 2105585) (lf 2105585)))) (node (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 1044928579286925354) (lf 79791760605864921497911300)) (node (lf 1035927981531652258) (lf 138553498820732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162635) (lf 1008918480139419720) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501005) (lf 5460866824533992112136) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892968591) (lf 3482023) (lf 134148203774012) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 6862999526919656341528) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16309182611) (lf 74774039224328) (lf 16309182611) (lf 16309182611)) (node (lf 16712114357) (lf 891787500258377736) (lf 16712114357) (lf 16712114357))) (node (node (lf 12282159251) (lf 1080971123154092056) (lf 127550328864848) (lf 12282159251)) (node (lf 66524279119897) (lf 9298086840443081441308) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846287716428) (lf 91266713640998) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 68727329366109) (lf 1044912086343778316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 1135014320561684532) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 8855337970971087274030) (lf 127007486189767) (lf 127007486189767)) (node (lf 860261) (lf 6376063044) (lf 860261) (lf 860261)) (node (lf 3375377) (lf 1098959680724205588) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 765703202024013862) (lf 90117)) (node (lf 990879889489084556) (lf 927848737836482614) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151111) (lf 1008926174976098350) (lf 118211393151111) (lf 118211393151111)) (node (lf 958565) (lf 14966161476) (lf 958565) (lf 958565))) (node (node (lf 110510650499207) (lf 3195205) (lf 97861098766386) (lf 110510650499207)) (node (lf 2751782921) (lf 6641512492847125954576) (lf 2751782921) (lf 2751782921)) (node (lf 59929625469003) (lf 8855365006862502707272) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 8559919828922833928200) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389073414974177288) (lf 3277173) (lf 108858899480636) (lf 10035389073414974177288)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 14832787605) (lf 1004384090159480844) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 74772696924168) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7896026202252887867526) (lf 810737553593761820) (lf 134148204101712) (lf 7896026202252887867526)) (node (lf 136901614297269) (lf 1117015863360159772) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305051) (lf 1004403883382341674) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419772) (lf 909804095912099852) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3522845) (lf 1044926379994873894) (lf 1204363)) (node (lf 1319055) (lf 1116994973108994106) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 7896107282434980642868) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 111057050402890) (lf 16577781959) (lf 16577781959))) (node (node (lf 80396297311661228071944203) (lf 3490127) (lf 1044932977333436466) (lf 80396297311661228071944203)) (node (lf 837765199679471754) (lf 7896017190651223769104) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960038027404) (lf 1135030265090900044) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577312605488510992464) (lf 6789167505832317108232) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570453523) (lf 3441021) (lf 120953527566396) (lf 5570453523)) (node (lf 7852236853) (lf 9150503878454858579992) (lf 7852236853) (lf 7852236853)) (node (lf 135804116164807) (lf 1098955282677751820) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1135014318951071772) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260044443) (lf 900819985864507432) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832738461) (lf 122607492366386) (lf 14832738461) (lf 14832738461)) (node (lf 974959) (lf 747678907372978196) (lf 974959) (lf 974959)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 801734196187250730) (lf 10000343173)) (node (lf 10805780625) (lf 981896882039767116) (lf 10805780625) (lf 10805780625)) (node (lf 127556839325832) (lf 8855337975369133785142) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789404873) (lf 134148203995216) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 86321394720907) (lf 3277145) (lf 101162318069816) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 1080987065535823888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998050958) (lf 1117024664016584816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 828737102790721544) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931263069331474) (lf 878301992559493136) (lf 5906235460) (lf 10182836931263069331474)) (node (lf 93694038668630720082395158) (lf 123155771621404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248486395928) (lf 1004413777510744084) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141303956283625) (lf 8560054939110678544396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 136350381572136) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 963882476215304232) (lf 516155) (lf 516155)) (node (lf 140752589668512) (lf 1004413779926663224) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 828743699323617300) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 1044928579018194986) (lf 13356032135)) (node (lf 56627600613383) (lf 1080981571400237142) (lf 56627600613383) (lf 56627600613383)) (node (lf 120410416439435) (lf 9150485882748046737466) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 134155384815704) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3539303) (lf 990893080339775544) (lf 5301723147)) (node (lf 16107552912) (lf 963853888912687128) (lf 16107552912) (lf 16107552912)) (node (lf 12396716465226405969936) (lf 1004411577682149384) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104933028083) (lf 891787497708224520) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147990677) (lf 810737553325326360) (lf 108858899628102) (lf 12147990677)) (node (lf 1107986675685179542) (lf 7527172387765978988572) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003407790235) (lf 122606687060006) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 76971720015884) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 918841538447507508) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681079912863791333380) (lf 1117024657037197352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 127558314950716) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 81369229721620) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3522835) (lf 828753594928267302) (lf 155655)) (node (lf 270351) (lf 1080963977066709046) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 9150666020136072118318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 108858027147334) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 3342661) (lf 990889780730888242) (lf 110511187370117)) (node (lf 57727112241161) (lf 702640709391581200) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 8855419050058031251528) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194287) (lf 666607515668217864) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 3375481) (lf 990902974870536252) (lf 9731956877)) (node (lf 64325255864371) (lf 8855256894083166552088) (lf 64325255864371) (lf 64325255864371)) (node (lf 14765670548) (lf 122604942229516) (lf 14765670548) (lf 14765670548)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 837759151358033948) (lf 1099005860212736104) (lf 31337759285257)) (node (lf 12416622745) (lf 810743593928343592) (lf 12416622745) (lf 12416622745)) (node (lf 16980353243) (lf 909820589593149482) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 909804097791148044) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3473695) (lf 1044926379994939430) (lf 1597587)) (node (lf 1826971) (lf 918844288233209928) (lf 1826971) (lf 1826971)) (node (lf 57730333745221) (lf 1008918478797242420) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1044946171204460618) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3244369) (lf 101160438956088) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 7379535378184181071888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14765629580) (lf 1080987069696573518) (lf 14765629580) (lf 14765629580)) (node (lf 16175194345) (lf 765686709349597192) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 3359103) (lf 134148204101692) (lf 12013707411)) (node (lf 134702591025331) (lf 9298086838244058185752) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951430) (lf 1004396185324437524) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 747674509326467084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 107214597963816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 137451504222362) (lf 1080963973643681832) (lf 137451504222362) (lf 137451504222362)) (node (lf 1826911) (lf 1004413779524010034) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 765693304540315668) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 828755794488393770) (lf 2617319431)) (node (lf 15100813457) (lf 1080976073842098252) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918146) (lf 1008919578443104310) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835899593) (lf 1004423677276291154) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112709673787525) (lf 3473755) (lf 909828285704781880) (lf 112709673787525)) (node (lf 11745452199) (lf 9298275985030361579536) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 122604673818632) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315731) (lf 828737105475076104) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657363) (lf 927848735286345744) (lf 134148203872324) (lf 86321931657363)) (node (lf 101717107957927) (lf 6641611578635998052380) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1004418175557320724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284712) (lf 828739301813977100) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 878301994572759086) (lf 14698111123) (lf 14698111123)) (node (lf 2105529) (lf 1135019264605519912) (lf 2105529) (lf 2105529)) (node (lf 942183) (lf 122607895248952) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 9002839851673342902292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666164741) (lf 3506487) (lf 909820590465564714) (lf 22541666164741)) (node (lf 10847144907794660253702) (lf 123159933640794) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8043708269824413548682) (lf 1080987068354396218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 1098999263142862940) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3309929) (lf 111055641018428) (lf 9731956871)) (node (lf 11289920813158069854226) (lf 1116976278524985368) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12470512451469747699730) (lf 945830694914506760) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 74772696825864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 1044946171204337738) (lf 3691192343)) (node (lf 31339772813337) (lf 9150485866255372320796) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1098955282677465100) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 981883685752750132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 7527082325669036064814) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 134155384815676) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 909808495837659156) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 8560118003799113007142) (lf 1138821)) (node (lf 778267) (lf 1135007172595253302) (lf 778267) (lf 778267)) (node (lf 48933166964805) (lf 1008906384169156660) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 108858027212870) (lf 6912794663) (lf 6912794663))) (node (node (lf 900799099506311300) (lf 3260743) (lf 891810587452407858) (lf 900799099506311300)) (node (lf 10920940896786378440712) (lf 918813493921382416) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928820162573) (lf 9298239987019668127816) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 3473785) (lf 127550328799292) (lf 10805715085)) (node (lf 7852171315) (lf 8855274908481676066840) (lf 7852171315) (lf 7852171315)) (node (lf 16376365204) (lf 76972189941772) (lf 16376365204) (lf 16376365204)) (node (lf 16712130775) (lf 990866692060708872) (lf 16712130775) (lf 16712130775))) (node (node (lf 48932092846089) (lf 963877533110681628) (lf 48932092846089) (lf 48932092846089)) (node (lf 1116994424628740248) (lf 819754091852234792) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 139103053766813) (lf 1004418177033715754) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468946140) (lf 1098955282677628940) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 73733) (lf 3195173) (lf 91265371340838) (lf 73733)) (node (lf 999887088542466190) (lf 981894683016511560) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 48933703852041) (lf 1008923976355463220) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 1099000918181838922) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624369291) (lf 3277139) (lf 101162318004280) (lf 13624369291)) (node (lf 7315365931) (lf 1008916277358034960) (lf 7315365931) (lf 7315365931)) (node (lf 61028197556295) (lf 1008926177660452950) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 801715504489578504) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013756563) (lf 3473791) (lf 1044943972181000260) (lf 12013756563)) (node (lf 134152768102578) (lf 1117015863091724312) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798001593970114710) (lf 1004403881905946644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 6789167508031340363788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302635278472) (lf 112163272884264) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 918836583665713192) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 122607492595762) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 801722101559345172) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 93463052255274) (lf 9597689991)) (node (lf 1466531) (lf 123159128072270) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 1080987068085960758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461640) (lf 1098993765584724050) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7526974222789667537028) (lf 3277149) (lf 990893079265935416) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 8855139800492854706200) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 909801896486076424) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 123158389719056) (lf 134148203937860) (lf 12147925139)) (node (lf 135802102669479) (lf 7379508363183486566428) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 1044916484390510612) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 828739303156154380) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 963877534318641198) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1117005965339246632) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 14965833788) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 81369229656084) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 1098971775352045610) (lf 40134926082057)) (node (lf 127005875364007) (lf 131956429316208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 9298276008120105762874) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1099005860212703327) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3408241) (lf 120952453627964) (lf 13892706443)) (node (lf 102816485367955) (lf 1008901984243531800) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430134419) (lf 990866691188293640) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 891787498379329544) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268893319) (lf 981891931351760920) (lf 990902975944425546) (lf 10268893319)) (node (lf 66524279136281) (lf 8855355975473992138780) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 1004423674323501094) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 945832893065232396) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 1080962877555081268) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 1008908582789791790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 14965932100) (lf 1876069) (lf 1876069)) (node (lf 3391755) (lf 81371108868116) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 891803990382575654) (lf 1138823)) (node (lf 778255) (lf 123157785894970) (lf 778255) (lf 778255)) (node (lf 57729796874311) (lf 1008908583192444980) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 108858899685446) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3490125) (lf 1098976173398556722) (lf 1138699)) (node (lf 102816082649227) (lf 7527055287578597376016) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468941) (lf 9150548943038434689100) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856946281) (lf 747672310303211528) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 3219847) (lf 1098993765584617532) (lf 1543675923)) (node (lf 3825639445) (lf 9150485864056349065240) (lf 3825639445) (lf 3825639445)) (node (lf 48934106587159) (lf 122604942458892) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 666609715228344332) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107210760) (lf 1080971123422527516) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 927840484519739432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218701) (lf 122606955888682) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056879) (lf 1044912086612508684) (lf 1056879) (lf 1056879)))) (node (node (node (lf 172037) (lf 3162407) (lf 1044926379995103270) (lf 172037)) (node (lf 10805813401) (lf 1117002671837872200) (lf 10805813401) (lf 10805813401)) (node (lf 15570903238) (lf 1135030263480287284) (lf 15570903238) (lf 15570903238)) (node (lf 108807751456828358694338600) (lf 120952655151184) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946296333) (lf 3424599) (lf 101160439021624) (lf 1946296333)) (node (lf 892941) (lf 1008918476381323280) (lf 892941) (lf 892941)) (node (lf 113813078204559) (lf 1135030265761988694) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 801715506368626696) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 878287698908119056) (lf 945866977925742660) (lf 1220629)) (node (lf 134152768102548) (lf 837755296490520604) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526426767385) (lf 122605479165972) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955257345633878072) (lf 765688907835981836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 15033720872) (lf 3959660571) (lf 3959660571)) (node (lf 4094074909) (lf 123158724673576) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 122607895019576) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023647) (lf 7748434233061047418900) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 1044928579018129450) (lf 11208351879)) (node (lf 1315106070263562244) (lf 1135020368882270286) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 129207314784459) (lf 9298276005921082507318) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 127550328922200) (lf 1925227) (lf 1925227))) (node (node (lf 918820095555379332) (lf 3195235) (lf 945857084065988664) (lf 918820095555379332)) (node (lf 1433745) (lf 819738698689347608) (lf 1433745) (lf 1433745)) (node (lf 62127843385361) (lf 74771019038728) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936103172250681396) (lf 990866690986704904) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 99516071190661) (lf 878287699444989976) (lf 909835983628353606) (lf 99516071190661)) (node (lf 135801968320663) (lf 1008906382558543900) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 1099000914557960212) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 891789696731414540) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 878301994975412276) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 123159932780584) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 6376063036) (lf 1876131) (lf 1876131)) (node (lf 2105569) (lf 1044916484390223892) (lf 2105569) (lf 2105569)))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 828760191998033970) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 138553499082876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 8855355999663247949896) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 6124949611188743929864) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 909835981346619452) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 7379508360984463310872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361377491) (lf 122604674187272) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 9002902895471056437256) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 7248478288) (lf 14429642899)) (node (lf 66524279021593) (lf 1008923974744850460) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567303803656044572) (lf 122606687453222) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 68727329366077) (lf 76973062258700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 837769597188259894) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986823) (lf 1008918478394589230) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852630117) (lf 14965997636) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 9003056024455457079316) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3358995) (lf 8560054953404329705510) (lf 155653)) (node (lf 990878240020267148) (lf 981884785264377910) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489772093634) (lf 1080987067549089838) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 827461) (lf 134148203995204) (lf 827461) (lf 827461))) (node (node (lf 110511187370119) (lf 3227973) (lf 909824986230259762) (lf 110511187370119)) (node (lf 7046766631) (lf 7526956208386795044880) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688525) (lf 1008923977697640520) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 630578721870413832) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728588) (lf 3309941) (lf 1098987168514752572) (lf 10035389081661512728588)) (node (lf 33538930286643) (lf 7527091320773662916632) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443400341) (lf 1004393985764278284) (lf 16443400341) (lf 16443400341)) (node (lf 2023543) (lf 1044909887320621064) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 878300893853155356) (lf 127550597431384) (lf 1253401)) (node (lf 12416639129) (lf 1135030261869674524) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218715) (lf 122606955495466) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 7748542315054057996300) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3359007) (lf 91266713354278) (lf 1335435)) (node (lf 1826977) (lf 1135009371618508858) (lf 1826977) (lf 1826977)) (node (lf 48933703852101) (lf 1008916279773954100) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 122609103142986) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3539279) (lf 9003056040948131495986) (lf 9597722763)) (node (lf 1053944579064422562) (lf 1008905282241593360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758972044) (lf 9150666036628746534988) (lf 13758972044) (lf 13758972044)) (node (lf 13577380161132323242064) (lf 765686707470549000) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 82814444134824463330082835) (lf 3473789) (lf 1098999263142838332) (lf 82814444134824463330082835)) (node (lf 7852171285) (lf 1008919576429838360) (lf 7852171285) (lf 7852171285)) (node (lf 118211661586583) (lf 1099000914021089292) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 6789149493632830849036) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 101715631349909) (lf 98966985670696) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816283967642) (lf 918834384642424872) (lf 102816283967642) (lf 102816283967642)) (node (lf 16980353181) (lf 97862910771250) (lf 16980353181) (lf 16980353181)) (node (lf 974943) (lf 8117315071340380995604) (lf 974943) (lf 974943)))) (node (node (node (lf 10000375941) (lf 3457321) (lf 801734198066298922) (lf 10000375941)) (node (lf 1319065) (lf 123158993854540) (lf 1319065) (lf 1319065)) (node (lf 15570903176) (lf 9150485880549023481910) (lf 15570903176) (lf 15570903176)) (node (lf 136904835915977) (lf 134155384815696) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787531) (lf 3342681) (lf 891813886658396216) (lf 112709673787531)) (node (lf 11142328850567594852390) (lf 1117015862554853392) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998018190) (lf 1135039062526099568) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 828737103596027912) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836929063844724740) (lf 900827137522073616) (lf 120952453726276) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 1080949679992406044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 81370236452884) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 765688909715030028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550643867) (lf 136352529055784) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 123158993141800) (lf 516151) (lf 516151)) (node (lf 843877) (lf 101161445752888) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 828743699860488212) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 93465736675370) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 1117010368419266646) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 9298059835337991585850) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 1044956066809110620) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3178857) (lf 1044936275868319800) (lf 5301723143)) (node (lf 1466419) (lf 981868287690604568) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 909801897895477256) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 909801896486141960) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147925125) (lf 878300893584719896) (lf 1098987168514900038) (lf 12147925125)) (node (lf 1107986125593821334) (lf 7600959364060951412764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 91265841004582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 990868890009960460) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 927848737702264884) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 1135039055815114792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 7248535612) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 81369766592532) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 828753595465138214) (lf 155659)) (node (lf 778273) (lf 1080971125167358006) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 7379517383576880857140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 122608834707526) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187435657) (lf 3162439) (lf 1044932977064640562) (lf 110511187435657)) (node (lf 3825541129) (lf 1008892088101863440) (lf 3825541129) (lf 3825541129)) (node (lf 44535388872717) (lf 1080987069293920328) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 666607516205088776) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3408249) (lf 111057922768956) (lf 9731956873)) (node (lf 4094074931) (lf 9150404799263056248856) (lf 4094074931) (lf 4094074931)) (node (lf 134155184259220) (lf 76972189843468) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986667575) (lf 1044909887320686600) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 900827138327379996) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622837) (lf 927837185984806952) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 1004413778987139114) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 76971720179724) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 91266713419814) (lf 7158066364012550996100)) (node (lf 1237135) (lf 927851487487967304) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 8855355988668131672116) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243881) (lf 111057922941002) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3260753) (lf 101160975827000) (lf 11476787339)) (node (lf 499755) (lf 1008908580776525840) (lf 499755) (lf 499755)) (node (lf 1695823) (lf 1117015866715603022) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 8560054936911655288840) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161191059) (lf 3383707) (lf 909835981346619460) (lf 14161191059)) (node (lf 134702322573461) (lf 1008923974476415000) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 801722103908155412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 8117315066942334484492) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 720660063086346376) (lf 102265520603176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126002723126591642) (lf 1116992771199516712) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778331) (lf 97862910869554) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 765693305882492948) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 828755795293700138) (lf 4764803079)) (node (lf 1843361) (lf 1117004870861127756) (lf 1843361) (lf 1843361)) (node (lf 99739700883462732043010058) (lf 1008923976489680950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803273) (lf 1044950569250971730) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112710479126669) (lf 3490139) (lf 909828287046959160) (lf 112710479126669)) (node (lf 11745452175) (lf 702645107438092312) (lf 11745452175) (lf 11745452175)) (node (lf 44535523155985) (lf 122608834625599) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 9002839845076273135624) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190675) (lf 963877532305375248) (lf 115455969345604) (lf 99516071190675)) (node (lf 101717107957911) (lf 1008901984511967260) (lf 101717107957911) (lf 101717107957911)) (node (lf 104575551798932480008470554) (lf 81370236518420) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360888) (lf 7305739392490930634764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 878304193596047406) (lf 12550627467) (lf 12550627467)) (node (lf 17181376672) (lf 981897974504865832) (lf 17181376672) (lf 17181376672)) (node (lf 843843) (lf 122607895412792) (lf 843843) (lf 843843)) (node (lf 17249050849) (lf 81368424349716) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 93464394596394) (lf 22541666230281)) (node (lf 10847144912192706764806) (lf 1080983770423492698) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634004080183119200394) (lf 1117015865373425722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126030764498567338) (lf 1099000919389798492) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3244397) (lf 5369266236) (lf 11745239183)) (node (lf 11289920815357093109778) (lf 1134990677302902808) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470512453668770955282) (lf 1004418174752014344) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 1044909887320522760) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838675991) (lf 918823944382414872) (lf 111057922818122) (lf 5838675991)) (node (lf 66524279136309) (lf 9298059818845317169180) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 122606687223846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 891789696731480076) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 981891933230809140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768226848834) (lf 1008905284254859310) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 108858027065412) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 81369766690836) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 828753598149492774) (lf 1204357)) (node (lf 188431) (lf 1135014320695902262) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 9297978767246163886132) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 122608834773062) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 900803497552822404) (lf 3342663) (lf 97863783186482) (lf 900803497552822404)) (node (lf 1400875) (lf 123154966315024) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 1008919579919499340) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 6272640657369000624136) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715081) (lf 3506553) (lf 7248412732) (lf 10805715081)) (node (lf 64324987412501) (lf 9150422813661565763608) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 122604942393356) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 1044909887589253128) (lf 16712130743) (lf 16712130743))) (node (node (lf 84626873552489231146975240) (lf 123156242333724) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 837768490630152232) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 122606955724842) (lf 15101305037) (lf 15101305037)) (node (lf 139105000128732) (lf 945832894810177548) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 1044926379995037734) (lf 4630585349)) (node (lf 2214830105) (lf 123158725419080) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874249) (lf 1008926175378751540) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 115455096930384) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3293523) (lf 1098979471933276216) (lf 13624500363)) (node (lf 7315218445) (lf 8855337954478412857360) (lf 7315218445) (lf 7315218445)) (node (lf 43435743043599) (lf 9150566962934502342742) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 801715505026449416) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161240211) (lf 3506559) (lf 108858899480644) (lf 14161240211)) (node (lf 1098979476296319124) (lf 1135030261601239064) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882121) (lf 81370236289044) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950812216) (lf 765688906493804556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 828750302635262088) (lf 113262784528424) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094124061) (lf 927843783054671912) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 1004423675128807474) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 801722102096216084) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 93463857561642) (lf 10134560903)) (node (lf 434217) (lf 123159128334414) (lf 434217) (lf 434217)) (node (lf 120410416455883) (lf 1117015865104990262) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 1099000918718709842) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918813498284261508) (lf 3318163) (lf 1044936275599687736) (lf 918813498284261508)) (node (lf 131403384971431) (lf 9150287705672744402968) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 1004393985495842824) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528306159669) (lf 74772159889416) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 86321931657349) (lf 1080971122617221136) (lf 120953527566404) (lf 86321931657349)) (node (lf 135802102669463) (lf 7527082315773431414812) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139091) (lf 81371108990996) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968632) (lf 8560117989505461846028) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1286173) (lf 123156980588590) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1135020364117164072) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 122608834625596) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 945837291111677972) (lf 2105593) (lf 2105593)))) (node (node (node (lf 79790579942186610048679940) (lf 3440955) (lf 93465736839210) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 136354475565176) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388921925) (lf 7600977402648716738632) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 134148204101727) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222791) (lf 3441009) (lf 127550328700988) (lf 11745222791)) (node (lf 133603213615283) (lf 8855220865286147522584) (lf 133603213615283) (lf 133603213615283)) (node (lf 16309248211) (lf 1004423672310235144) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 891787498916200456) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282175639) (lf 123156242300952) (lf 1044946171472969802) (lf 12282175639)) (node (lf 31339638497305) (lf 1008919576698273820) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 1044926379995160614) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 76971720081420) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 88521223348365) (lf 1080971125033140276) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 7527172397661583638574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 115455096930372) (lf 7852597349) (lf 7852597349)) (node (lf 3440907) (lf 1098959680724140052) (lf 3440907) (lf 3440907))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 91264834306086) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 123158390063162) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535120453641) (lf 8855274923874838855732) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 122608834936902) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3359055) (lf 97863783350322) (lf 2885804043)) (node (lf 129205167055019) (lf 1008901983706660880) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114947084) (lf 1008926176989364300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 747672310840082440) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111379) (lf 3375485) (lf 127550328864828) (lf 1812111379)) (node (lf 7852204085) (lf 7896125281440327368728) (lf 7852204085) (lf 7852204085)) (node (lf 65426915254295) (lf 1044912086343999500) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 7453151215494289850380) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 1116982328255512604) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 123157382332456) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890863261) (lf 1098971775352168490) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056863) (lf 1098955282677858316) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 91266713583654) (lf 4630683653)) (node (lf 10805813393) (lf 1135017070347386952) (lf 10805813393) (lf 10805813393)) (node (lf 13490503816) (lf 9298239976024551850036) (lf 13490503816) (lf 13490503816)) (node (lf 108807751488355205487591464) (lf 127550328922192) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42333143965709) (lf 3539287) (lf 101160975892536) (lf 42333143965709)) (node (lf 7315365901) (lf 1008919575892967440) (lf 7315365901) (lf 7315365901)) (node (lf 131405532717199) (lf 1080987070501879898) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 801715507710803976) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465171) (lf 89619861667856) (lf 111056580591684) (lf 29139004465171)) (node (lf 1499191) (lf 900805692213231644) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510664) (lf 891794096455729172) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905775554793) (lf 7748398199865981878284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 15033983016) (lf 6107144219) (lf 6107144219)) (node (lf 8389107765) (lf 1117002666804314152) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095008) (lf 101161445654584) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958111) (lf 801722103438393364) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 93465736609834) (lf 13355835527)) (node (lf 1368103) (lf 981902379597906006) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 7600959380553625829434) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 7248535640) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3309923) (lf 1044936275599753272) (lf 1171471)) (node (lf 1974447) (lf 900803493189976088) (lf 1974447) (lf 1974447)) (node (lf 12396716465226540220488) (lf 122604673794056) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13724918087124272316468) (lf 1044909887320457224) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10268876933) (lf 89620398538776) (lf 108857557385286) (lf 10268876933)) (node (lf 828762948696850582) (lf 7379535384781250838556) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003542139035) (lf 1004396186532397094) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 909804095509331980) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 837768497676632116) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 131956428636200) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 14965997628) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 81371108704276) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014209030) (lf 3350935) (lf 828760193340211250) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 1135039058432458864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688581) (lf 9150503904843137646664) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 6272523563778688778248) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3539313) (lf 108857020432444) (lf 1187857)) (node (lf 8929043885775664726162) (lf 7527082313574408159256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120410953375891) (lf 1098953083654496264) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461493) (lf 909801896888844296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 1135014318682636312) (lf 134148203937872) (lf 12282159239)) (node (lf 11511025036863824265240) (lf 9298122869240100470812) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12839492372788972978204) (lf 1098969576328912934) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329235005) (lf 1098955282677530636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 720662262378037388) (lf 878304194132918326) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023060679) (lf 9150503890549486485550) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 120952655151172) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 1098959680724369428) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 548869) (lf 3424531) (lf 765703203366191142) (lf 548869)) (node (lf 990879889489035404) (lf 123157517459510) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7896134315035445444742) (lf 1117015864568119342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443580645) (lf 134155384815684) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3260741) (lf 97861904072754) (lf 84122371432581)) (node (lf 31338833174537) (lf 1008889889078575120) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710733) (lf 8855401035659521736776) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 6567707497755597504520) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3342709) (lf 111056043720764) (lf 10035389081661512728584)) (node (lf 3825639475) (lf 7600878297068635340824) (lf 3825639475) (lf 3825639475)) (node (lf 16443482261) (lf 1004400582834143244) (lf 16443482261) (lf 16443482261)) (node (lf 8121147495) (lf 74774039101448) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 819744752848519196) (lf 1099005860212703320) (lf 48929945346069)) (node (lf 16711622839) (lf 9150666010240467468316) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977949) (lf 93464864260138) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672121417788) (lf 909804096448970764) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1098969576328626214) (lf 1597579)) (node (lf 1269911) (lf 1135014320964337722) (lf 1269911) (lf 1269911)) (node (lf 57729796874309) (lf 8855337974269622157364) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1004418179181199434) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3178833) (lf 1098976173398786098) (lf 10403029131)) (node (lf 1053937981793255562) (lf 9297969740255699828752) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120960038027404) (lf 1008923978100293710) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132323209296) (lf 765686708007419912) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10134659219) (lf 3506557) (lf 127550597431356) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8855364980474223640600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 747678908379611156) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 747674507984289804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 101715094446217) (lf 107214463729704) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451504287914) (lf 927841584031383592) (lf 137451504287914) (lf 137451504287914)) (node (lf 139103053652125) (lf 122607492431922) (lf 139103053652125) (lf 139103053652125)) (node (lf 909407) (lf 8560036929110215540756) (lf 909407) (lf 909407)))) (node (node (node (lf 81373256810629) (lf 3522857) (lf 801734199408476202) (lf 81373256810629)) (node (lf 15100813465) (lf 123158994116684) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1008918478931460150) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 115455096979538) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112710479093899) (lf 3391835) (lf 891813887195267128) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 1135030261064368144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 1135043460572610680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 828737104132898824) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931262867980292) (lf 918823943845543952) (lf 127550328799300) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 1116978477548240924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 122605479264276) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 801717703512834060) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 138549404860456) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 1080976068271767592) (lf 516143) (lf 516143)) (node (lf 942181) (lf 122607895183416) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 828743700665794580) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3424567) (lf 891806190077001770) (lf 1122313)) (node (lf 10846928735012546469894) (lf 1135024766928781398) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129207314768011) (lf 1008919578711539770) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 120953527591004) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3211625) (lf 1098979471933669432) (lf 5301985295)) (node (lf 32439284441139) (lf 123155503185944) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668972421186) (lf 74773166686216) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641320629) (lf 74772159954952) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6641530511650192507012) (lf 819744752580083736) (lf 1044943972449714246) (lf 6641530511650192507012)) (node (lf 1515577) (lf 1008916278163341340) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 122606687125542) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 1044912086343712780) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 963869287243235380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512599404548) (lf 1135043453861691432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 14966161468) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 81371108769812) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293461) (lf 828753596270444582) (lf 9518817189505810874372)) (node (lf 221207) (lf 1116992774085738550) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 7527091336166825705524) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 945864779774967878) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 3211591) (lf 97863783120946) (lf 684626317392527492)) (node (lf 7046897705) (lf 810727101253877776) (lf 7046897705) (lf 7046897705)) (node (lf 59929625501773) (lf 1117015866312949832) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943791) (lf 666607517010395144) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 3424633) (lf 5906235452) (lf 88520417976457)) (node (lf 64325524299827) (lf 7600896311467144855576) (lf 64325524299827) (lf 64325524299827)) (node (lf 16376283284) (lf 122604942295052) (lf 16376283284) (lf 16376283284)) (node (lf 16712130803) (lf 74774039166984) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846101) (lf 918841536836894748) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614280857) (lf 123156979630120) (lf 136901614280857) (lf 136901614280857)) (node (lf 139103053766861) (lf 93464864358442) (lf 139103053766861) (lf 139103053766861)) (node (lf 140754468946164) (lf 990868890010124300) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1089541) (lf 3522847) (lf 891803992932794406) (lf 1089541)) (node (lf 1826967) (lf 963880282359513160) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 122609103372362) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3162451) (lf 990893079265771576) (lf 13624270987)) (node (lf 352269) (lf 9297996761853464100880) (lf 352269) (lf 352269)) (node (lf 44535523139655) (lf 1135030265225117774) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541480) (lf 765686710691774472) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013723795) (lf 3408255) (lf 108857020432452) (lf 12013723795)) (node (lf 134702591025301) (lf 1008926173499703320) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 1004400583371014164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 8560036924712169029644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 828750302635278484) (lf 107214866432040) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4094124085) (lf 1135007169977434152) (lf 4094124085) (lf 4094124085)) (node (lf 778327) (lf 122607492530226) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 765693306419363860) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3522861) (lf 828755795830571050) (lf 2617368583)) (node (lf 1368227) (lf 1135019269370642508) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 8855401025763917086774) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 115455969452114) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112710479093893) (lf 3539291) (lf 945857082321141816) (lf 112710479093893)) (node (lf 16040452267) (lf 6862891440528599253016) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 630578720997998600) (lf 62127843434569) (lf 62127843434569)) (node (lf 16309182643) (lf 74771354583048) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876947) (lf 981891930814890000) (lf 127550328864836) (lf 10268876947)) (node (lf 135802102669491) (lf 9150368772665060474908) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 122605479329812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 7453313345080875483148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 900827139535339566) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 123159127375912) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 1099000916973879352) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 891794094777925652) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3326265) (lf 1044928579018293290) (lf 40133852274697)) (node (lf 10847144912193109417990) (lf 1135026965952036954) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058123378647646346) (lf 1135030263882940474) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194667) (lf 127550597431391) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892722831) (lf 3285391) (lf 115454224400444) (lf 13892722831)) (node (lf 102816619602099) (lf 6641611576436974796824) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698602707) (lf 74773166751752) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 74774039003144) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 918841536568459288) (lf 945866979670638666) (lf 5838921751)) (node (lf 31339772715033) (lf 7600977378459460927516) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1004418176765280294) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 909804095509397516) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 123157383241780) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 9297969756748374245422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1597603) (lf 122608834625604) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 990873288056635412) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 9002839861568947552294) (lf 1335429)) (node (lf 778263) (lf 918836589504331834) (lf 778263) (lf 778263)) (node (lf 40136939708425) (lf 7379535397975390371892) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 990900776048754758) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609030) (lf 3162443) (lf 1098976173398458418) (lf 900803498022609030)) (node (lf 3959808043) (lf 1116971880478474256) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 8855365009061525962828) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855513644349823500462) (lf 6789149491433807593480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720655664502898824) (lf 3539321) (lf 134148203872316) (lf 720655664502898824)) (node (lf 4094107701) (lf 7527172385566955733016) (lf 4094107701) (lf 4094107701)) (node (lf 48934106587207) (lf 945832893937762316) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 1098953083654602760) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054144109948558278664) (lf 123158389817372) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665770) (lf 900818886352863272) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 990885382885965866) (lf 16980386013) (lf 16980386013)) (node (lf 140754468896988) (lf 76973062422540) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 106501) (lf 3309861) (lf 91266713518118) (lf 106501)) (node (lf 2214830097) (lf 123158725681224) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745161) (lf 1080987067951743028) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 122609640030288) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 891813885987291192) (lf 7453250302387237781643)) (node (lf 499725) (lf 9150485859658302554128) (lf 499725) (lf 499725)) (node (lf 100949364644900102929465358) (lf 1080987070233444438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 7305712368694143107080) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3539327) (lf 1098987168514752580) (lf 14161436819)) (node (lf 1098979476296319124) (lf 9298275989428408090648) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106505241) (lf 122605479100436) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643491687329514818043960) (lf 765688907030675468) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 117658683621416) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 123157785034792) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 122607492759602) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 7305712375291212873748) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 93464394432554) (lf 11208302727)) (node (lf 335877) (lf 1080977173353726030) (lf 335877) (lf 335877)) (node (lf 129206509478091) (lf 1135030263614505014) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465800) (lf 120952655151192) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 918820095555379338) (lf 3514795) (lf 101162318168120) (lf 918820095555379338)) (node (lf 131403384971407) (lf 9297861658262689251352) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388905489) (lf 1004400582565707784) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867061) (lf 945830694041911304) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339658901) (lf 1135014318145765392) (lf 127550597431364) (lf 99516339658901)) (node (lf 100617327796375) (lf 1008905283046899740) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 122605479493652) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 828739304498331660) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 123158389964846) (lf 51129237069845) (lf 51129237069845)) (node (lf 680003) (lf 123159664312360) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 6375997500) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 81369766526996) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79791760533807327459983364) (lf 3473723) (lf 990885383758381098) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 136354475827320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140427) (lf 7896125307828606435400) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194637) (lf 134155384815724) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892706439) (lf 3457393) (lf 7248314428) (lf 13892706439)) (node (lf 133603213631667) (lf 6715425574329711493144) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569875) (lf 1044909887320743944) (lf 14698569875) (lf 14698569875)) (node (lf 136905641205941) (lf 8560181037701221892104) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429659287) (lf 123158389784600) (lf 1044950569250865232) (lf 14429659287)) (node (lf 66524279119913) (lf 8855364982673246896156) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 1044957720237375526) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558125) (lf 990868890010025996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506840682645) (lf 1135006073083625524) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 1008916279371300910) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258181) (lf 122609640030276) (lf 7047258181) (lf 7047258181)) (node (lf 3490059) (lf 81371108933652) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 91265371176998) (lf 1335431)) (node (lf 1319067) (lf 1080966176089964602) (lf 1319067) (lf 1319067)) (node (lf 57730333745223) (lf 7527172400960118521908) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1098987168514957382) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3408207) (lf 1098976173398622258) (lf 5033287691)) (node (lf 129204361715851) (lf 6715425569931664982032) (lf 129204361715851) (lf 129204361715851)) (node (lf 121509793849485) (lf 1080987069562355788) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279995991999184976) (lf 8560036922513145774088) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3422724115) (lf 3391869) (lf 7248478268) (lf 3422724115)) (node (lf 64325255864341) (lf 1008918476918194200) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 76973062479884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 666609716033650700) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462613) (lf 1116999920441557020) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109995) (lf 1080962874132037672) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 1099000916034355242) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 6567788569145960087572) (lf 1007727) (lf 1007727)))) (node (node (node (lf 565253) (lf 3326247) (lf 1044926380263669798) (lf 565253)) (node (lf 1319069) (lf 927853686511222860) (lf 1319069) (lf 1319069)) (node (lf 127556839325832) (lf 7527172402059630149686) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807751488355205353373736) (lf 7248535632) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5167521805) (lf 3178841) (lf 990893079265837112) (lf 5167521805)) (node (lf 1351139265865924620) (lf 1008923973939544080) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1071978770998051014) (lf 1117015867520909402) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 9002812823478508863496) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 810737552788455440) (lf 990902974870536260) (lf 29139004497941)) (node (lf 31339772796967) (lf 918820090991149084) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549287205854838808) (lf 1004411578487455764) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905775554745) (lf 765688908372852748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 131952334995496) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 1135017065582231592) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 122607895085112) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153058960071049438) (lf 8560090972305744085012) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1098971775351881770) (lf 11208417415)) (node (lf 30239724216359) (lf 123159664943190) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243915) (lf 1008916280176607290) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 14966161496) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3424615) (lf 101162318233656) (lf 3154255887)) (node (lf 16174669969) (lf 918817891967893528) (lf 16174669969) (lf 16174669969)) (node (lf 12396576851988690042896) (lf 74773166587912) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13724936101522781798452) (lf 74774038937608) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147957909) (lf 107212584583192) (lf 1044943972181082182) (lf 12147957909)) (node (lf 1107986675685277862) (lf 1008908581581832220) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407855819) (lf 1004400584578973734) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 76971183144972) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 878304193998700596) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512800755778) (lf 136354475212840) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990887) (lf 120952655151164) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1098959680723976212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 828760195219259442) (lf 79791760605869320014209028)) (node (lf 8486322024707295297670) (lf 1135039060579942512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 9298077857433082495048) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 6789032397843495747592) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3178869) (lf 108857557303356) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 1008905282778464280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 1099000913752653832) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 909801897425715208) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 89620666974236) (lf 120953527566416) (lf 14429642887)) (node (lf 12416639157) (lf 1008926173768138780) (lf 12416639157) (lf 12416639157)) (node (lf 12839492372788972978204) (lf 1099000915765919782) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68726792364093) (lf 7453376395475658784780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117288054694580748428) (lf 900827140072210486) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118210990497927) (lf 1008919577906233390) (lf 118210990497927) (lf 118210990497927)) (node (lf 893029) (lf 127550328922180) (lf 893029) (lf 893029)) (node (lf 3457297) (lf 6789167522324991524902) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p40024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf92979c12125714bc6303865125df177c38148439222210a433c91110cd4bb697386dca5d71b74974c3e525cf222448252e5823e4ae2971c2cd015a0a9a970d23110814b7e4078904a5bb018c313840c8ebf094c3b2875f06014b6e07a80f100590f961e883e4a5b31784010827aa5af1c5496ac17506c116fe2cb85bea5a71d8c2c98790a5a305dc95a482390fe208a967c24303554b363b283a6a5970a741d352c98c3a1952963c6870d0a17c2962c17506b9243e488890ea587187432852c180ae4afe021808ea57b0b2c1524ad595aa0ed458a52bb8f5a1ecc3c652b987a200f40a2926707c94ade1ee850ea56b16dc38d83fd0a614ace1ed866b0be14ac602280989f4b187416e86509e5b3e9479681db20414abe2f0802104f94ab612385bea5570064010808ea5534a7c95052a7803a023a952c301005a0a6c0e683aaa5471ebc3c952a180ae09f294fc6250c421efa94ec765075148463e59210a5371f3c1e6529991d61fbe46a87eea52f090c0d9529586c605d40be8094a527093c30e8278a36f09141e64851a36e2142948c0df05914a3e3b283aaa51b0714101528b8cd602d415452898f861b5c3c252878bee18ea942c6930d1e17c22e1c7d70b854a0e941914f084644c2941c42f082e4582940cac501762e0a93fc53b190949ee29c8537191d3e267c4927b1eee11fc7cc527b9f1249ec23e8f7aa4fb10bc2fb83e4a4f7120c7c4cf8b1f1212547b752798f661eac3a952778f8a1e1293ac1770a5d1216242848122a949ce01c83e6a4e3087c11381aca4df1b0c28543e78bfa0f9a444c8d5111149b610f82270365203e46a880ea4d71ab435587bea4d30dec36e52679116204643e8810a4cb17742ef8770a273189c89c52638fb609341e652618f9e1e4a92fc681078e037c163525d8f8a1d6433985710f0e1a9492dc91f124223ca92cc6810cea1a9292bc3d1091617f41f15255a3521f243df525387b216e42db840ca4a31f6c9254fc5832606347e2524f8e821d243df485b9232216a926c6750cee328a925c5b3049a170a924c0ef022d491e14682832019491630185ff22b106d60da91490c02460a0dac5fb0bfa452a0d8c1b1044206d2921c13709fd0d1e1e28346a48300d41f180770fd71fac441523f806a0f8a91ec3d900ba03e4206523b869644e291cd14309323e3291bc0ab08d548d60e381c308d548ce2db91b1005a07041195231925a214240dc921103548be122922d82ee06ca915d1b7113946a63b0875f0be1036e331869681af035c00980da84f7093c13d516d815611b289cc24f23513e0e7c191491ee244e27c1cf83090211fc7c84f83a2da12647c14efd9dce3c1c23f8efca453181c3788650a44f181c3a38650a44b084408252238ec6164c3c95221837a15427b8c48708fe3dc290fc68104be0b22261c5b901f2130a90ec0ab08dd486e3b384f50ad145fe8bf9149092e3e428bfc49509363dc28a2cf8f22fe12648a25219808a470c016521782ea09141c281b2a42b1d740df8398a4271db4908c6850f7d483e2d985990b7d48362da876f0f7d081e367813705f90816102821f040d482e18a811f028d48262fc825aa40f184c02883f2a40b01e4901c8330fd7246c3f55201a1be0ae485651ff895e43423aac7650f7d1d463aa87ad0ea147f63e5878c917322e44968812a3f71f7c4404f539ea6123486843df87a20f7a8fcc2bb1ea547de020811101a947d61e883e6a3e708ec0d751f181a207bc0fa8232a3df044404c48ed921223b28f6c69905c5413e158904e8fc71f8c48186dea3d71c7c0c08360912f225c48c8880a3d3068c0ce8232a3cf180401e83e6a3cb04840a351e38e3e060429751e1828e20d641a880d91de20328efc21d118e248441351dd8e7a1d0c3df51db82da1c240cd873923b3205c46b8914a3af0f140b5870b0692475639c8863125a242a04cc0a901a1025e04c8011012d474e2d985c2a3970f6c8e551d18c3a0d4402f827ca39f47340d28166a39b470c119819f02cd472e33580b508d947263b683a6a38f02a416582a6a38b059c01191c3022603428e1c129024e08ca8e0c5290e41239642d891911fd20ee472883a89871a5426147978b721a5426347958f2a1eac3cb51bf80c200b28d1c253065a468a8dec6b905d520fe2dc84c28fcf1f9c41f51bb85960b8a8dcc7a90d4e24ac8dbc92d11e1223648c88968fbf1f7c44648e592322392424c919109146d60bb823290df1f9c43748b38fc622ca473c60d07e11f863f088e6911f1f8444751b3923220ea003c007000a13aa3ffc8f90ffd46c60bd817f005946be0be8179005946b60b98171005946ae3b181c70ad146a6031827c84330864108875b07361e1c438892d1239469e194812b05f9469605d8100a34704ac36282fca34308841138202a333070c0e3846e86331264875430f838a070c8cc4305a3420c1483e830f21b10c1618c83052135468684390ab0616445a8cec2230452080a8cbc415085e10ac77a5081a10246748cb518fa31e0c5c1839086a33f3d1c1898f6aa33b0c741839090a1030c5c840519b838a0ea28cbd081232d4666095802d0bd60bfa840c323061a42028cbd07b062642d28cac4cf1929464e26b84c91579464626a84cb1901463e83e830d2155463602d805f04650f861e883e09cf300cc01d80371cf1) (ReplayFast.packedGroup 6 0x4e5e3b28792a72b1c5c3df539388924e4634184b6a71f1da41d486c98d921efa9c6c683058d4e2e11f928c906718ec3f08832a7131db41d553878f9a16fa9c2c0df0d0249629c1c7b905b14e0614a925ea6ff06ec9bec75b073546d62db91b4a6f705540a5802ca64b1f349925379819e05840ff5377902a1ff29bac83911154dce91887f88aa31d742248550a6e346bc1b1536f8ede15b29b6c4ef0ad94c8633f9320a6d7011406953698ce61f142bb81bd0eb211243c393390aa14d9e0e8856aa6cb206c41349298f0e208e4118928a6c70aec79d53619e7e0aec83a530b83d24c2c082535f8dd21e329aec5a309554d6e111822d03594d660ba8362a6af18749a9535588aa12829a9c05704f5489691281e8a6a3187413d524b8fae492a9a7c1c70ad54d3633f84b6a697189c20553498b3a4d1e12085bca68b08a408b5343837a15d49a0c7590aa14cfe1488f06a67b15bc2de533b848216642de533990fa249a99bc23b02b207fa99ac45509854cce1f4843ca6631d6c4978681052e4c56478923110e24c5416342198eb61e1c10c891d24620b1a997c24b265b16542e0532b83a21dbc2b546a987ee1302351c6a90f361a8a994c7870f3e1a92993c24b23a54c962cf9316a647130c171532181c212da98fc6070ca94c760dd81e8a63702ac06c53198496170298bc2410b814c56108839aa62749f404953118cfe1a9a987c68305914c3630e92a09007041c40186a6a6171ffc40f53099166221a97fc7590a9d4bf60ac8512a57b23bc46f52a9845a06ca952c24723a54a4603680bb021149f602980550465213e4278928a4e7087446e5259820a1a94401c80311f9490634484c4a47f010406892218036023a908c60125d5482e11d92fca3e3031c01651db8d121aba8ebc3f70a61471e0708106a38b060438f91e309e20d9409b82fea34b04dc36782fea2ff094c9525145808a47127b8c04523e124de12792fe926b093c954493387a24902498c53923b524be3e29258925b0dcc8eb492ba2fe4512187c253061d248611b91a48b7f16cc2df4485890e121248fc49924e5246e01a927c92331d849084911849e4af2484c3c725210f9e1e883e692070f4491f48f98b5a4882473c3d311cd235e23c8f7091ab00f490548cd84a2471a163c3c7058d114e1ea845287db0f4c1f643f387a60fca1a4c3c506910b261e382c885870f1c161444f87aa113a1a2c3c506890d0e1e28342872f0f0c1cb42c5878e0b121f1c3d107c521fe01e83e089d70f5c27543ef87a60fba1f8c3d307e10fd61e983f489cf0f5c27344e987ae13a22a6c5ad0a9915462d68550896f16c425b454b8b5a152a405c87f10151fde43f87f690f721fc43d486d90fe21b2427c87f109d211e43f8846903321fc40c480390fe200a10ec8d70439049646b81248147235c051482191ae208244dc8d71135228e46b88a290fb235c466480191ae200240bc8d7102d003e43e800e907321f441c47f190fa1fc245ac8d5116923de47c88f6914323e4450485791f2215a426c8f91099211647c8844905f2444417480592222012430c91110c122ee48888ba8fcb24843f248ef9242247a463c921118d21ce490887290bf248442f484b9242212a46cc92d11b1201e49688068feb24b43fa489d925a2272438c92d10e1218e496886291c723bc48148d391de234a461c8ef1185234648488d091572424455489992122262460c91b118122a648d88a89057246441547dd92321f72457c919115d1ea649987a891c324dc3d448df925e1ea246ec9350f51236e49887a891b324ac3d4461591c61852417c8df0c2920b647086148ba3236c2e8482b91b21742414c8dd0ba10876416821c904b20ac10e480b905e0872404c8290439201e412821c824b20240924805900e04923fbc80b02491fd6402812481471fdc05147f38fea028a3f2c7f30145003e3f2800e8fbb1f74007439987860e621cdc3c30735153e2d6854e8a3f16bc28f45218b5e14828cac4d5232911361ea844c88a30f54228444b87aa112a276c3d709d94b8e12892e28b8716cc2e152ad8b664ab2951c7b525454a8612792a0a4eb16dc93a52b384a24aca983c38b236d48ee313923aa46b0f6c91a523787b648da921c6cf248548761ed921ca3cf0f448f353058482483a90ac3c3242945b61ed916ca40f0f4c903521b8b6a486a8d5c5932355131e2dc84c68547094415142a784a20a9a152c251054915962da856488e30f6c238446b87b611aa234c3db08d1469e12991a6898316e426044bf8b7212fa262c5b9098909f6127827c84f3093c13c427f849e09fa154c25105510be612982f885fb094c17e44ff87ba13fa13bc24f04ed102e1ec840a8a6716dc29945318b6e14c2297c5b70a5d0c06129830085f7094c17d42ff84a60bfa155c251055510361ec840c88130f64204440587b21012203c3d9080d11b61ed846c88df0f6c237452b8b6e14aa296c5b70a5915b62da856c8ad316d42b445678b6a159a2b5c5b50ad546661ed91988b7b16cc2de45bb8b6616ea2e0c5b30b814b761ec92dca5af0e2496b528b84a24a2a957c5ef255d478e2db91e2840f094c10351d1849e4742981c043254e059a980c6070e0520564888814a5ff44e413e861d08814bf60ac81aca5f719d47654827904e087297cc03d07c94bde0a392f5a4ce)) (q (ReplayFast.packedGroup 6 0x54fe3b781d107551aee35d875b05d94d2e031934aaa7b1f443a947558f961d52a9dd3e90c714d1610f9344a98b531456255398496518aa9bc395055154d6028826aaa671874a8b540d8e165032a98c2cb04f554be1578eaeaa5b186c204552b8bca0aa242ec8b510b954a63e8874b2a4f1ee4357552589d6002c1f955238e5214f2a90c7630ac9547e165951d854e546e2ee827aaa3319ac2375517869609f2a8ac7650f1d50963079424aa271834211863aaa2310d434e8638aa1f0d2c17e550d90220512a85c0b3016a0eaaa27c71f289d5426202840d2a0f01642225505a61247d2a81c3b90dbd54060f48739121e2072a7fc1230d7a13b2a59c18d00f5027624f94b2809f0274027800ea9fb22248f354fb802a008c06a54f980360352a7bc0150046034aa7ac3e529e74c2427554f1802a008c06c54ef8b5e13aaa76c4350c1a013431c807909a60fc2a75c42329a953a6306869d083618e2a73c079253218e2a72c60d0c71538e12d937507c553862f282aaa9bf0c7412d54dd806a0f943f58078a9b71f7c44083e4a9b31fc403d54d782560c028ecd1d903315356026807aa9a700ec0c5828d28f953462f28702a99f00fc9d4d3a904b5533633580b50555532ea648c988cc3198422754c9994214e458f54af8bea0c54a5754c79166224a419c5f910664822a62c539157d530e2d880e7043920d608f8311106952be35c94aea983464c64084cd156552fe313806304fd52f6326874aa977006c06954b9851a52de0c9807aa96b18341f654b38aa64872a58c059081552be39486dca95b04dc3678300904b215c41252df8d72047c96f82eb10ba216c40788ff24d349a40a252df86de0dc40a292df0db952ae36282faa95310b41f254a781520a8a41ac145106a4822a52c4230c1a01341f954a3807652860a2883504b5527e20a860d250d527601f945ca937186c20554998d7a048c2755497831e0512a4ac6b90db9524e02b8276a9231a04352451f8a72147aa47c3c30eb62362a46cc8d1902134c5594b5396a630a41dc8c168d931b34364548b8eb61e1aa44cfc7064a4362398c7090a6a1cc2a43c2270ad94e460739390a90b05dc0d65483815e0294252548188564a1aa3fc033051a180c18e947d80f651ee901825aa8f3012c01a807b28ef1fac1f051bf846604c48df547583a21dbc2b454738f921bc43a7547181d203ac016546f8b324c5e3e99316a8db021c040802ca75b1f349d6546b837651a63ad8398a8cf09342de54658e3a0d92a31c7d323a505be386816f069151861e0829726fd147e0b687090a3d517e433887495db2bb433a8ae8a8bb18141f2539f83760ee49cf4929877224a29cfd39f26fd516e8d7802d05e20d8290cc0a904a24862a2cc70b06e61ccaa2bcecb031a3f22a2ac37302d6514e3858348a49b49346628679193d462ea2990e50e5a462aa29c7290e5e439aa28d27f16662c6429a8b2ca4ff49ec93f8cb8a62318c4988544f830214caa26c1c103f9512e7c48485227e12648b94131826a04c41195171a2e23e5c2409150a89313bc295544782a600b2a22c16303f9510e0e281fca8832b142668caca87f071411953c181ee1a249e0543d838a0eaaa1dc1c708b615aaa1cc5a3019e12aaa0ac5a326f250540164fa986223ea29eec2a70d1a4f72a1bccc3158a134c65654358d2a03e4262540982de5022a19c30328264202a17d42f158950c60e2929ca85f330c26c8ca0a7df501c0e8936707554e7e9f781e8a70b08dc3e280bd2709196646c939e8caf195c2e98658a44b08dc4008821244950b60b7870d043a21ac1a3542b829e057401653a1a7420412a14c04101a1509e277852ea84b012c136542389ee142aa10c20f0735507e3ac8786a83b4fbc0f3541b970615dc650541980860242a0bc17906b950560e0815103fd48561739214a82704ac17c5411830214c2a07c1770a6150361a3886d11c1086614b8218a81713bc3d98568a66f0f741ed8566a3e3168c113817302e24cdc9bc91f0a8131c341a3540788ba073c2b554058122500e00e8166a80311549fb48099012066a9ffc7c5046e19d49fec0bb24b1229640588a4a6ef4ddc0ca53fb839608ca9fcc82103cd4fde3d587af27eb15ac9f9c229107d4fc641181e8a7df208443c492983761d6c49481e89013205440453ed808a03429f5c4ef23c54fa63f08882a7cb08148ce820327ca045a9f3c08300594f96021808327494f8e021927d00591ffe3ff8100a7c3069c02193dfa4fa023a810cedb050640829eec66b107d4f6e12585c2a7b3139428745bb8f9a16ea9ebc7d70b754f5643e81bd0eb2087428d854ea7a71f6c99353d187f613029e7cedf050640929e6c81b03d130e69288c38a7974a4c9e4d13908854cb612687db26594f1e0ba81aea78b092c9c35367854e0a8c335936681bb037440353c3849616f29e0c3fb09894efe1589054a77b1d8415453bb857241c29dcc7cb0f254ede1fb843aa76b0a541d553b39e0a0a1474d53b1855a44529d7c2b31f214eb62cd85c0a41f0934996424184821f5c90753ab8b4212aa9d4d37507c94e163399384a74f111c2615233819248ca9bec1bb26f94e960e081c300594df61dc937ca747071c10153a18ffe20929cfc8f10d494e76319807110054e6e0e0815104014e663d687b30f254b4e96985050401) (q (ReplayFast.packedGroup 6 0x63404a8cd4abc30f5c1f4862cabbf008c00a80d0abb300041f255d79abe52bc6bf55a58082343aacccd7f0e5235c2a88c7b70456015c1a5951704ee177c17d94a185960eaa688c4cb179d0f5e68895d5052217e42db85b50c5652841ea83d72bb20f7492185052b4a5624ac8957d06264ea21ebc3d72afa3444aea82910bf217342db85b91236220c3f0959925ba3874a888e0cab333444aea82910bf217346bd95111ad955f62db85b92b315286ac88d112baa00cc14885f90b6e16e40c688352b4a55a4aec812129420c84aef4d11abae35a4af08d112afa1774466959aabc3575c15d8e1cabb70c846b155d78b7216dc96e95d19af60ae46b1559b9b120ac470e54978242525aa9bc85b10560bb432d9536aafb55f46b493530c5a35a402b82cb1b120abc688954580824bae08880928c5b18ac21d45cd8c56182c307860d0b9a5754abe8d6925d60f5431695a52b36574421d958c8c5b182c307860d0b9a5754abe862d2a8a5744ae9c3171ba957061588d88aa8b55f4aa252eb8c1e18342e695d50c5a182c6b483110636569497595d08b9b0a442e6550789fe143a2e6c60b0c1e18342e68d690c56541a2e6c60f0c1a1734ad2862d0b6e16e496e830d1ba9566e183862c8b9b5704033860d0c1e08bc3d885b3044a1eec31585cd2ba206cc3a981930e5e2cca2e6d5c100ce1834307822f0f6208943dd862b2ba604ec0c681ad0b9a56243a5872915d51736362860f0c1a574c31683030c1617346b4834b05fa0074a8b45cdab82063401885cd0c16575c3f8888b1236566aae9c60d0c1e182c31583d52ba656248d1834b2a0e35a2ae9c62b0c1a18b430583232ba556962db85b92bb518b6306860f0c5a5642929c29104b518b6306860f0c5a5624929959aaa8b35a4975c0572a2d494e39485c50b964baa316c60d0c1e17142e5860b0b6e16d431695d907ba490c28286c32b4a566c27f803d0856046400e83e52572494c440818d1ad2338c6d4885b2a89577601d8144aa8b5514950462d8c1a183c2e285cb0b6616dc2dc959b0856577428395a5024200f495c83e51102222c457881109d6051c29c862d0df21bfc66383c12bbf375496e8d628c5b1ef43d885b30c5618b42d98b9cabbb566c27295dd0b8a1ef43d885b30c56142c19793a90c5b18b43578c36abbb183c30695d1051e56442e2959b275300fc21593a8a5d700fc97555db9b524b746af55d98b6e16e46b792dd1c21575e2db85b9080a494c207804900f557562db85b919c64b7466a55d39baa541e2db85b9080a541c92955d18b6e16e46e092dd1ac134462db85b91a21573e8d987e8ab9b0a141488cd4ab970cf41c955c78dbe00fc97455c581520a9aacbc5b70b725502aa5c111011d51f602287b7045604ac196802d01520eaa6a8c04b28f9340eaa58afe8ba3069c08892c087ab355cae38de31aa2340c6f185f91a8e565cad28d5b2b8a0f542e887e10d3a18dc3948d4e9a07378c6a895971a0557262da85b92b4f02ac23855978cba197c6a195751a553546ad38d3a9a07378c2fc95b11a0616dc2da95971a961b0c28084ff1aa234ec00a8023092a0f7c44188a92b9203f46a3869d09c55726112822b04020342acbcde31a76565cae3cd432aea0ac469555978bf256941eb803f08fe0f8c440882b0d7a34bc44187e11a8e1a7431c82b11a560a3c14282911a6634a4acb8cd2ab8b16dc2da86b70d72352caa38d2eab87107c20a8dfa9cdb39dc736877f1bd55706307860d2b211b663bc86d8a90310aca4093e907c556fe35b86dcab7b008c0b355a7ab4e105469f4d9b85760abc6cd55bb8256059aadcc12305d956de257937eaa070ec4a8155b5885e240aad9c60f00960a2c13555ad8bee56b2ad8c2bb056e379aad7c1a7011d56b61f195ab8856109c71c52eb88564baaad4c4a50b51569e2db85b9081e10bc203805919a556962db85b90c1e183469492dd1a7d568ead1872b0e52372aad1ce630e5e373aad0c7291c51229645284b6aa4b173c2e49524ab3f002c275559d8bee10bc148863aab3716dc2dc860f0c1a56666b392dd1bdd565e02b834b059609daacac2850c75564e2d98c8eab2316dc2dc8d7125ba3852ac7c29129a9563602181a72b17015c04a55898b6e16e46bf92dd1c4155362db85b52a99561e09582feab0b151ca7f432d8d8a04ac19682fea54f005495348db921e236aac1c5b30b6e3212ac0c49f246d4dfe028861307e11aee09d850e809f1ae4408860107a20c5446a811f0dbe1b7411a81bd0d760bb417585750a9e0ee40b588c9119e219c43d880b28aa013c9bf557f8b6616dc2da8539196539c61bd89309bc739c415c8de2aafb016492947e38fc6221aabdd5690a1155e62f284feaa1b543444555778a0e1e3aabac5b50b7255ce05a866b08e155c636282feaadf006c068556d91de1e0aab5c1632ac955a62db85b52a8d559e2db85b50b72101420385dd003611c2a3cc28328f155965688b2f0aea2cd2ab1c5b315fd55863db87b10f254e36073938caabf1edc3d8955d8dfe1e32aadd5470a21556629f95579182220aaaac1fb01ad554e2d985b70b6a32caaa8c53517ad49fe39185b30b6e49faaa7c43b0129553609684fe91d3238c474554b8a7230caaa4cd191a0e551e1ee9242aa8b0cf41755543864a096a688cd1125ba3412aa0c059080d) (ReplayFast.packedGroup 6 0x1292b07c6b9023e0bb2a9dd53b07c509a619e82689e271df4789560d823e46f2b05c01b054d582605882a6a90317dca4052df863e4b7aa16c5af28594a4611b92908db317ec36c53a98bee4ea241ac03b1069534e18d94d2a7df1dbc9f751f1844247c29c2c4d927094cc61db9330abc304ccaf052538bf2494ab03c1112851564e01d9592946317dc51854c3878e530a9c9c0e7272515460df8550a6f3168c9bc521f878e487ab02c60507bd50961459424a8d70ee4a35543b8b2250ea965c76d2595247e1e8891e92370f4448d530781de49028d5c7cf260d35de2da91aa945f28bc6bb55b58bee56d2306c60d07e5580e30094a8ac03154c23753e5847a4f92affc4592bfb03cc26054118e3e5042afdc6170c321efaa98c61d2a6157d62c695f4abf31c2c1a355f589de57daaf6d5f519115236af6948cabef071c2b455f59582134465455f388e21282af8c5e10bb2193aaf7d5ef0852107489855ef9dea104477555edabda134426d8caaabdb2af42678ac2abd7198c23855e98c3e1022af2c05d0465464e8c98abb09a23252af1d5e31586135455d55e389b6135c64f4fbd86420c347de5137847a03ac1194ef7abca3bdc89b84232bc53bdeaf28ef71dce106c77655e5abd244dcaf295e2abd33bdc77155e5a26e10d489755e3abc6451a89bc4292bc93fee7fd90a5064a3efa7fdc31306223fea849d1370626424aaf2c42f082e457aaf1c435083a44ca77bcef71e0a10547794ef7884e104477b55e18456569636482feab3316e40778232ab1f563c24a847f2215563e879848321d5560e2d78cb8864f0b9c19355118d1a17c2a7ac7b5107d53ce33a87c50d49527e059855b08dd4fee05482a8a5f31ebc3da878ca5d71f243a54e4b8b6a4fea6cfc23d019a4922683c23f079933d637c8750990f11e42578c9697b338ccaba8d9e9463105497c413d87ae0f4c2e685b50b7218acae18bd90bee04f4ad883d50a0a321c5188d1b1cbe39246d9803f0d7a33d4415888107c611cc23f92371c5133d632d865d2b9238a2518cc870c5604f41ea85052b622f642fb83d72b8628c46838d190d7a048c28b803f29e928c6643862b027a0f5428283d717b20fa421d862b07aa33d41eb95c3145e28c4ac68e4aa413145c35e812329e5392e2fb803f07ca220444588af0fe2563c6768cd71b6b145ca4c4cf58bee0f5cae18a2f19ea49fc518958d1b6a23ac444803f07c936d62fb85cd293e18dcacc869d052233a267ac18507ae28bc1f4862b1ae61102643c3d707d218ac5ec813d07aa141451791a3069618b4518c7bb0c561ec43a985f72b86321c72f8dcb007e0a3c71c8a3124ad321e2d98c870e5e323a643c7bd0f6218ac35785b71b9237346e385170d3a321a09ecbd90bee0f5cae18a2f07d218ac01e83e51116204441c8cf51c9610ec6da95690d8a544408c812125d604f4904828f1b920d2caa7c32b05f954462fb813b145e4ae4181822f0b660894ac14db587ae0fa431595110876392c67a8bd92b8617dc01e83e5110e230c44588112a9e4ae4aa78a2f00ae0f5c1888db4aa9f0464921954e9b6b05046da8db10a2e14fa6dac501248636d400a81dd0126044468355119c962f642fb83d72b865444a768db2aa23392c5178cf517b20f5cae185f72ad2392409092b906060c6ca888dcaab0754440d78b18aa9f048408f8db0a9db047caf252eb829205041818119023e490c6d886c505fa0c6c1a58dc8a4f70e140d752438b6e16d472cc6c309fd392e5178cf507ae0fa42db85b50c56061472586c309fe005402b954e9c9733d45178e4b030a35cc68d82b71bb9392e0c28cf517b20f5cae18a2f07d216cc3158e592486145c7258d731a3210ec71b848d24f631e42d18b66a4870f5cae183e90b6616dc315843b1909396609d8d0f8ade142a67acbd907ae570c2fb803d07ca222c41c88110276343c67a856f0a1616dc2da83dd248639646788db30622494a72cc5b50d8616dc27f811907ba490c0c68cd70622051c0ef8cdc99eb343c97585011cb2063467a52eb9a1e0f5c1f4862b08822f64ae185f7007a0f9444187e111161fc444085b30b6e4bac0c695e719d94bae3ef803d0bee0f5c678829129da38e2687c13b044a08bc0d683d707d218ac22095c30b662c625ecc3d72b860fa411785b3044a18ac6fd8bd90276343c6708441035a063458c4d0f9a1e0aec7014d0f945e015c68795a52bc24baa5eccdfb07ae570c51783e90c5656c41ea8d0f0a0a37dc28b9583088235cc6fd87b10b6e1eec31581a70ea636fc397828f17b1575e3628702a3c300ec8f0825aab330a4467d55938636096aa92c1851ae701046b954e99056196cae4547d86220c846d14d7380ae552a682c0a905960a8a518c8830fc253a2517cd711ace57841eb841f0b9a1ec43dd862b0bee00fc6b995b107aa34145178d6f0a0a1d2cacc9592945f0f4c2db8517145e28c41f288810fbe22bca9283f31056012435b86bd1afe51f46af4d73807e17dcaf083d7083e16cc2db83e5110e238caf18d732bae35bcaf3c5171909575e2db85b507ba490c28095d6abc70f5c20f95e10b6616dc642856f007e0f5c20f85f707ca222c408813b2bc216cc2db85b50a2e35bc1ee92431abe144c08f86c309fe005400e95e324f6579618892b8a4f749ec09f86f91849578e08f8141030a)))) (q (q (ReplayFast.packedGroup 6 0xa0c81a486990d23a9c75684271d5121a6b3e843510d15da6bb48edd1d9e109c76a5769aed210d421790ecaed343d42149112aecf0ac473e5079855e41e2a97d52f1d095d960259204a6c30ac49b0576180965d82bb1c5f924095d862ff92058066481412d575f8972036abaed065055a43dabadd1ad0365592648180352c915d66156911eaeaf00f4908575580763a32ba9c5ff04b55d4676f912721ee00d4ada937524a53a8e1588ea296ef0ac48254b738cca1a5a5b7cb7309aa133c5b74b7396e613245bb574f9eae11ec866574d8576439285bd689084e106c85b574b90ee215c9c6574985763d9aba3cf69055e4172ba2c017004a03628c8d19119195d0e2578a2c8aa3282452a8997148e2874535870b0ae61542b7ac7092de9418e298945090d310a483142c5869221a41625741831a3f0ab9fc6f30e9d5cf622a84c0ad934b34b64929cae7708841168116a21718bc35050f3a1e6122423b90eaa1e7442c23a90f2ae730f64220573787b210f2411c1370a1d1e1e4118786adb7509c2d456af83965b6a43dc73b2d5d0e661e1870b06da0b9c470886d10f6083eafc820f07313e262c5878c890b3e24a2584850936125c8a057358a76465ab99c0bd12515cc617388df10e651aa136c05104d95cbe0b18204a4e716bc3849272ae5b19cca45572b81c2037c5ff486990ae21a2b94d69f28a15c9e02080d2ae4b1334655572386423fd283dcfc3062241eab72c2ef2dca0ea21fac05107e95c86020809080cb100c0325165882e4592b8fc5892a0d5ac63dc96b12a21300629c8c00ae3b04b4284571ba34a0cb4285571987f60192a5dc01129755c5e1d98b5cae2b1ae4adc535f8f6a1ebc9af568f8f6a1ee4b47571385ce5ad2b88d0c721ba105485e570f9632133c592570d8a7628d2a0dd41b198d426e186909aae17421c1899116868705ac1a1570999862cc429c8cb6ae0f187c2064fe789023f9ab6dc4f70ad93feeb6d8ffaae0b1b1417e570381de1302b80c4cb16e95bfe0758064abdf13cc297515dabde3c0c8a1841722b95bf67819143085e45e2b7dd41128a13fa685a8fc3062a41ea7f1cfe91fe611fc7f15691ad222c7ab4fd6a72d3d5b7e36296deadf350ac0d656f794ee298429a8a36adeb1c2c62656f38aee15d464e52f98df64be2b78c5fd2c555bbe05380a504655bb633282a6add70b9ca0456e9816208cab73c3c103d95b961138360adc70f7428456e18022006c06c56dfad4a143ab27c3dd2c9d5b760c096a506c95b6e3698736ad0704fc11a87c30dae5a0ab6cc665054947668ec8738adaf01540c156d58cea19dc61756d389ea074ab55c58d2d555b4637f878eaa13542421d56cf8c2e194ab66c6870d121ee439d81772d4e14c4963801f08115b2e206843cad73177c2f286968aa316c42a8875d2d715a0e0b5870b2d0558261d3960907515b260e682a6ad8f13c429756c587ee14aab61c04502cd5b062d18204ad7f093c129835ead7b1994ae256bb8f6a1ebc3c756b9918e237ab5bc6170ca15ad6a3583b903765072b59c6170c9d5ac61fb969caa231a44a8856afad4e17c2b11d10d2c4643dab56c019004e0362b55c4f52bed4f0e2ca93c2ad5314bc295817f08115a9e1ee83d90a555a9612983dd0d9e17c2b51c06106c95a86367850ead3f46c4298479985ca1b4239dc4f124e91cde39d87990e6d5a76278852aad3713c48f15699848e170ab4bc0fb04655a5605682a6ad2745e48a1841522b95a4663c853b19415a3e2b682270a655a363ac81bd0f0a208e41181e6a57b4af4a0f568b90e6209a0f5c0c103d55a2686a90c5082a42eab43c23512615a162d38792ad07476439a568197f613345ff567f8046007407d540d82d65032b3ed06f085e4182b3dc18106c959e60d38444acef1ebc3dc874aaceb0e1c3a6567384722a5234fc62f0d3d566609f8198917308f4acc452182da148445c819a8a4314ec0b68520ace30bbc94e547b844e0d9298ec16b2bf14a0e1da931c8a430fac3848520a32f4a0c8cb41eb827e07aa03ad47b00e9539601f91f480f3013403c94e4acdf470c0c1566d873a08cab35c7010c1159a60998232accf3d5c7a5847f1e9d59962b784a0acc710d482d43f58c260fd2275c12109d559860c08362acbf00fc12d55358c2654d28ead1d502dd59761739086841308848e941ed837a4fc4a0f41eb83d608240f65287a50e4fa41ef565b80020f8ab2cc56f0955595e02f827cacab195cb29c391012d59468d28364ac9f13cc016564d8cea19dc63f564b80c609eab24c7eb00fd2f2e33a86771795591e025962a9077183cad9883b0c71313e0b6816b189d465e78691971dd5591633b80c108923e2ab21c58909de1422b20c5010a5558fe009801b012958f6385816b24e558ee02b805506c955be008956eac7344e421e561f8026587a34fc7c70d3d58de09582fcac6b470c0b352998b42169406b4079a53201e28c4c72b231158ce02594dcac6304c427f562f82be0ceab15c0352c5558b621c80592a5958ae03c96298fd6240a8b6c49f22d91a7e385869f0e72243c47a5627911256d216ac2d50d2d58967ae847f1eb1588e2408f68ac4302a406a561f80360242b0ec34d025e0bf2b0dc035085e012cad99619ab9e01e2b0bc04101a92f965e3867917c9585602c8408ac27109c92b5611a516) (q (ReplayFast.packedGroup 6 0x3812735c12d0059394e30d94b100b2195404a8e318e2649d270fc04d07dd35f62d885af0c0a39ac67e984b1afa387c02683ef0fbe220473a89029b3b16c49b14d7d9cea39ac67e8d9d1afa018c1ec824f309616c42d696051102220c44688af1152137c07f8d23008a394c016809b015611347184e538b5a16bc08c812d09d2394a73ac48b1ce939aeb19984f091a39ac691584f808616c42d796051102221c44187df118622a426f80fd309e061429f8e60b09f023cc26c5b10b5e012402c83ef1c3d4d8eb0288ab09bd39ae24484751cd638c40fd9362b06716c4c195633884a39826f4c69d1ce93676141963301fa03fc691984b1bd23674a714de988e61224c2680d69b3b181401a85ad07c6221c4698de907760ab41de8d9d0afa4ac4c26c1fb1cd558ce302984b050658cac25c4331cc1612635e82eab08f020494b44518cba1142956c7d3255961162698c30a983530463c54cdadb2533441f58438e2a1efa738c23900da39c2a8cc0b52a3160ee031983ab083091c2de583f8c8e19042f8518da31a09fa547ca8f00de2b62c1ecafb00da2a82c1dc62708112a0e0398071150560e638d8530b06f17742ea8654a83b1b2417d4ebb9d763adc2098eb4a6fb06eca0e937c96f30fac5bc58358d961b1c3df5833ac0a22ac26e58318c3a09f2c17cb17156201b45dc582d89c622ae4558884b0571b0435f87beb05308dc1e080bb03d1609e3b6866b07554ff611b93fcb04b05440b092daadf3298452f806700da5be4596530f81ce4c3a6e5cdcb0465608e341982184be2422c0fc7110e1e17c2c0ec7d5071a341ac0dc67f09a61a92c0cc38926b1605e389874ab02b1c4cc09c3f723ae604611684c4b01f1934a9e580d87ee110ac05c0f90d2a5fec26158098c8a192c8d4580787ee50d2c02c02508dd01fe389853080fb01fc000807ca2cb188c3df5153a2a6459478858038fa61702c00c15502964b6c11981c326f55ffe3178b9eaffb093c16c57fba5160b629c1d38306c939662898e590a155fe60ba81aaafef0f6c25057f582b20802bf9c6c506015fc6049805300b21312bf7c40500bb102c02e883eafdb016404957eb846e0f0405d81ecafd3199c23457e78716341abf2c6f10b4a1e52bf1c7b50f561ababf0c6430c9246a2b28c1812822478cb259650afbf165ca3357dd8b4a5f6e37f8794afb3191c32091a890b34e349c888a310b15f5e09e8de28293091ca314143829200140a157d58c3610e432944b7842212da7c1c3d91f055f4e65e8cc50aea2e02b63cbe10aea2d0aa54c03129510b5633282d4ad571c5cb63531d86e64c72b4ec7172d3916fe12385beac0700d4b0152538066494ab44c7672d551cee38b873aacc31c7cb30564b8c4e592aa1dc76b287546fe1ec91bea7ab16b49ea48a58b6222929cec4db273942deb4490b7084a4302be8c15f0a255f3eaa88bbaaf9b18c431a8c8caf970a3c140903aaf93124c23c8f4e9f07187c2f848d79f0611ee23d848b11ad403e86a8285201d5f16be297c7af8e122c2498f4aaf8f3d4424c90baaf8b435c861848d1ead42e623c90b8af87005400e8094ae8f3cd4ba3536380824c6a5b2d36316ca0abc7c857c18aae074a98dc49f26355efe2658a5291af235c2498f6e9e6f0aec1588f369e6b0ae479a5079a0f23e6a23dd7bf08f612348a057bf9ef611d47c54f3585760ac479a57bda04a0a1489356ddadba478a8afd15f225e107c8a3515f8856104c8af57bb81620e7409981d2af73068411957b7882610ac212915eaf6b2f7c5eb853915cd2e0e1da8b82af67185c34b57af87ee50428cad1952f5e327abd8c4d517b94406208842722015ebe8ca84c919552dbe02b978491a323444424b6396de2d8aa71c605007e538ab43c6312d0d5eb659f83b517655eae8948285204d5ea680c828521e94ba6300803d25d21b82bd3cbdd1a2334445e257a5af1e5db6bb6842508663b0abd1d76b17755e569b0979496cb4d8c8384b6396ca2da42658b628c43188413c501fa03e0a0c76c57a182d605b462642d58c420b529b1c2b126c55e7e15b8f44af3b057c0d84ea1af3a0a341408ea0af3b3b2c1419014af373d5c1579050af333c341428e9caecf0aecbb35797a06e0a0c7835795a0ea0abc7cb5793899632b2bc8d791207e0a0c78a579185220a14750578fa1a23b1c21a90dcaf1b1c2c12f82c48cc302843304f23856e0ab479156199ec60abc82b4e7d855a39f280bc2831e5d404e124929a9d930a3414190169d3f012cb0c4e839cf60a147414e97a0263a5c14782811d3d3a5e74b8ec8a0270a34148828320255e2e77e847509163c02bc4c5f90bfe18148ab578788ea40c2bc2c62104f55e0e31082d304f53a5e1428e96af030a14419577f806a4842b0dc28b2c353ae635b86b91d713ffe80a82b11ffd5df608f81211d715d961419764aef71ae436f56f189165bc2756cead050a3a52bbcc6b70dbd5ddebbb8edd050a3a62bbbc2830522408a44bc897089d5d861419760aeeb057c0d650119d8e0a0c8085191a32231e2bb9c2911e055dc652284d514e15dbe781828320655546aa88bdeada31ed43d796d09d375dbc1468e9aaedf403c1418ec4a7671a3490e97029d533aa49d94e9b85023a6abb6d0bb1d8a10bc86a576b95ce14ec5ef567d8c6a18cc652500585220a0c8024ea98522) (ReplayFast.packedGroup 6 0x13542b289018b123262462ce2b08ea37fa460d68f097d22d63b3876b0be122b6344883e913313bc64e48919bfa122c733482f8f4a083410b879d23b120b670c84111bfd201607784c48fef16c42d78c99194e321426a84d7196e4c1c55f47f58f7212e429947f3885233da337d7711469185630c87170be109ae20884291c3658b467c41998596592a092c41b0862384a087ccfd021e066413585af1bf237d42188729024a14f2135ccfd021e1a742d8866f08621854087866f086233f40cc848f1bfa140c1358d388cdf33f40878df9033317d42138198800716c42d68002824b37a4c26410f8cde380467e85f5021e00fcc31410f8bea049472785f51cce140c6aa803d021e39723f2c8b512091b562d885ad0b5e32cc1fb8ca884d717d401d832504d622fc46288c10fbe20e44808d231ce6096ca578ded1b7a0a146d2466f884e380230ac4dd115a230c13545c98fa21aba226c7d1302d0ba605591f6858f0a3ca6f426b8b5e548a034c06904cf380415c8dd08143123c700406999fa52d42f980690142099c092c48904d60492133c5f31cce0666245985b0b62122c34e84dc821f16bc39480a384ce0f92050c06919fa52d42f985b10142123401c826b01460f8a050c06919fa52d42ed85d90baa17cc2d580a10332618cc26802f006a00f445888b3111e221c69183df08e6122c23a8d551c3633e471681fb30ca02ac8b6802d024e043a001c8910fbe2264440844d00060f8a0ccccfd296a01a42b785d50332122c23a985e833317cc0cc826b8b5e1ca41ef8267aaae14f20ccc5f3024b16c41ef80a3910622a426e869d1cb902862f985b11a3e122c34e985b09b901a667e94b50baa34d4707888119e622340348cf90916356401f8e6119ca33ac04e82bb199d01a62b788831152220444691b30be616c401a98630142122c26f84dd01fe03f4440888d1ab217cc01a98630baa028c03494e305620c940928d170a063402092c2671a8202746a440a391160ae42b78887118620442f987a5042608343ce85af01460c94a6994e30cea01b497482e90a7e5402051c5af11021f7c2d883ef01fa22346ac85f3006a618c44388c311161fc4051819928fe01ec14181250d720ac42e48d2704cf112c05580a91b15049643a85af0fbe16c41f782b910b60f442f987a70f4a1e841098217024a0ac4337839b105609ac30a886d069104962d787df0b620fbc4468d590be6618c1e887a70f4a084c10b821b056219bc3f9882b0fba0494416419990aa16bc3ef85b107de22346ac803530c646cc1e887a70f4a084c1068217043601b4a7182b10cde0c7418987f3058e1f7409287f50fee21ac40983470332099c29e86150daa20aa051c5af0fbe16c41f780fd111a35642f9803530c646cc1e887a70f4a084c106821704362054433882f00da538c158866f063a0c4c0cc8805068e14f400786d50fca028c4158853105a0b1c133482f8b5e1f7c2d883ef0be600d4c3187f107a21e9c3d28213042e51fc03d8283105e19bc41586b9100a003c04d85c90896349e2818d168b9334f46988d2d2476349a225c1fb27d90ba6192814284d71ae418982e8814317543d385b10b5a086c3ce98611b3a60cc07f8d1f30be1a84226844b11e2002405085c92462366416388cd1af20a0c1354e0f8be6383c01a890330c6495cc304e0f99f200fc92b4cf3910e234c7078cf919e6122c73a4e0f910e234c707848b1cea385e15c8dde9c1f17cc01a98630b5a618473385790efa379269accfd296a619c24585f30b6216bc723804900b20f7c44088870fbe22bc46983ef309a39d47078e170a0634d2723d867091617cc723888107bd391e457984d30ce122cc2e85f31a6a010c047818507be221c46988c30b5e14fc73a8e570a06391ac34c2c105c534d6c33848b1b3a60cc01f960511160ae444388d311c620448d980670be61e9c2d68213041a086c15d81010ffa1fe43fd884310ce48c440d82b1058e19d4c3494e31a6a4ba42bc86df03d2172c35c814702864c74005837b04de0a4ac34c3251a69619e03385f30f4e083410d879d007e618cc308d9d30661a8447d880102020adc6f258658b6216bc024805907de386ac30c489091a11d4c30585d81fa17ccc2e848d0912122c23a803f30c2618e1f29309309961862ea985f9cce347c716809d1c9d61762d884df30b722ac1ef5859884e109472d58579bfe10c46fc410f8082487425d80ab0ab608cc08780d2b09b1adc2d685af09cd52d6a5a984d1bda10646fc585580ae54c273ac5ad1ce936966d2923b1ac9614e055802cb0a3029cb7791e9021e5c82c26d4b5081e38046fc843319be016415d984d1a1a005408897ecb09b176c2ec82bb1a1a0ac40208d872c6702a401654b5884a376e72e82b91bb539862d685af0d6e39841f34e758ef215e2730d30909cd38162458e5c99fb33f473a8e049bd322bc45f4d7d814a02ac41f4cfd99fa38126acc5b10b5a19742254d238b6216bca5a4cfdac6635f46ac85b10b5e6144730887f1102221c44187df118622a429f853d09ba137c0c2818d1bd233f4c2680fd0f4e1e943ce862b0e66023c489804111ee348c15d86a0b0a335f46ac96331cc216bc43f818f2ab1613e461853e9ce70a3cac94de99bd239cac25c03d07c24c249b15633ac6638129b1c5ad0b5e04842744d7d9afa))) (q (ReplayFast.packedGroup 6 0x291451493db0b86091c0488cce8da3122c34e8dfe85ef0bdc71684751c01193e3dc8c03105d15865228a4914524c9c26d894689f722d43df883f0e2e11842f842f788f2122c6f8427f8f5e1eb4c09410f8bbe178c2008d6480d349443ff864f04fe01a467e85af021e13ec1ec83f707f60fe452f88b50a12143c35d856f0b1616242c6813b197632645bd856108c2118c25c85f105ee1b44c0f8cb90dae30cc0b2944685ef16bc52f942b165a04ec3d085ab042608343ce82e502565ad40168c690086059402282f7088a30cc62686d7077e0dacac18787249e5f1a2b0c5af14be0834679883f18d21ee4a8887992d6913ee08787ff04fe13ec23195fc89f709fc034864f0ffe10f42d7882f14c2297c28785610ece14242c48c99008613ec26292410f7232dc36884d902564f9c55f44fb808616bc52f8a6109f515860219511097e131423184fb81de03dca15808e821f1ffc327827f00d216ac2d783dd021e10f42778a5f09ee13d4a8884bf098a118c2b0855304464f8c289410f87ba1ffc327827f021e01a42d783f707f60fe452f88b509ea54442f88461107e08a4111822d01de03cc2b584fb0b123264462843917ae5be4672847519bd13ee2d78951157e0fdc27d8d649b17072c01647ff8ffe16bc2d88ca70c9e09fc0348cfd088a10f430d83ff1b15366626c8caa9b1716c45298a55116a16bc653820d27d613bc284850f2bea312c2b7858b02762dd46578d8b19e615b4b578c67039e00b4b5a816505ce30c26c5c5b10b1632bc5298a55116a16bc65395f516ea04ec2c4856f27d6312c277820d2396156c6c5846d0bca366400a816518620bf41d6971318cd36662d88a5514a616bc65391b1005a14bc0a9871318621b5c6564d8b8b62294c52a88b50b5e329cafa8b75027613bc10680130046119c2f886150e761b440b382e505ea5ad463347ff8b62295452985af194e193c13f810f00d213bc284850f0b12010c64a87f7087237fc2458e6e8fef13bcb4e94490a5a1ecc38d8227236217c4233856c8c9f16c43278c81120216c43278c810ffe16c43278c812c2a333a327c27f0c9e13bc3fb4d79a4624e026b2d511097e1314230822d1a0360e42f84901920237e42088e12920310642128dec8fef09fc2d78c850fee11546b285af1a011fde2d787f71909193e13f85af0c9e321448084550fef1fdc6b2cd650fff186c3ff4d65a962333e6678df9085233ba667c433084a337a480c5af0c9e321413f8069120215b41148ccf107d240613f8cf90b5e193c64287b5107e03bc55f84d712013506113822d29ea15b2327c27f105e193c3dc8c038f6a12e4a43852e8c9f09fc601822d107e193c2ac85088c9f09fc601822d107e118c0bd882f08060f640878cfd0c9e3934c2688b3110e043c67e87ff1bfe28d430083e5005e00b2327c82f180614a420085ab0f7e1f5403487d90c9d300e417840107b209fc034852f0f661c5c35d883f08c217c451a87ff105e1004034852f0e26195235dc229097615b213fc10f00d216c42d685af04fe49446598ca90d7620bc36a8401191235e46a08d650a5e03bc3d687131582136c6014d79a4a216b413f85af196616c4654882f0daa100408780690f721ebc3448d3d0ca61d2a6b2d2510b5a09fc2d78cb30b6232a441786d51912100435d8a6914d6043c034883f1a8214bc3d687170e2617c422b8c9d09aa300e6018cbc9a8316b45358a690b5e32cc2d88ca9080246a436a8c890b5605dc2949255165e1efc65f853b0f96193c72d482f8a5a14ac11687b909891aee2d6925114d216c465485af196629ac13f80690d761b54b5898110a591aee67e827f24a216b466085af1966478c628810f19121aec65f86d7186a20bc2874d3d8b5a32fc64485b1195216bc65987b90d1249d4b598b2f0a76396a417c5ad0276057c5978373105d1aee13f86bb1a8249442d68c89084a10cc13f85af19661c4c93a852f02fe143c69e8cde9a8349442d6827f0b5e32cc38992750a5e05fc6448d4d1bf210a46778d3d8086025269ad8050be1300e32a86ae905f14ec41747ff821e1ffa13fd25104fd1ffe72d84251bfd09fe1ee80690b6216b42d58213041a086c2d78cb3195229a413f8c891806100c20085231a6a08a411180ef01e612ec56084d709b6327465e8d411a7a17c448c9379094a12846608b7f01720114020856f290a60a4597881f00de1ffa6a0c5ad14d216bcb278cb29a6b34d42d685af1966300c2d88ca90802100c13f8c8914d20f74034883f1a82327469e85f108ca13cc0168d499a9210947024d499bf23804219849319be01046864d418b6216b46548d35107e16bc6598c03080229a41ee806908ae13c42f84d3d8b5a16bc2788cb29a6b16b42d78cb314d216c465483dd00d234d2601c5ad04fe322453485b1195216bc65983dd00d2300c2628d3589e25442601c5ad14d216c465485af196601a411680ef307214c456087b90e2e135c25f85f108ae327213fc5ad14d216c465485af19660f7403486d5282250d46288c032d62131411680f7307234c413f8c9d17b6097c6b2848b1af134c6c1c91d70f721c5c25f8d2d88ae17c2693c4bf09821ee468bc22d0a65340625f97030d122afc26d8cb699f315942b387b527e533ce0e8936e999f16bc52f85b1194e16b46598a610f6a1a24a888cb709ea) (q (ReplayFast.packedGroup 6 0x11762d785b1194e16b4654876f2be909ae13582f78b62043c050c0a1192909ae034810f0b6216b46548c03024a29545298473287617c40878e0105ee09ac2138e6e85ef182c2d785b1194e3204b0283fd1102386c3ef83ec824b16c408785ad195201a43038125081e0bdc29480a1192a12ac22e84dd1cce38046ce960501fa221c469858f03aa15ea26ec0690a520284092840f0c0e137434e8e651bfe581444388d30b5a19d42bc44dd85ee043c2d885ad195201a429480a1192a11742558125081e295452985af194e32ac26e88a70fbe158406785912bee13f4016804907fe0fbcc198dec8b231eac3da882c8b1f50a422245618b62181c64a84ab2c0e1112294c2f7024a103c03486070baa043c2d885ad195245b42948d39192a16440348607024a103c2ea82f7021e45b429485b10b5a32a45ba8561195616f4657858f192a1b4467e45bd821e16c40348607024a103c2ea82f722da14a45ba8561195616b465485530ade1e84109820d0f3a0f0433a80c10f0e393cc258e008ac30b8405d8abc8a53347c68e8d0d0d3a1d9a17bc069021e16c42d68ca90da61e84109820d0f3a0bdc64a84a1094a16442b7858f01722dd465783c108074fc43c2412580d2181c2e9810f0b62320409296150fe5043e08794b500d2176c20187ad1aaa5a9c13f85bd0ac21eac294846308aa31e405085530a5e49d48d895f50e02141c3fa4529821e52d42de84031aaa09fc2b093f705ee193a087c4030f5a3554b53827f0b7a158429487af021e1cd4361866f0be2118441f80ef0f33578c4a34735880615842c494008d871f64201456188061f6c2b046bb8b2a61022b0c5ad0806158435d86c3191252d453485af19661c8c3d68735165e503c200887b306e13ea39ac5ad06f62f6a361c5ad0b5e09fc65946bb880616b42d785bd19661aec13f8c888d7716f420185ad0d761f3c66046bb8d7616f420185ad0fb219d465e46bb8ac21aec48988f70b7a100c3d385ad0f3a1f648858cbc8d7701a436987a50f3a1cd421887328b7b1f6c201456188061f6c20185bd0a521ebc2d68a6b14d232fc3e89815197a3224a5a84d509b6327456080ef0ac234b441f45bd8b5a16bc65987d3196914a620187db0b7a01a436185ed0bd6100c3d787ad0b5a16bc659852907ee322435d852f23c649d41138221045a3144597883f08b246c437686e90dca4de461a8cc1197e2dfc1bc853b2d051aee2de85ad08061eb43d780690d8616bc659852907ee322464e84d5197a1ab427d45bd80d21b0c20187af0f561aec22a87990ad257dc10f82270b7a01a437486ed0b5e5aac65d8c9916f630cc2bb83bf1bbd1e6620187ab0f5e01a436186bb08aa118c2f685eb0ade1e2c2c185070b1a1bb437287990e765aac13f91b10fea2dc458f8c2b2d2204fc6a647f5957e35245b38b19027e30923ccc7a1042608342d78cbb19322dec6198cb9077e4a244938821018207a235dc4bf0d7620fa294cd170989100e03492511aaa100c36186bf0a52349c1fb87991a8214ba3ccc0690d86175c2d685ab19121b94c1584fb0c5634f2294c06908061b0c6aa85ab305612e441744038f32100c6aa925100d2224430394b50a520bdc9db864f8b1231e2294c0691122181c8ed94b50bb617542e987990806355492885ab0aa6156c2ac8455105e193c35d83f70fea31e464685290a0e163438084d904662afc5b38c251566090c09f8b18912335543cc88c1080649442d58891002e13bc2c4882f07ee19bc51a91db1ca6333a460c3dd07b60f644604891aa22043c6b288b50be2118441f88c50f7d1e662018d5524a201a42d685ab14d629a4280882f07ee100464484fb296a54442f887990e2660da3ccc52f045a20fc33387be8807355492880690b5a16ac2018a6b14d21e6444883f7080212e4644982b296a17c43338457193a135465e91db23ba60da448cd5500d22244361882e912349446aa84030b5a22443cc8a6914d65444262822d01de2b0467c8c8909ae327422b8d0099f316b4928840314d629a46aa88912a2213141168d3101423272448c0690b5a181c092843b19111e6692884030b5a0bdc2508c9c8807355420184ef19f1100e6aa925108aa100c11484bd28162242201c45508c2355492880690ac2100c3d987b50d8213141fb87f50f3229123fac3db00d217c430387991b49100e22a8d5524a201a42778569044e1fd426283f70806181c0508da589f631e2201cd550142100a6aacd5524a216bc2d68cb326aa355492885af1b4936f61c38d068ad722d42f884610ad536960508c989aab49442d785ad1966162c2c68cbb16f60f0403492510b5e16b4659858b0b1a2dec2c48c99197615bc36987a1042608343ce8785124e20840f48d39892633f62468e0099cb0dfc9314c038d821b0cafb4abf9aaa122c69c4a5f83a21dbc1d44a49872246da514c61b296120b630386ae8fe720b43f98dfe928f31e455984d9191923163d985230d752246077822d0b561efc46283d9080212ec1fb8069112222d430382f70d5e578c63c48c58a66157c25f4891948a28d426b8950905b109c21a8cde8143028444847ff952a13645ee47998b5602843df85591121028624480a08ecf122cc1945618d2210042624125824a20b227dd85930ad100e262840308020fdc41f845507b616ac27d80170ac2) (ReplayFast.packedGroup 6 0x2bfa7c9c8ab09c13dbe1c292c4977f2ec41078bbe9e8b00dc01f8f6e9e6f02cc2384f298c461c4ca584e73adde5a5a737d53f17b539ae1fe871f2db939a618e831722410d5e1ab966c8b1f130c2c74e6783f64d1a732c5d529a139766938e57826e478a729c47f2191393e18d8d969c8f05ec6b24e2d8e2657ba377c7b90f5e1d4a232c0f308c91b8e37186ef0be138ae8c4918490f71f5443d4b9f97c60de45cf4e1b847660040d74e1989e6143a709c17b0a5d383e389871f072538163e795149c030a9c1518dff8cd20ea26fec6230e2610326fac48d00720f8a6f8c25100b20f6402096329bdb124c7944de9881a17742384de1918e21926efc5a90aa6143a6e8c3d907fa5a6c2f84dbd899a2f3a6d2c0ef01d211b26ced681153936662fb860f2a75046e0c3811b2bb91196232883e9b2f1814a674d8baa7205240474d878d125c1a6b2c7130a5d355696e843c9a9b18746984d498b4e12aa6a0c125302d34f626c94909a73496c3504d3182ea595a696d2f50285349e38f967a9a3f0fdc4024d1d848a5fe268bc19329a934360258d0c8b1f163c96e4d0d850e52da680c6670ab211ba67ec647303d33e605a866b054d333ec278892997f1564bf44cb586260c8c1928fb298a331441888321212131467ef830d1f81300e38a98188d3f0dcc29d869e83d306ec1dc81e883db15d40f64a498faa2922560c7cf2d092afe15180f3299929a69378702946b177c2eb865492df16dc9ca496d8d920c024a3c5132c02143a491c2d104f524061fb843c8417010c73541098596546c46641038206082c08448fd878a05ac405485396622c7c2658b249097212c42948d18eca4982462c7c52e5923061fb97028423097c10848a784f209dc2ee960a90e721b447e420f8766083a10ac7d51b7908461db875b052e21cc10882150736517c1a44897854602b4b744873876e0a5c3ad82c310aa214c433887328420d22448c25f01be1a044849373020d21ee1c387150ea521e61ba806d047204fc9bb92908f0f1e1c7ce8f7d09163e4a416c82d18720dec5cc482d86ea0de45e447f592de25b401647f3a1e6563c88a47a58922123c7bd47a1824661223c3c787091a12648c14787a2b2124c8a547678f722dbc1b14735a1ea43b420d90e88da359bc11946c3855a3d121ccc48b07311a6e91c849309163dd2337c5dd0baa1942327c5e10bb219422dec5e30bb619422c8c2512ff9163e8f191388af35044b2596608ac305e4b3485298e2a0d821aec2f106b913f69d281fc89f73cdc83282af1ef511761428834880b183c31c4399925612342448f98872f553428442f788ea225cb0242179bc20ae4734420f86da0b9c3ad87c30dae083c48e8783042e21d41588396842f1b5c3ad87c305ce0db4107891d0f061e142b7870b12161ccc3158867068a57e41428217073219f434d946717ba084e3ec86ae841f218c438820e839f1c4c29541cb871a0f32092c6f50dca17c2087c61b080901a692880688143161c9a34069821e01a42d885af194e04940508b7508ba0bdc1ff83fd039658b431585b10b5a32a452a8a53116a16bc65386d3042608343ce84ef23c6312c0e78b2509f61bb437486e52d5630c46578cad044e04fc1df9459243624542b793f8839f13bc52a8a5302ee073c2b48507048a06b20e7c1cf285649c227dc5b114a629542f885af194e16b465484ef23c6312c31588b50da61e843ce84fb195a5164485890d10c623bc98e82e509fa07441358c6705ce30c437f8165195e142c1dc856f0f0913f652a8a53116a15b42b492b30ade162c1d68caf18ce0ee43c244fb89de16ac3899427044e4774331856c8397049408785b10b5a32a452a8a530b5e329c22e82f707fa22d40508b7500d2072c38984ef0dca1be4a1392750be230c41138b25027e15b42b4845b0a0e2afc64a41cb824a043c2d885ad1952295452985af194e117417b83fd116a0ffc277844503962c9493a808d01161eb43dc8abd04d615a42c48c950d5e3662135c1cf1b15072e2d785b1021e329c17b85ad195213bc22e83ff01422dd452a8a53041a1e7422284fb039e07440e58c67005a010c04480410a162af42b785890b163254657826b2e6513ee2d785b1021e329c17b85ad195232b427e94270f721eb4b5584ef024a2954529845d07fa22d40508b750ad215b42c4858b2566325465786af195654fc36884fa89fb16c408785af194e0bdc2d68ca909de478c625812514aa294c22e83fd116a0ffc0508b7500d21b4c3d0879d044e05ec2b4856d0ade16242c58445192a472c65784dd04d61e044918867263a0b941d684fb98ce0ee46f244dd8082614a17bc5b1021e0bda22ec5b1021e117417bc2f71901117608785b1024a295452985af194e16b4654843d08ba022c3fb445d824a043c2d885ad19522954529843b087a019c2d78ca72822312c31580690da61e8410682170f3a2c9422e84dd0e2632b4a2c8915121a205c477819509de1fdc09d80410a1615bc2c4858b192a32bc135878089bb16c42d78ca70b5a5124654445d86de2f3a17bc10f199e13ecb16890084d7124c2458d0c8143043c2d885ad1952163408785b1014212ac08785b10b5a07543d08213041a086c05c82f708e6033455e826b094217fc15882b908ba319c945839b1b2e361c43c8801020210a448188d10af5))))) (q (q (q (ReplayFast.packedGroup 6 0x153a2cdc3db2d5a235a2c3c3d907b6475a2c2d3c714f514862c293f6861f0f6c0f4c5a10941041e16d8106839716348c44107a5120c3c2cd81e90a42041c16e81cb0f8227944fa84d30b0e23ec4fa89e50cfe009c00c94f313f2167c34f458789a60384451934d13e216742c393f113c51f0612a89ec8d3f169c06a89da8c9f32d462841cb9442041e16e833d0396166c94487c1030a08e432789911346266c3e292ab130201b40838803071a267a327c59b030a0cf494480210bc20f64c0e92ab04fa193c4d589c1136a2724269843f0d3d2706327823900da5e4433a8a5b10f22a024d5c64f00420cf42f0827d14fe2704bc886790b46292a3e0c1cb0f8260744d5897912fa00842f092ab12be09f432786752f2126ae11f85eb00560e2c0ab8a27066225a6a1d81fc8f83256c1c58a6e839746ac16e87c112b6166c11c87cf25121f044c8899b140626040e5806d133e21e63e388028f8346ac013801907b20f6c2d3981d01aa4aac32788d7087e3bdc515452183d20c3c2cd802700320f6c29089690f821f3c43c837f14060f323e0c18507b20f744d5944f06fe4aac16e87c124c629ca3e0d2890f8228444c88a51136a60747388a5894231f0408392631379041e11c806d020d1f063e087c51a0e268a083c4d301c2041c40088fb0cfe4e7440186a70c562844c0e926314ed28461ec84411319280e11f824d132d26ae11c92891312280c50a981d14221f0c4d5806d10060b74506480381c2134c33f8631100525a618781e90a42295c4b4838b24c6282252bc37f03d2295c537d263132d295e1bf830f24c6276c513c0270032168c06a49db87b612944e2c8d7148d148629089c51442276c52b4a1986a609f24edc9db070a289a4edca1913b5295e16e8d0724c61f5453985eb0bb21c0c53d8a5714db0ef44f84a578cea44ac859831d13e1289e4b2825512bd271629089c51443261412a8980938b00ac010802700320f6c2d3942701aa235c3fa8385140121e64c485a701aa235c50045218a4216942cb89968a43166c2f585d90a4221e43918703134e061495589c4943309544d549c5938a01b44c089ed8b3226f24e2c6d7077a3b824d3c255139121e629082551302271410a89aa8a4306142cd928907b20f744c289f913ca276ca2789e92556269c290821518711486036823907b21f0c29c837b12621484315843f13c107a6187887905ba166c05d81d5004e006406882370ade4a241ed83dd13da295c53f80e1143204143fd881b305207a40de8a2119e629b250cc3db099a129452549ed8b3602ec11b856f251229bc4f68a1914b6289c07084d303760ed49854a19817608dc3e2867512524fac50c4a6f936a4fac4e449ed87ba0f6c679859b017608dc94489ed1f160f0452d8a6f01c2134c08287f9113a4d3422484a5149d3e2e2cd80bb2e8e3e2c16592631e4e0e2c1c682832556193c74149ed817608dc12a89f913da1f1433a83c103d93e2e0ea895787b656a243cc30f0b36165c16e887903aa009c00c80d114e626f41e4928912ae0e448d5864f2842295453b89f101c2134c33f863107765d249fe49b38522405a4abd2ab12ae01b44bb495781761f3c7408e7d07760b2c4f88e830396193a43cc1d505ba009c00c80d10b2e1f3c2cd92890bce0f3410f8245255629545398977137a02ec269895500da21e473f8e7d13e20dbc1549671141125561ec83dd02d605b44a7ca091297513c530459ba512009c00c83db1296254c16e89551f1624ec06889570b3616144a49645129d255e4aa8957078226ca7c5c67f004e00641ed859d0b3e161c4a480d512ae253c265867324ba112415b8f8a936716542c1894926d2253a2f7c675291512a610f83cc861f0c3ca338952861f0f744d984a9061e1bc4284430f804e0064187815928bd0c3e0138019289612a495582dd0c9e509c11f8021004e179c00c919d040a4684101972f251a0c3c1c982a927060d4c2f79794a84329dc3e38a728bdf17bc013801907b2519cb9c972889530b74254928928ce4e041c8838725564abc2f083d907ba14249139420a8bf512c10253818bd617641ee850b27021422254c23f004e006416e8d070faa12a4a25d7f701a912a601385e7251a0814b9782a902b200640158021004e0f6c25484850fea293c525882d0cea5e6aa23d2ab2e6d50ee0e28300a84f08fc94d54218882523477b8ea913611a7e33a9791136a27144af89ab136219fc34f49b3804e006406889b2a81700ac00c83dd0a16142437c8166a8030e349314e7d9cfa3a029fcc7c71ce318c473853f787b60f74a9053f3899a29524d9d28907b612a424289b3147e263c07082dd1496134c33f93ff149e5f6c12a89e2a7e311244f653eb81c2134c33f93fea7cf29ac50e83b92d194f1e4cb857514d54ede013801901a94e560b18510a703058c38153778a12142c37f8166a6df0f641ee934782ee14b2983c7132d4d1f363e685bea5eb1bc4b7152e987b2193c21d52898d2a0f641ed80f9098d49be11382210401448e83b91230562416283bc2ad057241da91cc3db289647662548a46a3af1a2425f5189838e4cda3cbc0f90f2d45661c3871506c20d7c117817d2f061efa226c64d0899452e11f820087130e249e3510b847650fa879cb8906f62b5a864d0d9062e445a7e0cfdd064a44aa7cccc250a76) (q (ReplayFast.packedGroup 6 0x145c89a403987b20f6c01c858727b603942cc85950b06154416f853712b625cc4b8893907d6112405e8f7e85bf00e407285950aa2160c9ed8587146626345168945089202f41e7403985be00e43e9854d0b32165c2ca85830aa21fd429b8a33147a28e44c6867313a611245169289264e273c9c289448feb25e44ad897d12e619cc4e9844912e24a249938961270a24e22a8c02b0042009c00c8a2b0a6e1fd22a6c2df13c600e2263c3c7020e27421e7c3d907b60f747bf85171f090b7e0158021004e00641ed85390b2a235c3fa40e587b2039201cc595007103969ed8a0c8073146c526400f9326003c01c89cb13c9038e2d1899680730f64b5383db07ba14b411387b30ada075401c895726de00ac01080270032038c2ca87f481c7250c2ca823507b25a9c3dc83db07ba14b411684c7044e1ecc2b683c504421eb49838a4d148628fc52785ad037a1f0c3ac85c3264e292c4a489c101c258f201cc5970b42291a007c3d913265a9c3dc83db07ba14b411684c7044e1ecc4a183c5260e513c01c800f01c650845208a7703aa11cc1ed83dd0ada0b9452a8a730cfe0ea42a840e39312264a007c3d913265a9c1ee852d04421eb48e98039132628041ec96a70f720f6c1ee852d045a131c11387b30ada250c9b7856f12ee05a41ed8a6b14aa11247a2847b037a16b411a83c5079e003c46588cf1142202c9c880e113ae0b7c4a9400f837a23e42a6879f0246526445288b701c603940074a01940229061ec83dd0a5a089cb5387b312860b944cb8a4113e20b9c1d48a1c948308841139444942b4c1c50a853b14ed28569b7897694030f641ee852d0442170a4c6c5991319264e9288a608f0b057c1c583308073280401c87851326166453049a3879a1d1c21d494d929a168c2d28a4e929b263c2d089a28f0b00e44a6878513cb265c2d18a468f0b00e44a68785132e279450a8a7714f62904536489180da2242520c1630df24ada50ac5eb0bb21c8c29c897702b208ec0fe92b7044e1c0c4f4c38b035d279601c894d0b4a265a4e9c3d907b60f744e9494d8b2a16644a649e3aa72511a4e9d16f0a2e456a4a6c51b131d227e37c8a568073494401c451b87b6235a01cc51b129a00e43c280c113c91e1644f8f3f0902285201ccf8b037a14e44bb85350e4615bc1ec83dd148e168453d87c307823cfc50a803907c2222c40887850a0e057c4f886d72236145c88247858eb217ac2ec92b71e7a1b4c38187850606249c0a2887d0242153a4a6ca0114c20f6c2ca88d71481146e50083db0a36278c53287d30b2a165c2c18a4114ce29744f489d314a211249b48f5d14c602f49ed894c93a74a24993858713a625349c28a6293d30efca0089e893c7278c28d81d51402165c93183c10bd600ac00c8a8114920e341c3897d13f2059c17e8ef493c7146c0158021004e006444f8f3f142a12042ca8a4d1fca141c37c89e31e7a04fc52487f49e7b0f641ee8f3c9fcb0754015801907ba143c9318a49071a059a79ecfcf0a2e3f5228dca0114c2146c7c549e5804e179c1ee89e50a2e0ab408382a71e79279601385e707b20ab44f28f389f7744ec28b912c9f6f0e1417e4a1587b20f7450a4f8b87b20f6c1ee8a6b19e616242c58a1d148e29ec1dc889f1e7e120450ad0ef0a2e43a228dca010a3629dc5308a55149225dc29b8a15146d3e1e04697369e7f0f641ee8f5b0a2e3d8250ac803288d2836955843c8a3726c40de854503aa28042b7802b00320f742d48a7714c2291c378850f020e275c524897702ce08d41c690130a3613344a9489f87b20f6c1ee90fb0a2e442228dc449078e4e4c34180e7113e2294463851b0a9928064c496a70e0a0f641ee944f26de1eb429682211e7e05a44a1834710d608b41ed87b9098e089c3d9856d12ee29ac52a8a01132e08d40de81072986275a500c5eb00560f6c2d181fd288a291c28382fd13e2112484c83232109272e2ca8599131d2626b5387ad07b20f74104852c92870f641ee852d04425a9c3d6944f1412170c99393050b2a165c50689431312280450a9385020e272a79fc36707993c0e1ee87030a1d3bfe38a874e9deb268c533813f07b20f747dd85171f6d39c615b82ad1e7d32d616f809298a308ac3df4a6f807e18145374a7f865e142a537c47d2a0a561252dc6052cbd296638a835e94af057c2874a27838a0e92510d6930822109c8b04a1186460c847fc49c987b645c44e4913d090e3dd24ffc0272c0d27d61ee85990a11272623f89c893db161c17149e5820e0a9a4f0c18b1fc9272624c8f86871f0f648ae838e93630f6c252438f93925cdc4f289ff255e27b44fa85d92e6e1784329865513da26c401385e713c20e3c4b5806d128a0b7c4e782a704be400c158903c93eb27d44d88a03850640ea4fac291136127b6b9b89b113ea5e624f2d737136227944f689f5051e3c324fac3db1dfe0f6477a97370bb2178432985872e863c0a4f6c9c906fe3b1a4f2c9c906fe2786b9b89e113620f641ed90cb218e404496c928923fe28b24f0c28d13612726b9b89e104aa26c24e0c6810cfe26d64e89289147d26aeb14807a933f1ecc3d5874e93371f24b9f426d8c2609b24c8c7b30f1d26061e283c71395200e1ec83db2e051f062c593f68d3f11cc9db45198a32153a2cfc64d087508661db82188a3b237428c851d23be) (ReplayFast.packedGroup 6 0x2532401c30301c600ac00c83dd0a16059c9928255137916163e5939683d70eec0f54551aece54ba072c235047224ea071c0e301ca269c4fc40e38bd61764072870307ba0064071802b0aa2059c2888585101616544f88551004e00642ec80e50b0a179c08382a72e8e0344071802b02ce17ac38182e110063f02405c0270bce041c153801901b25d1a401c5eb0bb2039438183dd0032038c01581670a2219d433c8a4b0b2a29ca3e9c37506f630e234fc0d12e8d15460728585004e179c08382a70bd617640728703001e0f7428485512c31161600785eb0056009c2f38107054e0ef41db83c113be26140e2943d047e0e943d587b705fa341c1a6943f1ce2008408589ed1ce5038e2cd858501ca17ac2ec870301c60f6c34f89ff09491a7e013801907b603644e2459b801e0e3a2c2c0e50bd617643818159256d072e2ec85e10ca9038e01385e713ea038a072c0270bce0f74072815f0396142c2cc80e28397039400785d90bc229dc53d81cb132e0e3c1e08585011a26f432a8a370c6a44722c2c00f132e009c00c895301a202ec7b141cb94ee03940e59380890318d44de41cb94f6072c535859f0f8615bc2d18a470902166c53944818fb25f9a072c48101ca265c2c281cb14d51616072858514e61a7c3e947f58b0e4fca3e9ca4712ee009c2f38019020e0b844de92ab12a6035415380bf00da39f234fc0e50902265c2d197f68b831f64683458581ca29dc2cf8481132e29ec3e185850ade168c2cd8a468b3f0f641ee87090e16253a2cdc7590b5a19cc1f584c711b2237447884b714aa4a2440189d71a7a254a25bc8a310fa132c22484b72681161607284812702265a072c48101ca4ba42e04533801e4aac1c740e58fae03949ed93051275039607280fd001e008400c8091071d12060ea848114f6167c2c28a4e8903166c34f897714ee291c2408953020e275c4018a5501ce1a0c2994481879e14cc1f58a730b0e295434184808a671f0c11a8955098e0f641ed83dd0fa629ac2c493370aca06dc11387b30eae14cc9398a608fa71f0c11a8955098e0f641ee85ad0eb206f410e963d11ba2824384894a879f038406f83ce8d3f1f4c2e0c00f071e008400c80948b3f1654bfb459b83aa1616239859a8a3b041c4e6837f13fa26bc12f94548a33003c193c067071d091e3d583cc81c7041c153800f071e009cb039794801f0f641ee80e30a5a088400796a70f5a17040b4936f260e513c015801912ee29dc50483730a12142c369813b2346091c53d86ff02ce27c4a188a1d05ce57e4432885f075e0c9a123c00f07ba038c9b783d90a5a0884b5387ad0b8225dc9838a770a12513c28591a302761b4c1ed87b30aca089c3b987c3270216144cb823507524f9a071c00f004e0064071869f048e4ab4405851914e614742c282e101a248e228ec00f01c6091c956880b14f61a7c4cb851d13e20efc1ee850b0276142436985eb00560f6c6798a1d05fe4b5c50482e728d621d4430832706d226f228cc00f01c6091c956880b14f614744f884c70d3e265c3fa85af0bd600ac1ed83dd07d61f1428c8cf30aca287417f875725ae282438697308a33003c0718247255a202c53d87c507d61a7c4cb851d13e20efc1ee85090da6131c3fa85af0b0a29ac0de875924ee249c48e887d0a322362123c0e3048e003c1ee815f0a15091e071859f048e27c22cfc89f01c6003c1ee850b048e5bdc4de837725d2038c00796f70fea1a7c01383d907b63e1c4a9843d0b0e069c52a859f099a581c8ec489f81c6091c53b480b801e4bd23fac0e314c2091e1ee800f0a16057c28485eb0bb2091cc0193870e051a7e071800f07ba056428540e3801e038ca338a6081c7003c071940b0d3e1fd429c85370fa628ea3fac97b0a6a25ac3e9c0e525d1038e00780e30d3e4c949c040e3801e0f7498b89770a1214dc51b823f0faa0f644d1400f8fa6003c92880e3132625dc29b8a368fa74944071800f14925bda2c1c3d902223bda007c583001e3e1c013801901aa009c00c85a301a1160ea2392510b0629cc4018a550fa611cc92880e31326003c01380190cee03644e9858d089229aa3e9d25112ee003c05c856f13ca291c11a85a10b1229ec53587c50cea5b9a2c1d25101c6264c2c1859d0d3f25dc29c8a768b3f0f641ee90c50a2e433a2cec3d90b3d160e1ec859f0b063e1c2ce810724a2038c4c985af0ade291c2638a7713ae1c2406f858714aa16842d185890d0629ec4cb8a6b0f861d6411b93d511b9167692889528b073e1c34f800e81cb5a6407240e38fa616642c183d9087a038c007802723ed038e3e981d50b3a038a3e9c3d907ba14b411096a70f5a003c01391d30b06581c21e4583942a28da2a8c5eb0bb207ec2d28f028a9b08ec0fe82df844e06ba01cd55707c1003e00782df007114761ee889e8a3710c489944c7878e120608389d687d719fc34083cf94aa4a244eb40399362291c00789b105be131c2cb800f0072146c4d8969905be293c7c38949149627043e2858314861d641e785af0ade16644c78237037a4f5428e43cf81c2037c4da42df87b20f7416f83cf07d6121c2a68f7285bf0f641ee82df13a612047ca85171f01146e00780390a36154429a8595029229322a8c5951455153628b8f6c87d70f641ed83dd1f750f3e24c847f079d0b7e1ec83dd229a))) (q (ReplayFast.packedGroup 6 0x4004142828120b62194824480790c20b842c3824f04a225544e38a25052e201cba390011146205a403c955144a094c40383b506fe0cc40b189a092ab21844a682530cea254c40383c1076e0dfc19881631315254e2c3824f04a25d1c812905d02220a5c76f82831359253643082e10b0e09444df8a7d129a097c5058951143e0a5c1db88a32e8e205e1408111102d2546129824f04a20e9c1d287b328f52536129824f04a2253450f8a2713320f044a7d001056240924a6c587049e094414b83b72001252e1db8949852e41724a2c2210799250e69c941e927708fc9d14939870e296247fc2511d4a0ac476f48f984a6093c7b748e194260edc4fd48cf849e09441568e94914b161c43683c104be261a451c24f04a20a0c800489f849e094415682b90506401a430c89f10c122861289746913f161c160924b05c521b6129825107820edc4d68a2712fd218653c886104a609441e083b71436289c4ca48178bb6178c40b8ec110cb0e1c328486193760094128801710c229c43ec869f0b0e094c1278251144e286c14b900104be0954503851d13dd21862c382c123d9217e122929a902f093cbbb45bf84a60e342df481390260ebc1dd898a902727741da8982900f201c4ee83b713ed201e1de83af1449200e0bb807e8feb1bc43a845878b0e164692889ba8b0f161c16e85908edf1f2c35745bf8df20cca2c8d2510b0e1dbc3e088030b2216fc40385bd071a1fd2403c01f049e094400b8ea9011e0e2c1c88385100e18c4405d113055a41ba403c253141e30e451183af2cb916fe129801f0bb6009412785e304a2005c8c78e9b011e091452492c525361944807880718722d942df80d0900f0dc43188a1313f60edc8894803a4a2254492885870bd6134c52947f584aa27ba3e0d25114e11dbe16d85868ebb405414290e48b23094c12883a5074e08a43da85908e7326cc74145ef9e4a0a0c73f45eb81f21a542c845e78b46058c28945e1850a3d9a2ecd1250626422a2dfc25302ae0cc22cfc2b91d5d167611c806d0329166e3e285ee8b0f49444ea458585c219422c1d02705063b82015c1d10055152622a93f48497092c99e45338d1e0b62290c00f048605549bd94710186045a28ec37f1a0d146614b8681262a1a82254c7b30f5a12a41d444c7801e4d1406493a489031814214976487d700f430092de87bb003c37887b330124baa1edc3a9074a19a4ae243d983f602ac9b543cf99222d9c2ba8c888737183c2fc9594861f4574126c30f049a10942098ef2871f003c3b4876d307d0c9e75c8ebf0d7a3c2a187c24d1dc61064773424d884210cc216912e820f3d7c88881dd1fa500ae12982510ede0eb2013c27f23b5006630083e4801f041c007838f004e179c1539795003200ac08892aa80570e440154019801e006482790de81cb1f44a5e40219d463b2a00cc30f020e093420780e506ce00842ec85e100324b643298327012a3a5c4af43278bb20c3c2f0824d081e194c01580210032166c04985830292276a187c24d081e003c010801905c20c9a126c24d001e008400c830f064f024c1c7430f861e1674015430f820e0b8a126c0e5049a0c3c7c38976861f093451b40e58b360394088802b2a72276a126d5390055066e38a836281cb061429940e381be4d94c1440dd806a26aa015c0e300565f7c53b402b81ba038c2cb87cd005600641ee932526ed037606e80e3001e0f641ee859f14c2513c9b78a0912ee0dcc07282e1284229cc1f5824d132e066c40b89150e7218c44de419ba6de25dc11a83d907ba513c504816b001e066a126ca090f8229ac2d684c70b3e17ac015880b13e20bf4a188a1d0eba0b9c470886d2639072e2d2858481cb4dbc4bb83d907ba513c504837302d61f04535800f12a608e4072881303370c9c0cd40e592a60f3c2d684c710c6201c28e95f9037e0b94a188a1c81bb038c3e0800f07b603743e680e514d6254c0e5824d061e161c5238a55089245a2126c0e301ba1f3453983eb284203944a981cb098e1f0453587090b5e0f6c1ee92e9146e57c4317916b22ee15248dc41cb81c61f340e58a7309b64ba451b41cb861e1fd452340e581ba3e1c07187cd146e093406e8f870486038c3e0800f0bd600ac1ec81070f9e46ac0e585bf01ca27c44cb8a6b13ae0eec17f8a1d037a1d7414b839b10ea243c28c8481071e069cb88451986ee26f2240c00f09023fea126c0dd01c60f740ac85a50a1503962f5802b0bce5b247db929a81bb200c06e896501c61bfc1ee80e512ed065e47f977881bb038c3e080dd0a4229ac37f83dd01cb165c28440dd81c6148442f8519049a039437f816d001e0f7406e88130ff2065c0cd813b06ce144493185a1132e254c52383cf017a040206ec7cf020e039437f816d0b5e14543e0802b0042009c1ee886301ba14764cb84c712a606f41e78806849b146442f80e310c20b841249387132e26f453994212d0d03762d98597049a498c288879106fe1d944c081d30a3a1b440df80dc90c30d9c80945219006217c00c802b02ce27c428a80e3005614842cb8e5890bf200c071880b264a27c2405c5a507ba1bfc9ca4803900625dc405932501c5202e4058303005600641ee81670a15202e40180e30b2e25da401c30301c61dcc007802b0032200c2d285a102ce5ab4405813f07763f5a405c00f1392) (q (ReplayFast.packedGroup 6 0x575a4fecc2b0ae230d24fdc7130e9d27e683e83111f8d27de693840c93eb13bc29649f3852e5d2ca3049f180c257924f7c64b0c8a17c24f6c5752fd502f605e922493d71bc43e4895693cf1f3caae49e5931207fa4f1c46f0cce1e4a4efc2ff210121d612e929f0c3a5f5a1a1c87510ce0d0a2c9c23f0f9e071c6bb859325a5277607b802c93b716843ca49d98476089c0fe89d7818603244bd48618b1a071c43049d5ac96130cc1d49d389a62a5238bc52b28221c5c17e40018002002c0a249d1824213b22f1c5e30bb619524e7cf0f22a210a48bd44b78ae219fc25b49cd8f8a19cca0f49cb8c021b74bab890509aa53f2290c14b0a4118fe06281168c7b18fc2e2863c939300c4a5949c78c3e4592007c00f1c351b8e00786e2938b003c67e49c3801e3502105c00f04150496007812489bb003c26e456b801e15aa45ac00f11691fde00787f68c2b003c30a426b801e09aa27ec00f09f927060079824937f003c91949bd801e4e924dcc00f301126de00797d8936b003cc0f49b3801e60024d8c00f26e126be00797e0935b003cc1f49ab801e5d6a4d4c00f2d61269e0079510934b003c9f249a3801e51b24d0c00f28e12676007945a9333003c9bd4997801e50aa4c9c00f2829263e0079218931b003c942498b801e47c24c4c00f27c5261e00792c6930b003c8bf4983801e49524c0c00f235125f600791ae92f7003c8d64979801e46c2016c00f005917c600785f092ef0ecc90a497384aa25c66818c3892d71b2c2aa84fe92cf003c8ee86690249259618f88e3101a49a2499c5fd1265258e8028eac92c30444255495f8c9a1c4ca9e495d9e4a0a147aa467b8bae19ea2cdc3b70b35256e3ea915892af1d8c7c442c78bf20b1a4a9d193298125461c28d1c928305ccc23435d82f20d72232c68d08c924fe0348d44927b01a4673493980d238f247fc0691c7523e60348dc4919f01a46c748a580d2344a451c0691c7d22860348e22913f01a471a481780d2390a409c0691c15202600782c10b0e4b6a027c5ad009d1f061e2963c8d3f5c7c289467b8bbe5b7a2f6c5752d1917a68ca91908b7f4ecc4024591878a50b21a0c0f72e3109961588eaa805717f433d40258b0e007c1278251002e00ac34f802512b609943e582972002164445088a304be095447f8809011d099640980fd12b600942c38253049e09443e08341052e4004821825f04ca0b9c4d285bf0b7a270c82d85f90c5e4814452434192b6161c14b834111f2094c1278d27004a094440b895712ba26dc29c90568683256c01285870bb6093c2f1825113520a5c800828504aa2542012c00f06821a7c49c80cd005624f4992825304a24b342c385ed0bb600942f4824f0bc60b843e78a1b23ee488c14b83af1a6a27bcb6885bf10b216f4bd3889f200a24fc467493984a23cd434f802b264a094c96685871272286a49fc02b0f9e1a7c1298251259a161c50f89bf075e097c4f9851d141524f62c3825112820d0434f893f019a24f249fc93f04a6094401592cd142e19dc12882ad20e124fe129825100564b3449f858704a2287c4a0c297277524fe1708340927b094415b93af1e75227ebdf8a4490b303bc41f459f889221621a0c95b0056204c3e5869f0b0e007c00b8341127a0ebc49f97e70a3a023c4a0825f113e233a1a0c02b0d3e0d0499289ba86831a7c01588130f96488ca13895b0b0e093c12889530b3e097c14b83408b3f0ebc2cf8809afce23e44ec459f875e161c14b801f04a2005c04788090a3a259c036859e9013161c06f8367078e094c127839313d630e44b18d270b5a06fc11c806d13ce14e40b6880892a71a7c4ad801f002e29242df8215011e254c1d789d892a7161c14b83af12a6258a4adc69f04a6094401592cd264a286a4acc4d9017e19dc92c49578d3e270c10a89a892730a5c49c469fa4a21a7a4aac30d1f3d254e2c3824f04a2097c0368e94928701a46d648e18b424e62409d8690b0d1a7e4098251004a005c15682b10d3e094c128802b259a254a409c25304a200ac96688131435228612888e0902709441278813076a4004450802b0b0e0b84124929b1286097c4dd494384a2093c80085db0bc6250c12a8817050a25464ec905b0b7e19424a1c25104a6410c0148017135223e41bf89a502ce0c447d548139142094c128802b259a161c17089990d02250c40991ab0b7e404c1bf8959133a0d9c4bf8987129b097c0b5870b0589250e2c382e1049e0944800897f04be205c4c348a184a2009400b80d11e6a228449cc2512f3d238645188a59d4a0444ba3486d80d2375a430c23b2fe9201e3e289428faf1f5c907402b900e25344308587049e094401588a50cea254c436825f11c1229601588070b0e093c12889c7144a097c14b900106830ae4803402b900e25342c3824f04a200ac4e3825f129e161c403886105c2253401589c704be094c1288a271342093c1dd8f2313ee04442df88cf0b7a5e4415990048057094c12883a70eae289c015833d0b0e1a0412787c50cea0d0445288e1855a401a1a0c587078e094c1278de5204a423c12f8341137225fc46c8575123a507a403c587129a1a04129824f04a2201c0158a2712a228144c389a9142615d41e087c50cea40941428942900f253443088071426238433a895290cb094c1278938902f176c12785e304a2) (ReplayFast.packedGroup 6 0x28b612e87b70f6221d4beb87010ca9182e2db85b9027a4b74241856f0f6e1ec42da860b0a26396443a801d04fa0e0421e8d730955182e197860a920b108c37c860a91d7187432948e78842106467444238ade16cc112822b2abe23ac211813b03be08045c2442391d63514475856f2abe04f43db822b065e058c19483a9072e177c2eb84230b6e16e496e838d06fe4a8413c8fa50881108e1e78d4111cd107e20f842319e123ae241847311d60cbc1948deb1b46180c6738905111253946e948eb8b6e16e409e92dd04ba120c2b78225045616d410088eb2fae1c0437c92c91cb210f42558111004650a2475c56f0b6e16d4aad833891cf16dc2dc8b7916f9182e2b78a391cd915fe2db85b50b72006c00e84a7aaf211c222ec78d079d04f609e845d1bf504f622e84a714d204f46f189ff15021d1c2d985b728a2239c11785b30b6e08940d685051bee579c6f7445d894e2a0409e8de30e8e181c534848308e608bc2d985b7044a18141ef88810fbe15fc22e9451030a239c0d6850519aa0134a3c8d6f0caa145c30583f291cf120c2b785b70b6a16e40d3983714c6396222eca81027a378c3a38a690ade16d42dc88eb306e11744738e290a1611c40d3963e91d715fc24184730c0a129c1ef888123661f7c540813d1bc61d1c2b788eb030a35c44738cd50a160a0c19795cb04d923ae2bf848308e6181425383df11021f7c5408d7111ce51e466a457f894e29a409e8de313fe2a043a38d691c2a120c239860507be222c40885b30b6e51440c2857f034e51e4671457f8ade16dc2da850b1cb234fcab481190afe5772253ca69027a378c4ff84a711d6104c2128e0c91d727fc4758dee93ff16dc2dc810e91d710646f944a788ba129a2bfcd3f062236a222ec447150204f46f18a69090611cc2b78d711bf61814a72888711a6239c2858a3b148a0cbc4ff845d0ee6296c2bf83bb1bb9239e24184730c0a53944458811007e55a428292431b66353c08c8311028e077c6ee44a794d2129a2c8ca2d1be6105c67444a79bf638a4ab38e15082238e222ec4830ade16cc2da85b9050633c42538e39022257b2203c431083e10dc67495971c19076671c8435083629820ebd3611cbd050604d802c827b293c09d8a81027a29a41b3856f0b6e16d42dc8d1311d6142c72c95690232007420381411bf649fc22e4141807617e4142848308e60f7c6cb888111160c4451987df236620446d4927f02820144136953511ce481c0eb81d901ce1642689ca4f150204f41428a69027617e424184730ade142c689956914b610ac5194a4f94d2293cae18d13085e10ac530ca6119e1344eae185b70b7237ec6f784372a823382527ca810c560f5419784830ade1edc3d88a4f0e46344c6c7d6590905293e3158d77027923ae2418473073623ac44496050b9a15bc09d8a4f0a160c442484d779bc6120c239839b11d62224b028a6c9a5b00f46964d578622296a22ec45d1b4d29a6241856f094229a4241856f0b6e16d42dc84ab088a10ec05580591bd134766b1828319b929ae01e814724ce0f82534cd1d14d62a043a3856f1a3a181cab08a6894d716dc2b785b51cb2007408c80150a1655a42078a810f6e08ac18186ff075229ac536ca6d1ba529ae24184732c0a00fc445881114d6051c69b8d458572355a535c6051a8234dc95c818514d535062d983b5078231ba535cd3714d6077404781111a1533566788cd519da34f628b92069a7316cc2db8d3592e65ed268ec4830ade12ac2418a81065e1d1c2b787b70f62344e25095c90f263992526c56f072e1ac424184731cc629346fd43cf8b6616d41e74cfd86260c8c6d14a2d882210746704a2b8b6a16dc5159547145a352a679c4191849151e2a38bda9503120c2b78a811911339e30183132ef53226b328482950312ac1cb85e52b9129f673b82b91bd529ee2db85b51b56551c7134a77857229ce2db85b51b6e551c7284a6d8572380a52dd4e526ea296a535ccdd031a3772533c62f0c662d1a532c11f1b71298e01195f294c3565c70a4a5d9b9633c40c58d4e94b3296c302937529c929566f18a552fad295e0c6818f19b1295612e95cc94a736ac6d784af1b512946070867f0cea4962527c03b2f01293630092ed29c9292e6d885171b5128e63bc877d1bcd28de146807a890728dc2d984831472292c6154a378b66120c51c8c2b0ade08ac5218a369473120c51c4a3d947a398a525c56f2abd291e6ee83231cc5291671485471c91290e0b1914a9483044402094f9012528fe00d8092947b0c4c6d94a3b9bf636cc7248a6f1c5128e62d98255178928de24185b30b6a328c64e857516e128ce1888db2945b0c9472a4a2b9456356c1898d2e94570c941888db8944b077c6ec4397872e144a511c04b009a0f5a50fcbe10dae2f7a50ec01129f1126e35b86b91bee1246ab48da68907124424d848f0906389224dce2f08ee3902248c5b50b7248dc24d8d210922390224dc48f0936345250dc5a10de24aea50bc7b90f5e1a4434686e78dce1d3a50acf2320020abc79344a986fe12a4b7283610f562512294c7d5128a14a2509c38d2025283e009801b0162023c0d497b88def01049ef46e78dee1b9c2f84a0d8fb260d2505d64b282128262d094ca940f03cc07b8996940b1814ae34a01aa7e0c0238bc71702f614b24ffc6070e8e)))) (q (q (ReplayFast.packedGroup 6 0x1eec2da80072ad20d8430581af1cb2007428688311a76369c0c78893067e60c46b348318a1a16dc241809b0ade16d43058e590232001cab483cf081e11cc4188d2f063621fa418c3cf060e20c2449c5b3161121fe0c7803d2a1a21fa418c50d0b6e120c04d856f0b6a182c72c8119045e04b43dd80072ad20d841e7840f08e61814a718281051a1f9c694930d19a51f9e0c792b88a1b16dc241809b0ade16d43058e59003a046400a812d044a08bc0d780072ad20f3c20784731bf636cc6a78309007a29ac1f081dd1116346c40881452a961432305cc89000e55342f295c91b1d001e003826d9cbe0ae46ee400790ea026c2b7850b0a120f3c003812d04da093c30e822f0f76182c1b086c50be204ac1f4843d049e120c2b78057008600b422f84a08c17026c2b7850b0a120f3c003826d081e468c986848308e6182c6fb8db119da0c1c14694e28c17182c6d38ce11b6a064c026828d0066536445b460b890611cc01f96051102222c45787f11b6a335c0c9804d146d09b6241840f025a11cc11787bb06c635bc6b391a32c0a48246af40078ade120c284850b07d2103c0968473045e1eec12e83632346001c903860b1a7a292c6fb833f050209b441e888907be17f4728460b8ade120c2858509025a1eec117825d06c6468c20784731bf636cc19f87e707be22048d9860a8fcf1f9c6fd40078ade1424285848308e61f7c44080071bf60f7c3f3c5fd1cbd001e3ef8881112622cc09687bb045e09741b191a307d2120c23987e71496369c6d883df07c2171c00347e7912a1f9c19f860b850209b21e9d547234614221e7c4832cca04b4aba8d83056237321cbc61b0819026e0968231045e089411589ff0136372c6e083cf0f7604b43d885b70b6608ac118822f044a026c6e58397035e51443a786f91a6615bc2da8c2506220f4c6d04397825a27fc04d8dc1045608c411782251b960e5c6b087bb06c61ec430588310e9e14148d18dc91b42145c69e94c7293120c609689ff013637041158231045e08946e585b30b6e5144522815f1b8e0954679460b825a27fc04d8dc1045608c411782251b960f3e20c8dc6813704b43dd822f072e0d8c3d8809b106228cc1e7860b0e9e1be451e460b813628cc1e78831025a1eec117839706c615bc2d985b728a2057c51e8904879f27fc1cb809b1062182c09687bb045e120c2b785b30b6e08941e7947328a205740ac81b30cae0b8404984ab00364fb21e7c5b3079e056458c4a339062026c09687bb045e0e5c1b189ff0f6216cc6b48281148a1d3c37c8a33234636a41838c24948b16cc2db97ce946704b43dd822f06c61ec43a786f90a0a2912305c12d0f7608bc1b187b10b6616dc0c294510e9e1be428291a3146628f430582811ad128ce2d98c2506d63102418c09b13fe04b42b7822f0b6616dc112822b0f7606bca2894731062063c519819319a6025c08881ff149e351a418c09b0ade08942d987bb025a16dc11781af28a216d43d8874f0df2558c18d83071a5e0f4eaa3850a81370e5c4ff8e151ae2291c72f8d4f063600ec140805107a604b42db85b50bfe5d4c41888372366203c136833f1b66551c724812123c205143ee81d503ba143404d96071a35291e1cb8d71025a1eec1178363090611cc1408a471cc60c743018a5d94b637ea51ec505234628f2527c419079d29360968231045e08941158dcb148f468c51d4a45a346182e09687bb045e0d8c2418473147a37bc3058da8947b16dc2098d671b4e37dc19f83070a2e304251dc48308e637ec3058db29473181418d8a5a946738540c78d3e8c1718141838a5a8a1b08c41178225045629721cbc61d10ea194c12e89ff0a1a182c2c883968c1704b42b7822f0b6e1eec2da805725424d4c1b08cb52a8e010c285450d90ea4b243dd812d0f621d3c37c947304ba27fc2418231045e16cc112822b079e30949bc860b035e562c1cb850d1b9628b618d8d4e8c170894241822b26f221d4964860b02b2562a43ac6071465182e096822b046208bc11289ff04ba0e5c2868dcb0b221ec42d987bb0e9e1be461283171bb914362c8812d045e08940d987b10b6616dc3dd94510e9e1be46128b19190a2eec52b851706ea34cc2828dc8872f04b41178225036616cc6e095911c1a57540c98433163104f6aa38e10825b04f409685b70b724b74241856f1c3a1284aba95c0825b16dc2dc813d25ba09743db87b1072e04b443a97d70c0e1d1c961843d05ba4d4a22ec04302cd04b609e85b70b724b741cb812d0879108e67e8a3a825b15bc2418509027a144c0968423034e010c9608167083f03349ae4397884604f42b787b7045e1ec42d985b70f761434ac6860b072e378c3a5841f0db228b4a28920b08b928b609e860b148d1b662d98c24872f04f43058a2d0e461434ac6856f0a120e5cab486b1147228f447386d9147736e41868dea8db3120c23986030626369c1ef888711c61b646db4a39827a182c51687230a1a563421185b3184a239c5264a338ade175c1cb4a2d827a182c2b78905946a0e5a305c25d0c165f5a286c423027a09742b785b3120a5f5c2868a2d09ca28ac6124a2d8ade04f448295c31bc52416289860b8c0e1d1c964442388461dcc482860b027a28b418185b70b724b742b785b30b6a144c1cb97d102c656342eb94512aca0f3c96497351499) (q (ReplayFast.packedGroup 6 0x33b2211ce0719fe04b4ac44299881e0a646f189ff19c610b46f7440799f6380ca3c8d7a825b00cc096945c8533103c203412d8fd6203a072d203101d00de0038217006e03940968321084504b63058007042e379c15d82b11a16361402081110132168cb1040e581ca04b414c85b90c1658b4286803b064237646ea8dd3082634f430294da825b04b4305829928fa1d34aed4299806e001c10b85070b72182cb16812d0a1a0a646a78d3f1a9634bc69d8413007e18141f288810fbe34f43a68d288c1700dc00382170c16337419087e98a0e334a305c037000e085c30587e90a0e377419083d48fd3182c6f18437006e5f5c1458a23000e085c28383d513921fc4445891b0642374a305c037025a1d1c1818007042e08bc2d985b7044a03943058507035a25ca305c037000e085c28380e5025a00dc3a3822f0b6616dc11281ad2f69039601b8007042e141c6ee83211a9d00de53e83231bba0c8c3f482991b460c9469b860b025a0c0c00382170b720394021962d034e56ec6ea81fb1a16374c01b841328ba22043ef8d3d1ac61d3602b953281cb0c8c6e98323064a34dc3f48cdd085a580c44587f10e9a061414c8da3025a16cc2db80e5069634741c397b481cb0c8c1928d370fd23374216960311161fc43a6818511021f7c30582991b4604ac301812d06061eeca0982fd0726177c41882791ac6347469e804b29ba375407e89ff01ca0b8a418c7b704560eac003821705360b6c2258de70576342a3a6c2991b4604b418187b70456203c3a68d62901f00cc025828300f51fa614c8da3064a34dc095812d0606001c10b8de32b62173468581fb2d86069c6ee8dd319ba1ca4b0193e92b391d361a592932942504a305c50d1caa0c8c6ec450d800e085c27285010a0628aa0a0d5691b7104b609681411b9e0c8c6dd449180460aa20a0c09b02810a6618682988907001c10b84238a0e0f5214cc31105ca0a621e7c01128050a66211809b1a6d04b614c8a2d025a026c0038217025a140424883cf05020c6c2db85b909064b746a585171a7d12461e7837506ce08bc2d985b7044a0a640d78b2c879f04b418d85b70b720d9c3dd822f079e0d8c96e8007042e14042d985071a9e352c69f851717ad0f3e1e797d7000e085c2808367045e16dc11285b9013606bc24192dd261a0c6c6a78d4b1a7e334c28b819315c5120e18d8d28879f0d9c1818007042e08bc3dd825d06c60a641e7850106360c1c1ea8d4f1a9634bc36282fd003a34ec2868605007e34fc20994db1a790f3e18d831d1ab50a6604d812d863a0c5c6f5409b800e141c10b4007845e16cc3dd812d000e026c14c8a812fae09741b18483079e0dac1bc8c5489072a0400397d71bc604b42418473092236fc2fc828514b5124609687bb045e001c54097d704ba0d8c2488299013606146f185b30b6e0a24526872f28a2103c6bb44918ade144c04d800707aa12440c797d71bc60a2424184730bf20c6c52e4491800e0f546f1812d090611cc2b78dbf0bee142c28995692fae36841428d5687a751446e5409b825a026c0038de307a65f5c1428491106a368409d85b50b6e551c6874491813604b43dd822f000e0f4cbeb825d06c6378c2fc85cd090611cc1ea95b10a0a468c6848dbf1b9236841e894e514de1af444094e91b85026e09687bb045e001c1e997d704ba0d8c6f182850b9a120c239809b07aa0a648d18a3b0e5e124461c83071b4e00fca40449187a616cc2da86ff02be55aa04dc00707a65f5c6f182850bf2564c18d94a3106e0464407924301350f4e0038de30bf2120c239856f0c160a3c1e9813b063620d42888a5b09210f4e30580070ade16dc2da83d50e9a0c7418383d31b711d360038de30c160a3c3dd812d0f621d342fc848308e616cc52d8e070e5630e40af8b328c17001c6f185f9025a120c2398dbf1b9e539444388e30c16368418986b92b461b72305c56f2af50f4eaa38508867f0c549724299800e04b43d887bb0ea500c6018803d006a334a018cd3b006233820a0c1411a660c5c69b414186360c846dd409babba050c0908a24800f04b42418473045e16dc3dd85b90136103c1e780070c16050496e962d0a1a0d8c024829907a614143f48831007e5814440885b109233b466b833f2ba9212614694b7149920c66fd957d19c20a040c9803300f51fa63f487f110b6222cb02957d1b4e37dc19fc33f060e1e822bfc16327d90f4e0a0850d0ade14242bf8c88853315bc2db85b507a505063058007079e120c04d840f025a11cc2b7822f0b6e1eec2da8e151bde050402482992a8e14248d18363007e581402b888b19c61fc4a5c4299800e120c04d8def079e103c0968473045e1eec1b0887e8283050400395d3079d05060038483013637bc449860b079e103c43a812d08e615bc11785b70f7616d44188da904a6551c28491a3065a1b141b183952c0a538c30e8881051a17c4424827b19c654c432d82c1008636240a082989063001c241809b1bde0f3c207812d08e608bc3dd82e506c220c2449c60b000e0f3c241809b081e04b4239822f0f760074095850d06c237bc43fcda9060e20c6a718281051a35a49868ce28c17001c1e784830136103c239856f0b6e16d472c850b02320074ab4850d1bde34fc6d4830910fe3852286c5b70b720e5a003c3cf025a15bc11785b7044a) (ReplayFast.packedGroup 6 0x6ac22397d703ae39dc17bcd25056a2f620ebcde32fae00040d59575030e0bdc39481d685ef026c536803d1bc612ccad688830fc217dc2e68299006e18dc4e5869d0d7229ca000c09b14da00f46f184b32b5a220c3f085f70b9a0a640008e2f0d3a18dc1cd97d705ed0e6e6f18285045d0bdead08e328003378c1178001050a0f5a000c001013629b401e8de3096656b444187e111021f7c2e6822f053200dc34e863107360f5cbeb84af1cee0fc44e580090b9e0bda000c7bd0f62026c3578a6d007a378c25995ad1116204444087df0b9a0a6401880370b7256dc2578a2f07e2325c0009525094912ce536809b091611d4717842394da026c246848b03563482203c007042e398c2808e488707333453686d3110e238c445888110b60a6401e80371c2a061c70895691b521ae419f804f2afe5d5a14cca6d013600c42db85b9053108be04d8a6d006216dc2dc822f0533103c20884252a823852117c29914d9061e09d93d8813738e40c3809b0a2e38dc0c3809b14da104c01b8007042e140428195691c8a36bc6a386b9067e14e4bab4187830e378c1eb8a6d085608965368037050a365a0c3c0310b7258b4706409b880e026c7129575035634541578d908137001c10b85b30b6e12d425984230706143404d94cb1412168c11785b30b6e16ac3dd85b519722cb46598cbb16f61d643e181bd046a1f04626818706fe0d820c3c2350b6e16d42d98cb3037a001c2d582e505de31a41e196b528d6061cb45409b8a1a08bc112809a8a1b00dc2d985b718650e0e2118a6d082600dc2d985b7186600c43d887bb0df21d3c3a58383261a29b47228d6d0c02481c8fd83de88471124aa944078b6616dc2dc8ca687a75104650423185763462072c5df0bae194a04dc15f13d100c604d8ce1013633c40188007042e039467f872d0462140c20340e5807e026c0188cf101ca00dc00382170a0233b4a2e888b1022525c3f44299806e365a118c09b19fe039467686b705310396207809b00620d9c11787b10b6616dc11287bb036633c4a2883d30ea5026e018809b051a00dc07281930462365c7038031051a00dc6cb860328fe2124026957c81cb00c4146803701ca365c6fd426d8d6e281204dc09b01ca00c414680371b2e37ec04dc007042e1404018828d006600dc118809b1b2e00dc6fb826d1a761fb4406949684db343468b957c83b310bc44941ab800e085c2da85b92b0100c6018826c81cb103c07281d91bc5039620789ff0b223852018c1ab01ca00c21e9c40f07a50a66670803f0fd500c601b8007042e00c436986030532338401f945d1b2e2204443885b11c6101c2818ced0d6e5de43f584230652337466b83b72b71108e3918037045e16cc2db897324162d5c1e08cdc880f1b4c14c8ce1007e517444388e31102216c4458ccb19a6143c272850d0d720cfc3f5804f2afd0a6614c8ce087a727fc4738ce28063001c10b8cff0a0e334c670803107a60a66209829887a7001c10b8cff0a0233b4090803728ba365c440888b10b620440a383d314aa1b643a3883287a7001c10b850119da00dc1958cdd19ae08ae1da86bd05d9039611883d3035603942038833084608ac1978a7c845708c40728833112a1edc2d9822b120e06346ad86ff0656331c69b83a9076e31b2483c007042e1edc11589070a021bfc1958b3713920ea41db8b14884706ac118840707a603944198a230a72108c44a8007042e1edc2d9822b120e140437f832b166a27241d483b71621108e00382170a060cbc72a85170845288e11880e5106622543db85b30b6e08ac596818d14460ca419781631bd60ea45bd83b518d1288e3db85b30b6e08ac6ad86ff065632ec69b83a9076e31a24e4c0371ba6376469b860525e5241e01b8e071ab6143c30292b92ad2299244ac22f044a5dd2419c037000e085c11785b30b6e089461c8d03030a06b428393330845101e2db85b3106600dc0d583d301ca30e4681822f241600dc0d583d301ca20cc2d98c390b7216dc68186d3000e085c0c282310f6e1ec42da8b9d0f1e16a461d84731aaa34743bd8406906722540af8832920b10f430d8650906706ac1e98231006e00cc4828de30b9a1ca41488832920b22542db85b301ca5ed4141837f2ba2001c10b89372526006c16d82cb089622de6cd8f351a41225644a86d30a1d22563698007042e140cab4833890ff175c328449b85ba4a4a072c723046200dc0728747006629f4301887f09361b74483883904b60a0c999957c90ff1c8c3a38a7d006600dc90886b90d6e29dc241cdd92ad2368a072c2310f621eec3a58483031a03921e9c23103560f4c1c686d9806e1b621e9c037045e16cc2db822528a206b40af8c248463103c21b84210866378c4ff8e0c835708c411787b10b6616dc112822b0f7633641e9813b035621fc2078dcb28a210843a989ff1b8121fe112822f07a608c4115887f14ae372a449c2911b2d21fe6df8037000e085c30292f31b921404ab48dcf067e36821e9c3d31a6521d600d844a909300cc1418d5081cb00dc6f197d701ca494a1e9c22f044a06cc003821719b200dc2db85b90a0e0f4c6df840f1b2e0a0c6aa8d60867f180419f43d3846208bc3d885b30b6e089411587bb0e9e0f4a41ac44528a120c696183648fd700dc670921119fd182eab48d808a1b16dc2da8cd72a8e))) (q (ReplayFast.packedGroup 6 0xadc7cb4a0d8a6a30ca502c39113c927fe3ec84b493f30954be749f193f20c6c1838fb893d3095461249e58faa1d3a4e5c1cd039200b24e4ca9509a22f3a496c045033a068c2e6892d01a607bc1cd49c7816611ba4d9d15f2d25263e12f837123a926264d08116930705d40c3415b829a056c404496d8c2a5a7a254c2ef0951259e95984a492cb13bc2c49474926b06f43e283c10aea507c99c92fe92630a6ca9f492d804a1734022899901a524660bb81ae920f1814a7248e990120b62473c2cb19f1235602f805b030d22de114923523321a3426246cf826e1b3ca87489780aa020c44ac0530705224e1ce818690eb1814a764849862a5832419c1ef030d203602186d08f231d943c847ed8162061a3f5c7152ce91fa611f94428fcf593463d867919251f06236846b0cce15a23dfc187137a1b423dec71f0302594472e802d134207340c34001800228323ddc00113e11ede00093de8def000437b47b18002271a3aac001141d1d3600089e48dbf00044b346d980025072368c0012c691b26000910a801f0004007435780020d5a330c0010da1197e00088968c7700044b64637800261422b0c0010ac1182e00095a48beb00044d945cd80025bba2dcc001306916de000982a8b6b00048c645b380024c4a2d5c0013085164600091e88a1b000489b44b5800257ea259c00124d5120e0008754884700043644411800246fa203c001287d0fc6000898e8263000409843eb800226221ebc00127c10f56000938e8737000493e438380023dc217bc00112310bb6000929e85d7000449a42998002493a119c001130508c600091dc845f0004909422b8002473a112c0012399085e00091c283af00048a241ab80021efa0c3c0010465050600098352c6104f602195ae813726d43a7404f8082552a01bc00103de58d2018c4c327b90026000866512cd001e2fa86dd11d218ea000d5b114da00c401b8007042e013c0d58605007e000428180091bc656ac1128d9728ba5f5c147888711c6026c0d38dc91b9e568cadf409b8012378c53695ab044a28bc6b980308013026c53680310b7258b40048411084a3852004c5b9006258b40038217035600042818a6d007e010401b8d9728ba220442d80091c2204f46b4824f00ae4c3419e87a11b5204ac01680a92b3504f62dc80312c5a01040038217050237040d3811110ea552a004ca6d007e5174440885b0fbe001c10b81ab0002140c0048e27027a35ac69e8e28827b001c10b85030356389c0188041006e093c02b930d067a1e846d5812b005a02a46c682b11c5d0026536803f28ba220444687df000e085c0d5800103f600c4020809b08ea12bcadb8661001247bc6ae4009813629b423a803f28ba220444687df095e002433088af000e085c0d580010a0604f46c98d950a2e567c0a0413db0aa00c2000ca6d0c0a000404d80310b720f546a1962d08ea34fca728411095e22043ef888d2b6e198469498551a55013e69082b91a1500060009575035622da000ca6d009e16e401880012c5a026c09e8e331c4211d40eb8e62827b29b404d813d091611d4717413d94da04f42dc8031000258b414c803d006e0f84440888b0fbe22bc40881871c523824a4b8d3d1b6a370c6b5874d1b55061e01b8a6d007a04f4090829907c2222c4088145030a220442d8a6b0b7200c4000962d030e525c0eb8dc10e8e34e41958dd5045636a20ebca6d027a00f414c83e1110222bc44687df0136145c257800909d5061e536803d05320f84440888d0fbe00042dc80312c5a026c70a84af2b6e19846b898551b29050628b84af07dd04f602785b900620004b16829914da00f404d8037000e085c09e822f0bfa495c44087df111a08c40a085011c22389c25795b70cba00242278d6f03ae00349868db10696101c3f38dc8828308c4536803d0532026c11792571102013c09e8e331caa061c0a04231845e013c22381ab05ee06ac1178007042e1404118422f809e001c10b8e770a0239420c3c11f0136013c2dc8031000258b471084af053200dc3ef885b111a56dc0048d7f030e0baa004c5cf0b9600220ebc11f0b7200c4000962d1c220a6404d80370fbe216cadb82eb1ade061e19e930c827b026c5368007042e122c23a84231cee1404713404f813629b40c3813d08ea108c0278a7a830f1b4c0c3413d827a29cc027ca6d0c020a6401e83e5110e238c44588111102216c000862b045e00c403380370b6616dc2da86b9067e047c1f591bd11aa5d5c36f83c5046a1f0c0278931196504f65368601053200f41f28881111a16e401880012c5a16dc2da82bb0736075c32f82ed027a06acaa4413d813616dc2da8a7b0cc2294c257813c85db29b43008299007a0f9444388e31102216c44580010c5608bc1e880370d720cfc08f91bd2eae1b7c41583c50f860984027957f1259075e15d8a6d0c020a6401e83e5110e238c44588111102216c01b800703ae1ae419f811f11aa0bb436f8235273d075e1cd8a6d0c020a6401e83e5110e238c440888d0fbe16e401880012c5a026c01b81d72aea29ec32e83d70dbe172c1c184af0013113c00483f087af0e6c3bd8482873729b43008299007a0f9444388e31116204444088af000218ac117803100ce00dc09086b723ca5de4979896509d65d5c11a87771261075e3058d92800308bc6f182850002) (q (ReplayFast.packedGroup 6 0x3b54887842121f93c2e35786850d0e0492781c52308793bd63e886ef0d5d3bce9238ec29dc735ecb4e802d08be17c275cd0dd05223b1a757d64b08853a7614682811d393a9e97c8ea69d5b0bb413c4ea7a6be261a751c0e901d6265a74ad64b0c365a8c2054e838bba1794390822e9cfb16342354e778fa21aac3a0838e9417282c6934e739c6a06b2738d00b050a42c2736c0250406081402189bc9cc70adc1568f409cbf089c05b897c898f009426382009c93030c0648e489cbb35f42064e579afa3492434d769055a21a272ac3a102660c02728c3ab0392293c1d342afa0b20abc7b24e4992fa00b40c3813306c939167ac8f6b04da3d82721c1410a11271e13589c69c83058c27e496992d20ce24c9c0cd047a5cec9a281170a1a264a71fd3452492351271ecaf304be2c2265ac39b196928865ed8573168526ce91697ce8a37006c206441b8aee2d0a20cc9b308322884898841b229d1066bdb84190a3537365dc8dcd17e938ee38d86289af705ec6bd4d2b8e3634aa71cd00d050a4302345c68b16dd38de15c82b120b501d601980749c6b01840bb840c9c670ac415c90009c0f381c7574e2f85620ae4b3190549c57412415890b29c531eb4a934e27805a389610b81310a1d388e15380b1236a58fa710c3a703a537d66fa848d305931a601f860f18d1387615882bb1e8531a61428c689c370ac415c8ea49c2b145472c4b2d85162cb2361d747056e1b0a708cf91056e4452511ca231ec517862f08f269c1b0ae47af4e0b88e2156c2554d259a4a26aa704c4291bf5381e1568ede9bb310a46ec4e039da2106476c4deb9bd640da6fdc6050506591a6fbd75920e937ce9d890709bdf29a47f94debaf0e40b26f3c97912fa366a6f2c3ff0059378e82882ad2165377680382ad2049376602582832de1375e158904c9bab11cc52c4dd3a0c20ac48a44dcf85623a9a6e6c25f187d372e4bd802d042e06ba6adcd5b22c610cc77c4d5b8832356a6e4c6690549371e026804b203537168618f4b056a412a6e1d4511ac6195203bc03528ee01da6e0cda71b7f0a342a84dbb8cd206aa6dcc28d1e1d283e507911e9b6f5f24ba74db3856e3d5a6d8c2b905763d226d7c2bb218536b67a882bb21ad0c6618c96249a9f0e746a74dab854633fc32f433f867e44aa18cc48706310cfe87b8fdd067e423a6d4c1810e3e061c1d181aa9b4f5e6c15d82b11e65368e8fc90de9b435ddc15c97908a4f149c287496b92d6143a6cdc6190e4136563e5878e9b2716dc21183389b230c6c18e8ff49b1f10b421090929b1b1c6496a4d89845a088c0d74a97952e01bc5de4d858e320d922dac245242e49b42da4d838cda17c26c0c4b50ca535fe05882a89af713cc2964d778eda1da44f74d71896a489a600caf31802301a6b7cbb70eb62f82692c04503610eb61d687691a4935b630385b70e0516d630e85b49ad716dc2dc850e945728ac0d5499381d2264a49ac675126935a63dc87af0e9d359e72b91ea9ac7186cc1c4d61835634be1178d2e9abf19b430a4d5d82a600b26adc41d1e1d273e4e78d5b1dde10947834d5b885a10cc8a4485dae2a2174a4c4d57885a10cc85d4d518f6635426aac537196d26fe06189be9aa319b438c4d4f830e352e0978a4e9a8f173406c4cff803633fa6a2c7bb081934a622c883e98bf317c6208d291849350e3ea85aa9a831eec2054d3f91aa09da69dc71903551f6e3ed92a49a7319dc5f24d3785da09f2699c35303551c5e10387169a5f1da42f8496f92de1c6c2f84d2b87fa18a203dd5cf00f534a61078c8e9a4b1db42f84d098bba342266eccdd1d22063c7874d21a31638aa68ecfe71fd5346e78d8f2108fe3c7268cd4352ae5345e3d884088e331c7438c85f09a2b53145434d13855217941804d0f8582161c349868f1a1b0494b3b4d0b8cce06aa684c5e50e41340e3e38c8c8e8b1cfc3a281aa99ff008c0c14cfd8846469a67dc02513021bca678ccf119f644a4396911c99f71cac397912099e708ec0fe47358e6a4404889841521f901e601a85f700f133c685a90b10e5242b2676d1cb11ad33a605483db0545338e05380d0800f183c394800699c300943e589af0f1d28663128a1899bb064c0c58ff699b33b04ba090ac99af1c7c0c085cd13391bce3798cd58f921e3a669c27d137a25f40c34ccd8452088c10041f983f207cc0c34ccb9f2656d2455c4df11560f8265cc31b294532d60c1818699670c946cb4c97a16a0c947e14c938256293a644c6ed0675295e52b9116846726d41194c8592f61b22634c5f72a7531360d481a10b992f660d48b7d8342061a5bcc34b297d2cb6025860f29cd2c562e680d495c726f40c34a81825600b253ec1130216061a201c1bd0eb2100a53dc8b5147529de4bd91f294e73e6461c4a6f8166061a2b2c8b50ac929b6097818294d3180c01d954294cb25e42964a63818a00b2530c7132d5129765068c388137049404d4a5b816602bc2c8498f8e16263a52bc3251fa529567eb83252241294e7c682bb22f5293e21182fc949b133c5ba4a4b984a30c42678c36948f158c51d4a45948a3e041579068948b0ac415d8f38947b1aacb674a3b8cce11c251bc3a3055128ce524809685570e8c1554a2f8ec6074a516c4b50ca928ae45a8140871f0e3c0d54a25a34a4cacaa34a0d941a3092511c2b9141f) (ReplayFast.packedGroup 6 0x386c719840b050e45945cb514ba29639a28b7cec105723b2a8b5c1330755459615c841ca2c73ccc15c8ea094eb29d43ea83cd0446457c25581d70a254536870914b84aa5e8a857d0af0572438a69cc4331c1929d68a58d3901ae170453a4d2194e6480253acd21229634e406b9163284e29d2870d0ad0646438269cd14b22c634841708113253629d632b97a514ea1f9c5dc90e49a43458c8a58d2101ae341ca1387d920c234e44168b1e9a43458c17082db229a34848b25169825e0bfa8b2c657177220b488e831715f93486170916304924a6c32b8d39187233c415c8d209a7334e412a8bbaa2c7452c8b0d15901ae457e3ea8d069a73273c12a8d38a2bb3d2415d90b297cb3a8466e8ad897972f2c5f2515ba8ea081c52f515984921f541e64a25944a33e4a9f514ba2961f543a787130732283c7b7cf6f18f14536a2897a314e615e4586c7d306ee2c328a5ca0f228b5e8c12a8a729ee3136455245ed9ee217b28a1c9a7097d44f628785530a2544ee6bb83a6a26f123487b51358622420a899d28b098544c634f8946a25f5d24893512d895612942ac8a3aa1ff43fc2054a23a0aa04fc5264a0f941e0aec5115125856e0ae47cd492ba23e24ac88e5087a10e0c447e9492b8d3a443a3d2c3232e450e6649583990f493dde26c9724994f329c68a47a58f4a45542498f7695375a0454d511b998a445e56384d3195d444602181f703e21eda885ce250d3d44262658c309c231d2c2dc89ee9c1b384415d8e0c9e6b058c27e46c39e6a1b0a882c5dd254214ca880c2852059425e191830d212d43fe93287b0a1f70b64874c6952e0d4376a8c84c2a1a7030415f50cb87f2431e22b85f09feb089c7fa50c189822014346949ea0eb144c83a850ea17f01047cb80d481b303646be97a6a16b1be42f3458f8b1e592a84cc12f282d35463dc8d509727174c9774af798722bdc61c8b9306e62b62849c03d25ed34ae6958980a1171a1c3144bbf97462efc5de50858eca12d27f0c82d15bd17b65ce8ae717ba2f845a18bdb0f8a08d42f64d1d9fde049257bc37b15ed346e5cb837915b9121e68d8d1d090e12647f044699a1611a24a3c50f0a26251c2a99578a0fb5c14097c133025e061a5e3cc39178e2e5c3188c26978f18d4bff4bb9977259f45e3862f179141d62ab84fea0e3342c2374b0d86d22c32837c7d306d62eb2834c6630cce0a64337506198722e7482dc37b15fd401e3a88d69200d2d165a296049e731f3c79c4d0b8cc6342a686c6630d22343282cc58928454156b878b3096df2dbc402504f986e6114552504d931a1d9a825d54129621a4442c50058b5634da6fec7b910b237f2411c12b10451ef63de82531a4d3fbe33486650e892bde1b88af69f1f1f544fd45ed827e17b226ad00519f1132626a84c917a1076e8888f8f03b63fba676d43519d941261ce94e10601410e2ee85d50bca259a81dc5dd0baa194a80dc337202f5a8434f4f6f9ede2c7a803c43910094016a1a91caa0032aec64a84d3193d3fb63d987ab0e953e367f68f8d03b6443a5a2d1fb26fd21fe2ef887e949b2d9c5268b8094cf299c5c386351689319e2698c6693a72f744e98bce9ff7269c2624bb9977231f43188c7a9ff349941764bc397922b7c29c8bc29fef3744a084fbf9fee0c841868fbe9fef42341888fda9403143c19c8137140213fa7fac22103f916d69ab85b480f3105403c438f8fa20e3a44bc01b112d18de052863689fb009427e45f5847617d27f5c623238127362b889cc93b300944ec463f81d218fa33dc5e50cf527163b489c49fcf1b14aa747918f9e1e42294c3870a510f6624f83d89fcb134c9904e558d9a3952514c439145138b60bd8e2c81c708dc0714637803618da7e5c7c726212e7e3e98b9e9cd739aca084fc78e3e59427dec3b926f920ee145883a934b00944d2499dad7e26727ddc4c32c95329e2669441164a14e46534fb786420c8c7e54f97802648827c3d48301f533b62398cec8d371a6c8a88f97091a45ea729cf870916394a7c3d0cd08ea435a53aca751f0d360e0128d829f4b0cdca56850e8eab02b43aa4f9f815a02c42c8438187024d627ccc50f0a26163427f4d919b225222705ce0b09493e5625284711f2716242554f9194b2450a51fc013147d29d653a8489091e430a7c5c5dd003609ea7c4c5a90aae143a4d8d6bf136129d686b90bb092a434a4baca752e1a25d27c3d0e3217e122c8694f85937634924e2c2f5074d1b9e32087d1138a1b9a7c0c025134105360a681ae841f2ea45f08b9d17be083c5db4f7f85e60e925f9cfbd1fae0c448444bf198122fc46038bed041e2fca7b9c7c30dae1cca62fcc5f19213dc65ce8be1077e2d0a5bdcad10a6e2dea7b7c53719313db637d89869ecf17943348d9b03553d864bc852e9b07261c6c14f5f92ae074a7aec9b71b293d5e28581311cb125ae4b585128aab1554287496f92de06aa7a2d01d05063b52235c0b308d53d0e46a827a9e8319242f84f3f818603240164ee588f23b9279ec1ef26893cee3b28d949e731d8c0d54a03af320a445014d879b0e1aba799c28d05023a62791d1151ebe12648764f219e420a3c1468edc9e4342c41488ec09ce339c4147828120453c7674582831f41357e3d98d5e9e37116c2504e038916124c7ac49a38392268a20ecf1b1c0610cc20e90fe9e37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c49a90e316ae264c4fe454784aa09920ebc10b03ad09965ce800922ca151c5ce8265284e2d0c1dd90ac84cb2f741328be08a8f06240048b9d22ca151a3c8c79115d60db456d479186f241ba2a3c41d0012151a2b2d0e7064a0c4c7e4963720fd151e2a397b50f9e15949148945256915962a38bdd284e2d0c1dd90b30cee276c5e24547a5e22f7450f8be10cea439a004c0090313111420e400980122e742a381891cd21bc420e80090312151c7348ae70e7a19342b296bf10420c6c183879090431cf4b5f864b0c9a21923c8c64504621b7c6bb879105623ebc19690448f233374196909c8acb2bb466e8307234642722a3c1892401099633a90de83d702a40c8c2cf2dd906260048b9d0faa062400481eb0de206420f5c189083a002457381930c9a2f745f083bd0cea3b7a0c8c99f1ad234820c4c1890de2002420e864d17ba2b9c0c487430e7a19143258be10cea3b2c0c68fc90a0e438c4dd8505024a436c68585650a8e43320c4c00915ce00245ce841d0c961f543a780090e2626ec4da899f1ad216ac0c48a1b178a509c326862b17ba2ea45eb8b430cee064435182651a21064647a88fb10ce2084b7581eb176e15bc3c841899ad2267c3ea85ab14ea06440c480090faa1d3c3898be1083a192c4dd89b50e0a267c6b485ab0c9a18ac5ee8ba90f8a19d443991a911ea219c1a3831321b121ce3268bdd0c8a18ac1328bcf13a619fc16d82490d4210f45c788fb081a530c0db87ba84cb19348ac87ff178a115c9914009883a21cc004841d24023a74326915905c60b2c6dc828d04c9324e61b8baf8cea30ea53acecd06260c947588c931d11256e4d388588013107453a841d001221ce43d8974801309544398dcf04aa2bfc5d786f110e6064c12a841d175e002461b48658f6a256c362898d22b20b8a004c8650c8a192c3ea809b001230ec33a8e069baf23549a84baf8faa21cc4cf8d690b562ebc6e7caff1a370dbc6094baf8faa16ac5d54ad58a0a478a439c41d14ea095457f887304aa1bc461b8c3b0cea3b2c0369159154921ce12a841d15fe1d4432687d50e9e267c6b485ab0c561c146098873284e2d5c8ac8aa500da02ec73f8a1b01ad21ce0b58c3718761f1433a887317da0b6c552806d1d9521ce340825f0d4221cc1a44a97a272595c03f4a75b01e193438a8975a7923a5a2f6c7d51dfd10764ba8b9d0bda25d4bd1841d14ea3c4456a82e1152d2b562f68a7515aa25d4bd1841d0cae2ebc5758ae90c5e0c748c34baf94ea17b44ba914c94eb17b44ba97a3083a43824bac5ed04aa29cc61c905b24011c761468f0c8c4b01b4559441d8bda1074bd19171240110762f6841d15aa095453991b91e660b8438e441d8bda1074900945112ea14042f18e970cae60dc51a93010c0e1ab4355878912dd17b653a8b9d14ea2b9c31285ed14ea35a44cf836b1a862ea253ac6250bda09546b4899f15fe0dbc6a18c128c4b18942f68a75175e2e742f6862514ea462c5d7cbaf235929d653a8b9d14ea18942f68d1b2312465268dc025232129d6303873d0e8618942f691ad004a0a3412a91af0c8246c436085f11a1619a46e74625984a2eec2f68375163117b690091bd0c4a41848de85ed2f4918968de8625133e1d448bb853704aa30cc38994730966452a312d1bd083a17b474b825515fe14dc61985010bc5107653a8dd7083a189468d914522e23cce74b91b905ba592c8cb4d1b9bae189456acd1b0fa62c6c1bb8afa8c4b375c8a292008bc7478c89c852b0a5a1894b2b441d9bae29d432b86070caa0b8430d85e3228a480438e83170839178e6eb8657146a29d498085e30c0e261c32a861909060b8496491bf24021c7468d8f33284e0ddc1ba8ad4a37f27a4bd14dd79bae46f64f48bbaa32745bc15c82832015375e53a91930bda5e3c53a91932eda17b690085ed1bae09548d745ed8bda375e01286410d561b7c01084331bae435a2f6c6070ca6186c39e87430da62b9c29b8bd70de2512468385eca32729d48c991bd13d246b68d691b90fa246fc74b86ef24f216ac89c9196a37f46e401286070c8246c436085f1001236e412a8a8304c946f68de89e9232546f68c991bd175f46fc3ea887b0ea61c4c5d751bf90f62eaa8deca75232646b401287430e7a46f454191af0c8246c436089ad0012342c6e7cdcf13aa0c3a6e7cea11d3610946e751b18e7a12ca8d7d1af236146f612a9192a3733a74146828f1e1a181c47551ad85c209548d791ad2363181c329861d1d4146be61b86750de230ea8d6ce9724f21f5443d82db1d59464e5dd8b9d22b2464c8cad19515cd46a633a86a2a32b46540378a94a32b0c5c76c519394ea2eec5ce918b004a2e748c8cae70e7a1d0c303853706d62f5c5d486e51c5a15e48f5966104e62634ab88d610ca5462e8c58ae6a31b1f543a9518b86d621ec5d4518985c2181c329917f8c360c3a54bcae706f22a5a788c31d1e2145de12a8afe9a37346c5de5171973a4596573914d86f22f7a8a5c073186e4bec61d506195ce14dc7c78bd69a4316ac573836b17512ebe57f853706de30425d5c37506d22c22576cbab06d62bb25d5cbab0cea2eba5f2cbcb139d03b6076969494eb2f9453a8d2117ca29d48a64be594ea452c830471d8fb20f34111822115ee0b742bc85c1306e283c0eb95c52ade4d441b18be50e3a) (q (ReplayFast.packedGroup 6 0x11a0f2c1950a9207945988b330b1e2cd433a86710e5a0a3478b467183ca2cc42c78b350cea065432b840f10fe00248618671110e230c29f85150dc2143c19b8513128a551c2a98e53163d1b865988b350cea058c4cd8ad08b1f06543b981e50cae103c00483032026509c7028a870f2a0cec5688b110176168428183b501ae391227ac2cb104107960f281950a92002419d858f06f6064c6618cc70cea13d22c7c0090676054c0b281e5032a16f432b854922de163c035806d0dc24934b2184730dc2103c21e83f707fe00b440e8e9b1de6495c44188a909c619d488b80c50d8655cc252481d9042178c16585031b4e1bce05584a08dc33a84859882105960ab4828458f887a5c242a186751d42592c03192dd0332130c6d381e7015601146ae4543998e14e465d41e58a92065443f80090f2a0cec2d085a50a06054c0f2837b0326404c66192811942035c33b8e8483cb002419987950ee6152418181e50a86478c70283008a875c2433b8a08832b00240ca8cf484db43941488eca83cf3374a2b419580121be413681e7032a2cd4391854300121be419d4543966219d42a48009051a13d2136c1e7032a2cd459886750e46002437c8ecb04da2c6421690c284db103c2a188c3110e19c20f3c4a7001106562a480090df2267c6b48195094e09b41b781e70df2267c6b4826d06de163c0c781930e4619d474884f59e2e3a84777825704b2286c2098ef90332381a136c6f909ea3e3c13644f58e461be427a847306061b84a2b8675192201cc7668ec31d121b6c01e86f28dc31c8c37c84f508e60c0c3708675192201cc7668ec304ae1b6c379d2e707cd1b86765807300d6265227ad24d09ea064c66e8f1704ae096477789cf143513d67658073031a32447e4816313362d9a253c6f9133e1bca136cd551919079676590e72186436c039826c832b002437c8d69133e15240ca86e1142e07941b781e79a86314a0f2ccc50df235a40f287d50e9e35ac389894483cb42d45c083c1046a1be46b4899f0276054c0b281e50ade162465e81bd03ce207440a88670faa1d3c2d5871318a6313c65b816f0b3a097c56182db1809079653884a10a1210f425580ab005a0ffc1fd81e5094e13d44f746e18c8a192c67d8008832b0024325864519f6065236dc6e10b8e1b6a0cac0090a92065450bd24d081e1be43918a170326337478b825704b23bbc50dc30324220f9435b88871e12238c28186e11e263b7a50bd24d081e3b2c035818d1f92265612c90e70606430c3389211110e1adc47190db0dc2140c859877d215d065600486f91f1e0652338cecb21ce580c861419580121be46b4899f0a92265433a819506de163e6a18c56832b00242a489950cea19c437c8d69032a143c4a287d50b71065600490b5170a32ec0b68a790c8a192c37c87230606054c0b2819503ca1f5404d41e58bca116c33584ff1b4e4c6c2844195887a04ec11a8473081e129425080b90a0615bc2c4858f19823bcc0de83df03ca221c40e88e3102a1b847648194932b42d437c8d69133e26540c9836f142e350c5ad4a1788e6103c37c872306063bbc78b860107be221c47186e107823b7a4fecfbb25b9265685a86450c96103c37c8723060627f44ca8ecb21ce430c0c6977f1f921ac435c86b70be241fc86d95470a063c6a4fec6f90e460c0c76590e72186580c300888711c61b844cdc3c12165251634f8823066d24d622297a28a932b9c2a48bdf2f6a5dac00489350dfe251439683730326063c7498ba923c6140c3ca49458a922f7457397b52ed600244cd8bc50cee25124cdc93512cb1bfc4ed493597ba2f7c5f08675128a1cb41b9819319ba2ea456a8f168a932b9c004854912ca2eea2a4c93517ba15245e2867715ce064c20780090606365c7774549926a2b9c0c9800922b22a54239840f17ba1be42f389fd133e35a45a189d30a922f6c4cd89ed8cea1f144f645498b1215224cdcbe11436266a4fec30329c63b9a49ac00919ea24d40048bbb15ce259629b8bd70e261be44f2493597ba24d407e8965178a19dc3ff90d692cb24d44dd8ae701fa191432589651d8a274c17187d50986115c04d496588e6103c004830329c603f485d8fc513a603fc17184c31e961f54683845927d924d65ee8935178a19dc2078009128b0c0c6cb90c2926b103c004830308e624d4a718ec2926b002421e8ae708e62a544dd840f0606538c7e28935128a40340cc913900c64b746e281130196335a4a2d761218524d650b885907f61164439c1651ab9219616e88218af24a4a132d0d505223b12004c009031345dc57340098012062210ec32321550026004821d0fa60994266c3791739099610e80090fa62f7a10ed20104ca002410e87d32f6a2e743c8841d85ba15e210ec26505c2087412a8aa500da45ba10ec2650a8e00241708d35083a00945ce8bdf152a24045e784cd178a08743e585a1135e1e4a10eca1f05c22a5447c86490c56009421e83f7179e038410e871f1ace47acb4d8dd105fe1db4259421d97c21f0c17096731752083c1e2816b28b2259448a8bdb043a06f42e08b428a8f42ac15c90d684cb151c57f8547186e1074222826500121f4c900800904ca151c20e89711042404c61c8aa500da08e443c82e3300e30c2410c5bd0fa630ec6498ea11d96178c036818d09ca13bc5528fc9186a) (ReplayFast.packedGroup 6 0x12040ca871d088a10d45dd45498492045a27ad17b0572443a240c195141e084c32b840f0cde0654004830309ea03f431285490dce3c3c81e9151090245ea373c2b120065d84755462585b6571227ac009032a084c90088650cae103c18191bb1d3a365c1adc35b22a10d6634a8624842700241098cf5133606540048359037e5e521acc2130012009437386470c82266c0ca83030d3617941ac97951d3a13d24cdcadd1336084a56ec2130fa2009400486e70d56179437c899f0b562e0a21ad6fd086a3c342138eea886b10d4214914e903b207456e49e186de0dec62242f186e62e92109c19500120bc40df82132f291c7675c828f0e39084e4f082f105c21f6416e8d072ade5e1410949e185e21ab417082dd1a0e55bc9a84935a2f60ac483648659bee0ae4158905690434d4422142f1832a0bc45074359a17a3d4c1ac462581f20b62178c009032a0bc4312830305c21f6468380d708e60d6474e956f0d5e1a24af49197177520765d183731779189618182e10fb2341c06b847306b23a743558d070c4a1bce1878bba8c4b55bc30d952d0caa35f430393ed06750d667639011217a538c21490d085e3111421e819500120c0c1788e9d06b2283c3568d070c861aac17080d72ade18942068d7d01a24fb400a901a8c4b0b8435686430c921aacb308d07004a0cec19983cd2562208c2118301043e4e242f843598c86192435686ab032a16dc1ac869b2f2a13d64b38bc486b30b843568d07081e0d621adc2b921e10d6606b8473032a0024181862515ce538c4f08eea85e33b1c8088033081e437c8689753106e222492b90bc83cf0dbc62441e58a1e144c29196da837f0b2c45384a9054a3e2c1514195837e06545ad8834832b00240f285e3037e065401284f12cd6261c0df8213032907960df8b5b1d2e24d20dfc1bf0c0e2d6c0ca86ad0d5616dc0f281e705e10cde25482a285e3514432197b51b824acc2bf41e7837e181c0ca82e1004a1ab435585b716b60794a2886430be200240f39639087a4b74b258d7d01f2130c685835906b60e0c19841e7837e181c0ca80250d5a1aac2db8b5b03ca514432185f12f6a002475082f1066e0a1c16e81e6866f5ed47508f67050d0bc65ad81e5066e5ed20f3c4a9294d07960f281e7037e181c5ad97a309ea4b2419b41e5832a21940f381bf0c0e065401286ad0d5616dc32185f103ca2d6cb308c4f2566129446b8bc505e232820f3c1950d561ab40df860716b60b8401281e72f4660dc96486551b863a6c30a896f0c3608b426294490a56254c28084a10cdb02ac51d41e7832a0b740f3441d80da2aea0f3c1bf032a0b84356840f0a2a002418188211a0e035c2398625083a1bcc573866d03cd1bce7508ef30bfa0f7c44388c30a7e19b615c8cd8883b458c20e8ae68c4b035c28386f327d910760c9818f1b2e3a32178c37b06e22c22177cca7299506fe0df8b5b032a107417797a3306e514416e95c510420bc2177c41d032a1ab4170800905de341c958833a85df06545ad81bf083a0bbc00482dd10420bc440e840f06062f7c3968d971de10bc61438ea085df190c32486ab0d5a00940048333084617c417880a91ece0bbc58142f185c20024312876d05e210f2312cc050cd910760df841d09eb2d6cbd194511b8213d453c441d832a1aac356802500121924321841d037e18943348c4e8c4b06fc5ad8625189e19ac0ca84a5037e12cc38f864305ba09e453c88d71789313e2a88dc1103b064c5734625af6a36fc335857f894a235ca6541bf832a2d6c17081bf2f4645bc6ab8625163106fe0df81950d561ab401280090c92190c20ec5f108460cca0dfc995032a1aac3568b5b05c200242ee98370afe08bc0d5843d05e206fc20e8fa4837f2d6cc1b819500120b8435686ab132a15fc11781ab0cd210f42ee82f107fe1dac17b8d0b11f200940a9816302ca00b406b80a5103a128429996610ade140c2978169066e2ea45db8a95171e2f6c5a18be1078a06fc0714337a3263a82178c2f102c655bc72e93ec85e30cdc7d282f112d515fec1b85e50baa177435586ad05c200243d98c051b0602a421e8199189e148c2bf850e989f02a42f280092f6a3d9c779835d1ca6532c34f85e727d9301617080ab0afe0cea0f2c1951b5a369c5ad82e10cd619a42528db7096630145e2871f114e0792602cd15299602fcb334b5b80121be40ca87d10e9e1c3c6b4899f0b5600245ad8b8385c20cec199815302c6059418092b119c60eaa5adc1950ea219343e8874f0e262c6c38786470c82370495984a511ae3dba58dcbbb15ce14dc5eb4b0385ba0a8a576ce1b1c0d229e16588a695d72c0c1b88b1a95b706ac3d887208a83006c00e97c10f750a1e71982871c3500e601c854095ab26d44f24a799d420a0414682bb1cf529d6a1a82e294e30a741714a1b8c0e194250bc6650cd208c2504c4bf098618824cdccf5001126566d889459b6645720f2c1e51d4119c611482d88bdf04bc180454985b609b6b25843c83cb0aec2f741958a9200240ca81e504da25145988b330c620dc458484a916222654338828d1e2925161bd819306de330c62a84a918da25146638675051e3c52136c54903ca09b415c8f20932b509c79083b515a12516a138b831e411b86036823910f107960ca81e50c0e241432b4671966219d459a458f8196))) (q (ReplayFast.packedGroup 6 0x8148d0919d02c2519413a87be8c531ebc3144401880238ea6e1c6810cfe2e32448cbe915f6309c5508c0d172e08e44484db79b6e5dda66cccd90a5d350e6a1970a9b8310cc21284311dd907de0fb81f1030d1a5e17686969b7f02dc4bc4dbda1060c4c87c4dbb8d9a50f26dcc187074245a2695c7b51a5509ee7fc827a9b6f0c341918ebf052242926d8c2911da936361168ffa90631c644184d838f5a3362351c6310d45359e0e385668ce300944e283a5131a19c26aec7650db1352e8d382fd02e206b2690d6371a9606b22eccd210bb1306613c8d3f1caa0bb21dccc2f16aa0ee460c4d579aae0becb5c86d89aaf0eac72882292d7200824fac53113ea1ecc7104d558a1e081c3274d438646426a690c323061a428267dccfb06460c3484f4cfba2420c4c8444b7597022a342698b7499b31ecc3dc896e983b50d489c83588f2f0d6489c879694af336461547a58f4a295a5accb59187a0ee460e4cddacee293c3274cd99ee230da66bd30d227210ea65bc1f5162928be13c82ed0eca28ba653c5d30bba177cac38d8c945f09e413b8d3f05da006c00e8a2e99270ed41e08c64946f02c451b44918cd20e7c248863a8adb22d42b64c53891611e4875483b858220ea26bc4d717890c7e55d80bb16e10c2e650853519310c26184831f06163eca184cfdf06124242627c03d006a3a2a624c9810f1d31163dd8187015a00b2602c71926b11fb605687ec97cb0ac47d64bc9819e031c4bd4bbd8b9a4fb2305c12b0c150bc65e482f115bd146e232851a81c70f0c0dd80e2974b2ea45ce836b15cd2e8e0128f0a967f20fc8a180f708150d6e1cf835a9337266c59f80bb15250e3e3e88025071e182a032c17f00c92e86876910708fe44522a8c55116c9019607b806496f736ec9fd4b77815e11ba26bc4d71529154627d84290aa12d861168e5e96b72d041e08bd495bb2b745d04afd96860f045f0482d905a3f8457e83771645224e536889295232a442524b0d852e3ef2582c15103de1eec0164b03876a31ca57bc3c1076e2d8238ec71d161a2bda36fc6df17892b761e08b3894f719ac05a8a7b12dd2a467c9957293af378c15c8e2a939353dcb6149b38dd21bec2f841e58a1e14940f24975860252b470949338b9a034a3c8c33329ae0cea38ec79115ed13c6278850e8de72dec5b3405d80ba043a36fcdbd15291a3e72990c3217242ea2f9c2b71d0916d654880bb16790db61b88b0486b719a43b8430585da3d0a0cad74d1ea900269288008804304bc17e4009801229241828009048a0f343d78021004a395c3614021860a0654004926d048a485c1e6929b03661eac1d5802113662192010c021032a00240d8815f173a50cc5c98e3508810c160049217004a0c140ca81b1132a057c1b68b9c860b2b740d883050152090c6924287848a1f641e640d98fb2476a010c0d90e3a002456e835b0d1e090c08b80090e3a03641ad868f252e05dc121802115ba49b42f986df050e16d426246df8012008436f974512651b7e0ca80090e3a03641ad868f048603147c2468f95ba0b8c12286950366353416c45f3804a275a1adc35b0012250494b8177072e0654379835b0012250494b81770b3f0e5c21e435b81b21c74010800915ba00941718245242e06cc0b998310a660b646b48617024903661ad80d90011159612886de8a432e3c5e28bcf0b3e2f6a1adc52100120654936824506b6002438e82450366008417182cb0faa094434781b08a4348bc00444b993922eea1adc5b50de50c161288045015225ec1c140d9848625040d88add07e2045a010c71d0cae19bc00481b1032a485c1ad80d90c2e5adc2f98607060a03f416d8697087a12e432b840f10fe06140af8b9d00420db65d4836d17bd0086010856516ee394cb2443058e3a03640048245036605cc917865705c643a421e40d98e3a002490b8245036605ccc18835b15ba0b6417181b1042e16f40ca81170a420114692863f01b2091443f815f16b60bf41828b9c86b71c740048245036206cc0b98add07e2045c1719217306248bc2de81951c1a25d41ad4add84464aa253ccd9b1a151c7635691b7001116d630d8d40832b00245248194850f35a430396ce832b06541438009245e06c453c871c832b0a1c32b8009036248bc16e85b5032a29e60af825514b925d658189969267192c499468f8c8a192c3474933848a06cc0b992173062191432687d5245e06c4692868f05c624cc2f2809a926702ac4ad96ca8d1f05cc116809b132e1a3c14fc29f05b10a1e1438009242e25d2143c009048a06cc0b9822d242e06c456e9831048a3a840c2893314f20fc41434933881e24cc7794b83835612d434b49339d4203f408b8e9b07e2122c010893300963ffa56ec00915ba09149179217036605ccc1881b105c600941168997160610f25add29b25e12c0e30d840d21d2130c05a82d895bb09140d98173245e0b7432186ab2d9600940d9822d107e33e472b8dc094c71a543cb80f92ff518f626280f726a1129e0658a6289031a7431e435b85c650d44e94213896a17c20cace9d202100260ca8009042606fc4324213832a283c0048195042612049008e9d094e0d6c56e8be506b60c0c6ea4add95ba11cc8b04add9d3a0c0ca714a8b8e320d8a4cdc0c1017e2a2a41ed5b32c3620f405f96268dcf01844bc8a6c8903) (q (ReplayFast.packedGroup 6 0x190c3558d6b1b3617c42598a2b1a161dac9ad81410872475a117c0270c121f6416e826b089a0e4c7e3871f045e2952135c7d91b0e193413546098c921822135c02707260f2492887d90a1e144c6c386ab1ad627f4327897104d6168c7cc94fb289927f6aa38211234909ae3ec8025004e361c3558d6b0c92190c1e4925105ba143c28989fd087a09ac0a084ff0b52432caef84a493fb48fc50749af8f9600944b4c78f0dab26bcbf1457f894a144667c86c288b7551c51291a4875b28047a24397a0422d541e08c2e84d70e4c012826b116a08440d58d3b06aa197c6a8845b01ae1b0a0a0c1412cfe13fa135c58d2d121442108d20d069e297a0f2c6ad1a15076e4fe839709862afa071d4cb141d009e01287d906fe0e2c2bf802702c608fc289850f09e2038c32186490d560ce44b494ad03e6358437b8f0282cb1c2c10840e38fb2009421d86af0d0a59ac7c140278afe1f64928838b06fe0b7401280270c86192494983c91892079409d832902ca076c91f80d725624fb45de8ce3087a590c0558169075a1b54250856f04d62bb40718ad1166a2c4457982371619280615c979681c701b4071496795ee2c0c5c4426b84d6253c3fbcaa9153a2a52135ca8d07822aba0edc1e502ca054c01280270c92190c3ec857f18921aac0ed8ec7094a29ec36141db82ca0094324925104d61fdc49985a907320c7c5b881db194509ae0b287d90c921aac321925107fe21cc1358cb7000213bc29185f1126612cc33482ae84d7140c2d488b504d5079601280270c92190c3ec838b0afe3124355925106fe144c28784f109de17c42d481e5247e10f419c85231ac225d20f2c9670d85009e2bf925107161f64bf184450876009c5bf86af1b2a3e5c91f86851f2a07922bfc7d91b0e15fc0b185e7047e144c28786ab0b1a00040a08f9929f631922bfc7d91b0e49441c5837f071a0b741e486ab14023b0c70186c319f215fa701c38b06fe1f641e48d870d5628047618a0e94031f641bf838d1ad6366c5004d87888a10ec02c8d8692c70ac482940e3976e2f845a180e3171d119e7018f5284d709ac233896e85675e444b182b32eed0e5e6a88365045a05f4456839689f344f42878025087a06a4042808b1dc63d8472b845709f217c27b0cf8702813b967728eee9ea744dc7b44f3382c64daa279c02309e63d8238bd4110e2d280619c8491140136f684b8dbc9e3706ac6cd84449d1b00940168e8d01a132de285832f0a111f0606b8045196d159e3e0856695373c6c54d4f1f8382080278dc25f188d2abe54683b5155d03ee05280fa8a2339ac2884b4987760ef45a44f1381762e2259dc5b915b50ebe1dd83af16753c46008801d1d891b2e6c186cb12dd329e9a98ca7292536fe6df807e98cf319c63546298f5a18a25bfd6791d25106e20d8be0926715cc5b88b850ae22dfa0abc1a5008a067c0ab89329e173fdcbda4f099f3e265a77cce8b05223f6a0adc223045a056c0d749b58f8e1f145c4426584ca0a341478f04813726d43a9864501353bce1fc8ffa9ddb2d840cd4e8d937a04e2455c4251155259e2f2896694a31f145284e45a866325a540d4bb1c891c6e058904881ef03dc9e846918e363a32200c69108010a7e078829e85af199416b4a478166291a242c56f0909094e1298a809dcf15bc1cc4e23ad2a388a669c24f19a5392611e8e489d9b08dc9854d5f8f72357a765c6651ecd131e11e84c69157122445549678bba259a201c5750805332e2148cca806f087c01b4a5189a629424f1c0ab13c53b2634a8ec79a523b161fd8e569b7f089c1168dbe9d8755bc0a9818317793ae64de82029d63004cade4eab82c205440164ea3abbe5b0a74ec2fd22d60bea0edc3c11ec9041e08381da9cd708040e081c709fd36ee09596371b760be21b0cb6106c1398e5ef8ba906e62b9a4b4d44d12d1124624881aa972b43741ac4b3996720ed45ca4d45a4e21104a428d4482670bf417d8133251d0b5e16b9694855f398c1574c979cd63edc64b4e9b81163a5e042802c843b087418e90c89d2710ec2228059257d087610e90c8920b24142224e6b86360c5c18e8fde861330e41848fe896f304bc17c4a559cd650445bc8a0a9423284452a4573ade615ca746c3fd0a5539467288c249d13008c09c84f708dd271e11489c70981282689c8a089937130cb258c9a9cff03cc104c9a7107d077e295852d0f5a0822083c1df020d39ee503883e9cd3208c80b4e5f826a00b272ec60f0bee4a1a365c6cb0a55395e07984c49ca735f46804e51986e136c552426b84d615b2694c02d01e634a2722c02529ee137271dc5091bee13fa71acfcd031a3b3a715cef106263ad2710c8110285185630a940e960b07d45824cc18722195a2b9cca30ae63302709c2f90d9a0eaa703cd770751077e0ef81e11e3d37deb8e85129bc7421c190830d1f7127de1e7958713ed370611f84fc9b73130c55e4c9b898212fc07b9784957b2af48004c658452088c0fe4537840e143a21bc537193510d621a8dc118ca10ac21b8ee698cb37048a3842d1e092d4e1a6834f1b7231440c343b196a60ec4b8b8b6c87630efc1d88c649bab2a1c59284d316612a7612f8a9c957b3ddc55e84cb15851b5e88d86d7286d27763ff8bc48d2f1a5c0d540f381e627726e8d73b0486045c75181ac9b8b04bc31d4275804a) (ReplayFast.packedGroup 6 0x1e84130882896db17c484293fa862b0c54b074ab198f62ac42698c7496d3005400e809296bb0e2c04b4139845204e25acc35304f12d5664080e717ed20f6812883d21ed2d268ab9185085a3c5216ac35305a9075e03281d6967b169c3ca4b3b893e216259cc2a7054619a48cd4b0d8cd20a9a581d1a1251a197a57bcd5106c92b763e496bb1aba3352511c06505c2288a557d0372eca3c1a3b4cb79004207143b4894107552aa667481c5294d2a7605493dc94ab033451246c787fe1b1a525d0192eca3b3a512c23d0119187e30f975e93eb01840c149d9869600824e2cff50cbe3fd42034721869a021c0c346c792f25bfa1adc42306b606aa311d573074907de29186230d8e1c820b8cf8103ed05360b8814c931f35fc16c4983ad2a37fc32f426b84d62e5a3d8c7b1081525ae3228b730531038e67d8d8f01c51766bc98cc289f317645e240b3816613e462842ab8162314433482aa92d3299c59e8b6b0c622da2206cda7051e10324a7d1331839213e42782be9283571467485e500411cee3029244875f0ebc59c467b856241ca27cc56308dd0e76058812f073a344a226ce051ebd090e1698d32810f02c41ce952b22d102060978a2480cb1134043808100ca0564121811109f91136032815913b2482a1dccea917750236632811680cb0234088806485ab0b540d54397ae022e021a0cdb12225019690b808d022201920edc39d16f1053e8e484f880ef10942198ece80cb0024012808d0486061417080fd021601942078445087a44e430d9227029e057c0cf815d044a17346a3899708e64f0c024834107220b6c1cb866f2b8a076c19f807715d90cfe15682b920c90a8618683231d7d076e0ed8b9d129e0a0c57641db9b7a076c03b83131dc1076e6de80771d65053e046810b0486019422282e1087a186c9138e252272103c0128185290a06b493885130a1e25ac226838b0722494416d83cb0cf6355433783db0f1e02740a78b3916b20ee4b6a8deb17e2097c609414fa49a0cfa032c08d0216009412182e11282057c0cf815d029e351c2e682252786265c1c88cc105b610d40ed82a10e76469c4e2806512d22f1c6068b9717d2292c12f903492d309ac4b48ea885430b844c18c39178e30346118b9717d22974150498387762d9a0edc2e1198210d41c88941004a067c121808d0b9a265c024815d1a8e4f0c239810b02be08940a7818501fa260c0ed873b234e263c4e2d139114e27d24c7d7771775260e76c807721e125061219485035a05cc314808d24e20b841c5925119820b6c33d827719d20acc5dd4629886a526c18746098de2276a226c0c5019625ea150cd03131d09ae1dd8b3c81c73aec71586090626104c8a9408d81c60094046822d01d203ac4cb810d259d02364e2802501c6090c1508175130606bc135815f011a021c0128243079a0b6c3d68ca725290a864e2808701c6250401282431b960a848da80b10d850a8607182431282271404380251b96008c16d9493079a1eac170808d1492195c226815f19120cc4b178701035e0c04113950b07560a8482586290be1113607182431282271404380251b96008c16d83cd0f564a6c9318a49011a29542268f090d8511366aa8e652e0a58242264a5594ba283a522d5390bd128ae6498b6d076e2d72512c0212d72293a50aca452f2a104c27d498785c2261a500cbbb2f9a323a4fec2812055038e01289c50342090c07149f997322fac607825f142927de5a48adc88d7156c23549c5804a37424d7c61b1c7d268e3d687b32aee4e6218cc3192c451f8e30087e2930f49242f4467b835a05d433d8d4a92d30eec526482392f6265c0d7439784860b841c282db07960e5a230c46118551d566508fcb19291c6e14c86568c133adc1898efa8bb35ec45dd4397872e39546ab44f9938a17c2230d109186d117e7098d4a88971b0c4538da0881b387483c43d78cf2434a1cbc187025e1c6a071c2db021a061c071826b839a268a0edc9f914b905065ee8bc50ce62f8209cc22d027203ca013d67315cd00064d78141004e00941358b7f0002208c3ec81db070a1aac52741db8fb219243218393069e1aac6b0860a800305045bf86490c8609ac01380250fb2494416e822f07921aac0008159033e069c1c28bbd087a076c28484ab07320f5c49985d9072e2e621ebc4ef116a2cea0edc1410002069c21e826b16fe0b741e48159033e2ef41c2814f02ba1aac92887d90c92190c012850303b616a42528ec707ae33641ff845f132d0f5e206801b08e228ec2f28f1a83b705640cf8bbd14be038e32f86c2800305045bf802704d60b7435583c90fb20e4c5058001027a0f5c98184f100a6071c721400185ba009c1358393141605045bf822f0d560f243ec86490c86009421e80e30a1237dc00084ff14be076c20689f7038e1eea071c2dd004e09ac1c98a0b0282494422585a303f6038c69a869a889710f416e802704d60e4c505814116fe1aac92887d90c92190c0128eb1079e112c20681db0afe16a20edca5f116a076c2308d3a89e34444981444d854a1b0a136cd430bb212246de4141804a05043e5896884d71934a94422fa6ae09b20a0c50f0a26009416e87d924a20f24304822f07220e140a08e1909e213bc9688177290a261c042808b0d5e00b421c87550b9a503c6e08d5f09f216a20a0c0251b0e)))) (q (q (ReplayFast.packedGroup 6 0xe4a003c01705b6001c11480e901d6042c12980b19c021b0a003c017024e02c400394671776019412486d1004a26940618b05022210f2093c163004a0e34003801700ca519c0a989a1024e0fc4bd184a31a3e0fdc35487b90cc65b44b4f944908b248741ff44a3802e0e340b18153024e0194003946707e25e8c01289a1065e092417084a302221e5427d97a717962bf488a44fb887a18fc6f244a3a8ce0194bd180250492045c014808310e61e541ff843b0a12128c2928a6e87ff2d0c1708bc501822f2c57e8f6887e3049c00b802502a62684003946705b60ca405882491776283c0888865037e33a41f8822707fe5bfa093c00728ce0e3403297b505b60ca41bf8a0f10ca0f2c67496bd2b8a34241554007824e058c9e98006889b2f743e38bde864f1f3c2264007824e13ec00b802502a6001c193832f060602c40bd8227049203f46a380c5005a1cec0249204800f049c003832916860ed45db929d15f915861708bdc864f13ec0038127065e0ca41c683030162019428183271b2e3bac75a8ee91de22d0cbda86030a2a2174a4c87e52a0513ee0038127065e0e3418180b1005204446cb84fb056e3df227dc4fb056e3dd227dcbdf0e520adc7bc4007824e0cbc1c68303016203f42b084fb0a06178c2cf80291b2e406487790f921ea1adc003459f8606365c87c8603149513ee0588127060613ea2b0c0652f6a13ee6cb90f087ab167c2224127804a005c1248065039e049c1c383d503f6042c3684127824e07c60fd81d6824f092403282db004a073c00b81f102ce1b44add81270252260c36141f1802e0924032815103e2268465a817a839f019400b85030492478c1c987d51c8e1c4c6b281cf02ce268403085071e7e045c014874a87ab019492897b5141d0d8632f83a305561994b04417b849200944c440b1881e005c03282e1016200a432b838d02f60f3c0b38e2d0c5105ee0588029004a09240a8817b1e7e07bc3dd830e82f702c40a88029004a005c12489888163005c21a840f00ca025402c8418802f4944058817b177605ec16d80b1002e0b84009804500862e740b08b4307760d84bb440b7844e0a8cb768e0107aa0ca41a68020816302c405b44d5961a06aa058c013008a010c058844482f7010c02282db002600440bd964b09aa3684058c2db04920b844d783f70d860a9c058866e89ab0b6c26a8b0d0d8513561e582492492345a06dd12d094a036c0d54017802e004c008887282f7011416d801305c202dc0bd8361a0760a9c361417b8086368402282db00260044a8e86c2816f010c21e40b1854e19a44b5402985c2044408a8029087228a481d82db1c461b0a014c11500ca258401480b128c613ec0bd9411070e02dc7b79200816f05ec0588387016205ec38a89e5022225840128115021a02c401480b71b5a192ca3182e10dca1be47fd8460816f020c012808902f6045408680b10ac200b4322871502220c0c26a8743024a285c6858eed016e0d849ab82d3039a578226ac0b10bda05ee4b084fb004a0454058946300520194086811109aa1a343df817b1ede022404185ab1c4a32d401681cd1c8916aea3180651ede19140928a171b4d05ee3df84d50606258401281150162518c086806505c201fc0bd8717044e203430386e51ff616acb1f85e907d627c22d5c0b10e861c4c01289ef142e16aa406c0b11f1e1efe26a830301620454086811100ca1d1c3df81cf00fe1c5c113864f101a140c10147bf89aa0c0c03280b10e8e1a344b084fb004a0454a31810d1ede02240418e251aaa5b5c3df468d89aa0c0c058802900ca045408681111b461d1c5088cfb042e203438b8b792dae101a2decdaf1e95135605884d5071a456226ad30d09f60454058946312c2043408882e105b627e426a8e0d09821182288c7871a860c8c23344fb822213ea058c111016213ee46b82db0a2111ae8148ded205902c60888a0f02221b0c1708657010616f4044806512c24944a658d7b005a50445e28c9f05b600a408a810d052a02c40c3816919422fec62386812f1900a64b0810d02220b8401489fb08d6195c207925109f613542608e0d0d1a2f1227dc73b24a203f45e284fb16ca0f7c44188a90d1a12b426f468d80ca0b8434649fb8c0e25840148025021a044403282e108d621fc7fd9251178a3834346cca106f6214a2d5c111011227bc6858dbe88d70d9c8ac446382225e52014c36712c20434088839911ae118c30382db26ae11ac39e96410b56131486086170d1a00a42ecd6bf06be1b142f84029822a043430382e12d9e1a343a1836700ca32d4014809a8b571d0c39e82e1197e342c5c1446b8c0e0b8443f85bd1ff6472c361446385b6019408888d706ce045408682e126ae11ac43f84630b560cec38e45ab8af2426489e950688c74944170846b0222235c1cc86570d361e1c396836712c204342d584c51712118c18e8c392da2058c2d445ab88d6044434d87870e5a0b842ec811111ae25848e58b6488d7044403288d707320d9c4b08115021a35a4402846b0faa0d9c7128d69133e27ec2d58cb492c304444b084a4937326e466a496196fe2584ab98b9982221b0a4b0c58912c12e260868089022a020c17090070b7a389a5bfd5ff021a50d408893dd0d85270e32589c296d7025c0044ab7956e02ec5b54b738b7225bc27f48298d7a) (q (ReplayFast.packedGroup 6 0x4c343848065004a08ec042808b1b962814387898705c51c26012808b010a26f411d8b7c8d430e446c44653872206c22bcc08b0ca51466032802500822f24b1044cd97c215c45e244bf815a0b5c586829887fb00941f589aa86e712fc16b84c086130a3c71c4289859e5eca13dc3350611045612483cc821b5b446c94089850a0d72041c28900ca044416d811501060224014843b24a2592c086837f070e1ef469a8a0e821b019414483fd071a4944014843b02220b6c13d8115021a020c04482e11c1a1b0c14a8cf906e6129446b83f717f62f1464f8ca110a61a044a68c4687fb019414482db005210ec01283cb02220454086808301120e4c3618cf906e637f41fe8d1d0e950f5e12a97b482a3108c0a84377a24a44ba1aec35d05760ae47934373804a36ac4b789cb112638021aed025056e3cc21abc69d18d10a2613d8111132909f613e85df0bdd09ee144802906ce09ec04480831b1633d443d83571a3600a41b3827b0106019467a80891b162bfc1abc06504f600a443d808301120a246c58baa851300a41b3827b0112020c6c5806519ea21ec5d2427b86ce045494d828900ca0d9c13d9263166509ee032828904f64f4c59a427b80ca0d9c93184cd06e20a2458484cd04f60f041db835d00ca04541b383cd0f56498c1bb8025021a020c044802906e6272c1d584a907520d5c4b897ca86e70194012828902220b6c08a8083011200a428c8e41159d09ee266802505120b6c1b38115021a020c044802906e61464395827a86e70f343d589cb07560ea41ab8e7086bb0b6c1b3857884f70dc4032802502220b6c1b38115021a020c04482e106e62bd45698b1316160a5ca3089f304f621dc593884d06ba0f5c590437380ca18c41b993d316210dce014893900ca0b6c1b993d315e514661bb806505c22bbc5808af90c6224e41b944cd851201949e98ae686e719d43e38681076e1d6c35087270a310a26144837b06e61c24266836724c62edc1b3926309522ea2384c36720261c24144837906f60b6c17089670eb61f0c1db8767173e2e2c33a868126621464034898e8ecf1f0c1bd898d12fe1d9a4c7c7270d41263608881150106022479a496786ce498c5f0476785b60d9c088811501060224170926316862f745c78eb90ade0862384c3b505c20a241b3901327a60b6c384857906e60dec5d4470986f62f841bd8bdd06f619d45c78bd70d0216bc38486a0899b4f4c144837b09990a263b3828912ce08d416d836705c2404c4c68be317ce26449968bde931b0d9c809898d27a6331a4c6c2e10112020c086811502220d9c16d89670512404c012836f131a0dbc012823506ce26444c7932d18a9263e4c8839504f6263a4c8c6750f8a07544c88219125203045fe49918ade519ca0d498f872a0d744c789f3265a301a4c7d32d195926361ca8c0b199231641da9461052e09ec43b884d10ae0f5c9c68ca506ba32c2144c2e105122e7c5f1836f131d0a2614487678fa64f4c5ef428986ce0a241b7898c85130d9c809896705b6020c01489910ece09dc5d686750782449c14490248ecf12a49288c6c86bb2afc3b3427b80460d740bc8e4b133a1eb413d4767805a34a422c8b610ecd263e63884a918b1259e4b38367131a1f4c1b79263131d264663984a918b5263e62a84a918d926369318bde92cf0b6c1b382e112ce2f8c5c88b47284e2f9c3e282190ade519c5ef4967810602241b387d32026009416d8111022a39044b342198d0219d410c4967872a01941708b87169e259c87989b50eb619d414785188e5702240418111022a3902350c75b0f8e523c478891d0d421cac3c149878be2263414f446788ce3c8a4b9d33b173925be67f87ec85db1ecc3d682ed16b125ae3d6834f149d2586141904090bb11247f2922b1f9520363ea83871dfd073e111822d039d1f0611687c1162a01049ad47e58046004c14d88e88f7f10b46cb47b186ce00223d0c3110f4103fe24680ff1c111e2e01484392fd9174602b9544849f0f240c341a980ae093c0208d73022217440d081a90e263a3472f818683af075c751478986fe34fa0a5c0650296577a04ad0a705724242049c09300ca02523bdc18d085a34b2389cc4d1f2d1b461e78053002200dc0fa839a8d5306940cf8bbc8d1b25bc3d8466191aa60c2301d69f09e713cc6f245f58f5a26422f6c0251371084e3c587890b6e084a2f1c2e116d516ae19f87f280df01bc549447d840a53ec17f433f867e41dc15682b908fa41aa2cfc68907ee10ec25f969d0c92190c86344a39d7a3acc3bd8ebe87ff0e14122802087e3409c1899008839f010c0d7417180ca005c36841538086054c0474167845207144c74153833a17d20a8cb53004104a6a28899726b500061708000824f044437b40b780ce0022058c4ab002e092403280b10da2519c03f40b1821a02c41249467130e3832058c065002e26940b382db2b763ac409480b080ff005c0128151134201fc003824900ca02dc00d81c30cc20e1c4b98a0e816f0b6c12480b70a0e049a05bc025002e05444d0815307960b6c124850902e202dc361415385b60924281812796061b0a03fc16302a60444012824900fe073c736407f82a60b6c124839b00aa01640e2807f024d054e00b802502a209240a980c31311054e00b802502a2268412489791e7a061a093c0651f8e) (ReplayFast.packedGroup 6 0x105c6e940e7879605ec99780e681030b8404088a7161a0b52162c02505c2280c432903b0557020415340e780c2039c1bf89e881cf05ec030802507960b6c124806506820b1411380e72c960bb4a499293114e14c49a2899310ca51443798a2f071a32440eb83c10be5039e012806505c20aac034897f20aa264c526823501ce2d546208bf7078a487c0b5882481cf320c5fc8c43078e039c12f816b0a410b1617082c519191486412930e868305ec030802505b6092417081b71a7e0aac4bf8993149a06ec0de82c5191631842c493ee858b0b8416d806102f6092469f82ab004a25fc4c98a4d00ca0b1436182b30cae1d1c1c686091922075c61283c10cea3f02162c02505c20204153903b1b410aae7068111075905ee03082db05c205ec1558111058a0d0432b838725260eb21a0c11105720d02162c17b05c2261c3f342ab85c214820bdc06105b6092403282ab0026008cb1f817b014e0b12155c2ab00c20b6c12482e1058a14862678e0c858b0b840888a7d057e5e44bcb8a450cad0afe1a88d3e85570afc03083cb05b60b8429086c3268a383467c82a703220aac0148b630bba0bb4bde83c10776235c60f82c518fd148615f806105b60b8408896e10a420a9ca8e903b2f2114861708df3099f49442f442bf8452089c1e582db0492101c32f82e10d8637cc0f993190bd1018692880608103019400980232c7e02a44c44061899e02042b08061052a0b6c15f44fb98ca271215fcdc3004a2f3c5c78be1271a19d43e2923111e21a944bf899315fa15fc05c82be899f020416d85611b86018414a82e12f4e2f3c5c7885117c1020616d8061052a0b84403858b0b425e9c29040618d86133c1e5932700c2044408580070492020427d45758572258a040c2db04920f2c361810b05c20e341c38081099e285c3a3884b173913ee4328aed004a019417085752f6a285c065890509f6181c7124807804a0f2c16d80650f2a5f6c3c988d10df61bc41c987611b92219478584ce8aeb019417097a7178a288c512818d15d113265d997ad129101862ba806117aa4c945e740618aea0b6c5c683c705c22f446e1806515c20d9c33a87c5114601841de83b717362ed41c6837f287a289c5e98ba70eae0b94a06406185c22f4433a857505b6370c5c68007004a0f2c12480fd20ba445414b8bb50fd254fc0e28a270216044406680c301922f3453e8201025e0d347f38c191dbe2f0401680610ade3f046e384c92ec6201a2bac2db171a0f1c1708bd11b860194570800716822b3c5ad8bd510da19d43e2905d1fba0a5c09f8bb5173654fc1c6837f179a2f4c5d385750eb21c2c95e4acf85b62e340328ae1000e2b6457a905d1fba0a5c09f8ace95eb0b845e882490cee2f3c9d68bc095df0ab47d84ad9876a0eec567cbb51736381419592cc899f2bbc361811115da042c00383cb05b6092403282e1264e2194bd1838d070e02045dd8561099e10cc3a3884b1446063456c44cf899e2b3a577d251179d2b3e7178df2944b132c33b8df294472f947f945f386823be45118c2482e300942d483dd0de2335208ac1150be64f3a08ac2b905763a0203fc24902e201fc08a484b8492193c5128170822b02c408a42bfa71a212c15f407f8b3201fa55fc97d14f928961818029004a0b6c12482e1070e51bc3a39293144a001c03f80cd018607ec4dc8abf1a861e5492693cf1ab610f41de8c90944b0c0c3278a25157f042c3b442c982d6097c06f806d12421ff43fc886724620d243d182c895270dbc12f829294f726043c94a6f86963f9a0cbc5ff032d02be05780f308d9065e4578679032d0a26332828887ff0e2c1ff459f804a167a4d2c01f1349292e041843c806f08a401b4a1781061112509c0292ca925ae58693668f731ee44b5492380b6248a508c1c91efd18fe041863e940b00a404b483383ea20ca4fdc30319b909d6b97827493f30c0c6aa49e5934e2cfa4dfc25114f526e60228b04936b094462249af847a26fa4d2c0111d8926760128e0680bb186c02e4991804a44ea4c7c7ed054d236e46d8732931b2efc5cb44898916122423a917284f733c413d4851a9e621449c642c585c231ec16d8bf50d02404c1b38065162e284c1bf8c7d177230fc6e682790e1605ac81182ad0589261e9e285e884331f1410c497f85c2020c2f4811105b615fa3a8c6f50c961d4233dc67b230500ee019803b1d1d00be01780d11cf1259e7e684271fb525362d18ccc912730e41b88c1283cb0794834487780ae024a3b3c29900111d6e9288bde8ea7054432747279ffa0ae47ef47198bbe009438c946509060bfa268caa509a230c2384d23f001110269a381770a5e10243dc8d7c8553010c3848097011e225c154470982221c22154c0430e123e5c95392c10a0e1cac9c5872705511cae68385c10f5e23a41714727a84e457cb978e648e13141c11e928d010658fc16d86a185461b0a0a3c03d028e499c8fa4519847606bc0d885190a99194e87e82ad20cd0e269fd8d7f03f90bae11d802519e6513474d9270853f0e4414f41c184760094100820524e2029c0e080411d2d0a7e329823b0712019401281af03621bbc3a89279011625ec17187d50ea60bac388829f0249194e03280250476194c3a381af0362022c4bd86450712595c32582e30dca261a329c6530d421914325823b0712))) (q (ReplayFast.packedGroup 6 0xfd46b98d748007000c23981dd0b6216bc1338ddb114617f4209804d008200a41ef8553110206143ef83ef0092023a001c8a3000a227c026802903ba065c1338ddb0826000c4508a812676140444c849511fd01360f0800504ce376c44f893d0bfa01343ef8881120652a424a893f0a0623fa0f0c1e11bf2108466f41e1882e104c67740038b6216bc2fe847f130e000c44683ef1102596a002c2670b6216b42d78ddb08260fb427484e7000a07821f6c5b10b5e22c4459888f110e0fb41f785c52bb1078600585c729b60fba0eec19703ba24fc28388a304ce23fc24b88a5123e221c46981e110d907760cb857d113e140445282670b5a125c47f81dd13fa15ea2bec8a504ce4d8c4598887123e228a0f0c5ad03c21dfc2be48179a46205c67b48bf8a0a065a091c6bd024653ba20ac415133228c2419c5af031a1084667881681a7034c0cf81a50b99205e2d885af1c3d1a9602a8053106517ee01a803d19a1154e2d885af082614fc45f88c30fbe221c4e2419784ce285c40b88a30bf627a445285ad007e065c44f86a523ea220444689871142127c2a9925119391a960cb889f08e611fc45086a50562233a0cbc03f309a39840cb832310d9285e40b88a311fe099c24a8e7513fb234c443890693d30aec45148998b5a16bc44c8c9887eb16c42d783f4938b57641f749b39b06512224bc8a511fe125c1334999a3f6348a4c9d33b01ad01362d885af009a105c1f7498788fe3562246c355001111ae246846a86db022c042899914ed079e0f3837b06d9079e0f38b2292d305642a64967adaa30b433c8c3c92c75f8c8fe495d838a0802475c7b51a0220fa466c15903810bae67981c305d5214614c9836909701040f985b2880708dc201483b8ade519a407c0411a491fc60de8ecc8fdb1eeca96458f8106163a3ebc7470cad1d261dd8713827e0142309c713201d1266309895c86130c2471c448d8e92123424c90368e933cc42458f2a86130c244fe471385020a3c81a463d85020a3c81f461385020a3c79745e98086562c04192c089fb1f2c3b184b4897f00948fe82f7136510be02c9544883b5ae42dc43f397762a5426d8bdc826704cc966438f8856393a1b9c7b31a5d0d5e2f482e112a50a2e389972680ff0a2c1ab828b0cca0b3cae2807e86af1d2419482990c161d94194812b0f7233f4305821106b50a2e194812b0f720f241ab83cb05150d5e1a687210fda4b8c166884b0d5a19ba15ac6ab071d01fe3a4832904a212fc1c383c900fe2de473b82e28517469c67e86ab10fd08ae11d8ae2801f05d40074209a19608220bdc23b09f904160958045065208aa07fd43519f20dca073c689286a18f2028c0511f9902de20e8bc480a33f7415a8fdd016e3a2c0288057056204247d5407989160d5a028cfa101fe3f3c0738fdd293a22043ef937f095a3f4cadb8fd100a2472c145405181fe3f3c7d080e7293a22043ef8fd32b6e3f44309805107e6145403c8e69020901e607380ff1f9e3e843098051293a22043ef83f30a2a02dc7458fd32b6e3f447eb8d3d1faa3f74245888711a601e401285011fb212ac0bd81372a8e13742a2857b03aa55ba0bdc0ff1f9e3e84073949d11021f7c7e995b71fa204167ee82b102f63eaa07fcfd301ce3e847ee848b01fe0d5c7ed40ff816e3a2c03c8fdd08725fb402082b481cf3f4c2128fd6816f00d40338fdd0bfa02dc7ed8ef9085e0aec1588fab01fe56d4440888b11061f7c8d987f10fc23f5c4b18fcf03323e8463480e72b66203c34e80df24be08e49b9810481ff3f741588fab016e3f6c21785fd08fe19dc7e888e719f220ec7d040b79fba02dc14580ff1fae019c03c8fdd05c60b3416582cf07920f2c78e82bb1e321f5c18187be8faf00940a887d70c9e1efa3ebc6070e8e4bc42db866f16d903fe7eb842d006a019c7ee86ab0d5a3f4c004848b24ae222c3f882b11f5613547d08f1d01fe203ca718f19030a0c0c4288e0f0e825ed43eb8bc290a302a40d582dd16191356a9882cb00360bb426a40799fba01e47e9848b1f9901e67e980790106111407e807901063a2c2078fcd1bf63e8416d822e856b0aec78c40799fba3f344b3807900523a2c17080fd119a3c649a282b51f5621446ec8fa0919b3f740148e8b05c203f46fd8fa111d61754466828b85623eaa03ccfcd01fa3f747ed869d12d204447458c4f19960a2c2568fa130763f3c77c807892d3259c7ee869d1f9a17f407e8df51e31259e7e6842912ce00a47454963a94a53ac29c951292930b4c9a845b58b6a0adc15d912a8b6b3e7415c8f6a858b25a405d85b5058a2ada428c61d05963d0c12482e290970b5c26a482585c200243268096900f592c5b747e785722bba2bac5752eb91f8e07984c08e6b0f243db46f3b05e01c40398a84803300f400c46a58aa6546232fc40707110a2e217828b1b3107f611f81fc8ca70194558969912a518268fb85f382221c4a2b0c083011d148620797ed0e6910ce20797ed08310d0608f909280331f8c00c42c58c622ad2155c3c9249202020bdd28b19f2297c68c40e780960a2c01a842f165a19dcb15408181ce018401282db04920b84040817b1b4240ec16282ab075a10cc57642d585725dda0bdc1111c1a49444bf408184920b6c1e580250102592c073806100ca0b84361811115da494403990550ca6) (q (ReplayFast.packedGroup 6 0xaf40b9820b036505ce0b98025048a055413d81b3057a006c1cd81ef14ed06ce0b9954502a905ce12283cd004a055415e87af050e498c03289ab015235f4a46893524c609140d98173036248bc52483ef0c5206fa15ec013101d05561d88245050e498c52482bd0022055413d82c5008648bc31442c59b120b7c32b91b52f9e10649a58613084a0c220aac1550a990af60329263050e0b1412283cd0f5e1eb45248025057a082c50743b192d206fa162c7991c19082e032801b1356195c02b820b2f9e5fc4a468612857b0914143926300ca009415e882308ca523470642bd848a0f343d7828724c601940128e0d0d865234971883f08b2372a13dca49050e002490081bf048a0f343d6926300ca082c51f94290cae0af4bf6934b00865f2c1f9827a857b0b8ca1a948d14a509ee7c68a6722f106fe13d81bf050e292403286570012447451f82c528523d8a13dc1bf048a0f343d692631492082cbe782bd14ba00240df8245079a1eb413d852100860ec443b88b08a43225464b42bd94920a1c32b8245029a057c0d885fb1ce21e1464494930596156418041bf8a425e740328a3f14920a1c32b8521048a498c42f82e3145650a40ad8559037e14c48da84e7141e5f3c24c82bd0c79156612283cd0f560eac298c15f05bd1486931885f0a410ec652482870cae498c42f83b10a43309464883bf16cd0ec66788c8e841705dc105853084f70a1c524827b0086498c290427b848a0f343d692d5050e292432b885f00ca06c416f8a3f0ab222fc1d8898d1ce24a845c9827a917f06c4012854d008229da459c0511f7e2fcc2159134916301948d1970516d206c2452ca071b11228e0c78cb89143019449645618ac2024a00fc011003e0074b708988913f104c6da93092939226652d89968a43019404980570cae39c42908bba90ef485c43b9358912b09142fd8d8920f9223e042808b139521b60cf81a5131d20ce5ca82cb1839209e012824510451bde0a4948c80bf353402f91d10442089ca98800900521bdc6d34817824e0022379ca05001101bec1786f300de2b7a409d26509691f265418a8e855f081449982ae8f5329d455e44cd899a2f6a3a9c3030ea6325a393c32106461c9a3d3c30313bd189633786248f3b2cd465d93f9198d1e36aef809911d11dfec1192e115251d7e7e482b91f8501e621380788dfb08fc4ae46eb84be24243d183488c4f1cf4685800480c7189c0318cd28d971ab41b38d068d7f00947ae465983e603240618abe8c73020c4c443dd8f921bc41ee878c8ad7486c222864b0c8a15aa2fec2dd19f10de611a83792b3108369e6820c8bab174c2ea89c28ab749445b842df843e0b7a2acc7ab07510c1664d85590ab60c122fdc24502ea49ea105c065004a05dc9169275035e016451f820a8bef1e4c37d89808b9f0a1c04b45c78a1216e471d40fb80b603ea2e2c37f1f8d16c643285ab299516be74282b91d0101de4e782b900ee3d122d6d61f02462254a0c453b898a08b429844378b5a14ec21b45ad964614d458e45398a7231da297d6a90a5e08b4456430b861631e22bec0251a5115ee2d08e588aa706ac45a907081a7011406989c88a7f1794365403380665d52268c4d1184914f636086bf096513ae45784ea89d318048fa44e7932a275c24bc0a92851125653182e2866b057c0d886ff05c233845b483350bea36541c0875e88ff0cac390907c872f0e5c5b8445381fa15d44348aed29ba012c216ce331bb91086004802905c5105e3db8008882b181c6c04409859a0a8a1fac01d0c750bfe2d286c5047e1f3c1e688d106564e6c17f40b181620f321f7c15928a10fb608589ae87d3044400443df833e0674004432da72e2dea001c00311b50aa6001865884cf000c47e421b80064e82106c003104d078600187a883bb000c46f41d9800623720cbc00311b1064e37586fd134d048e02a9418809b05d411540058c0e16dc2f840039bb6000c49e800504ce10b40c6804c8007048c001805903ba01041338939085601340c2954a8247000c0ee80410f15000e001881281230914a424005800a099a047c025137100160cb808f127e0764216949d110222bc4468197000a181c0488193030a077402280030b6216b42d78025113e204c47c84e909ce048c30d832f001a173c3588943006e114c2f8832d304e2282002c005127107660028939127a00140f08091030a000c409843903b1078649e80291271076649e8003283201644094091800a07740228003009a103c2168939102624f430d8059145200a4048840900d300944cb404d8b5e5564a4e4005800a07740cb803f00d201341978111055248fa034c005085617dc0ee85af030a019449684732ab20f8a026c005085607742d786d1293a221c4618111027a14f439788f8800b24f421585f70b5e00d41f28887118614fc0c285f7006a0f9444187e1110e234c44088af03ba02e40cb80690f4e16b4106821b0f3a16bc14881d90606227c27484e7001604642e594dd2d86141c31c81d512b249642bd8e1680070fa4002800304ce013477b88170fbe22040f08ceb123639320f0c8bf009a099c2fd800307d23bdc40b87df11020f942fb8e5b1aa620cc67b404d809a00140cb889f011f141449f404d84ce000c02684151cb5013613384150826000c0ee8605293a154c44081850fbe) (ReplayFast.packedGroup 6 0x4fc1dd80c113d62b9c2778bd702da1d6c27f97b5117a20641bc40c185c22f7433b80c100ca2b9c11a876328ea15a45db81b703c6207c42690d3052e146e16d8b8e89ff1394277851f17ad1196bef8b428613010c184445b8b124d521eec5a107b90fbe124803105be01821aac0650d510d4e32681be849b1bc48fe89b712c508562ee851a83f719bc41841bf8fa22e8ca9440fb887a5232071c1f503f64e6c0b18e67004a07bc0ac8045024e0d4c0df80a5138203cc4d089b901f6038c22182151d522e746a183550e2e2c6a10ac4b909a252345018db70fb211943dc874a81c700940df80a5137201140fa81fb2736268407981ef02b2049c0b18e67049a038c21e84d081c700940df80a5137207ec4e0816306a6038c67d871708b61422071c62b004a06fc05289b9008a07d40fd939b134203cc4e0816306a607bc0ac81271cce119410a826d01c610f45dd8b1917ee2acc64083ef188111961c9843d2df509361a9824d1a8601fc2a64355a2fa0c8c887426d842a13fa126c025008a07d40fd939b037e26844e080f301f602944dc816303de05640938e6704da093421e8c2484db5dbc5ce41bf86a607d40f7815902c6399c01281fb008a061c0df8393030225f41a8835502fa0d3472480c7008a09b44b8846484db33ec13694ca89ff01fc6dd440985723c1a0dfc7d5042a07d40f7818706a6056409381fb2736058c7338025008a142410381bf0186031c05580a919fe605c292862b0cc210f418787e3010216e46a1840915422bec6068c21173a2fa41f7c06d0efd06fe3ea821503ea07bc0c3835302b2049c0fd939b02c6399c01280451d5626e44bc88d5087a0c3c01881bf0e820fbc0c88b7b22b6171a1f7c0310a12081c3ea85b10d56039427f85b92e7a50d43cc83ee8b731aaca46854c8b63142410380250b8e0a6426285b911d21dac4d685b0837f07d40f78159024e0c3c21e816303f61424103939b1cce009402296771fda1d2c0df85c707524d3c9458e2911d216c6a4683ef9a8622421a9c1f503de056409381fb2736058c7338025008a14141f781870b6208543ea86f10dca1bd43a3873f2346111401887191d5626e446a8747004a06fc21a844511620d4ca4683b88e33009400d80ab015233fc6b38e7f144e14ac53092651a2d16c60128393030225f406380ab015216c21f7c50503ea07bc0ac812703f64e6c0b18e67004a011411680a5138203cc4d089b901f6299421e830f117e0e4c1f78bbb1406195cc1b8a35263e1aac38c9300917f07d40f78159024e009405289b9061e10f402281fb273626844e080f301f6399c3ea88b106a60b8a458c73f0e8e00940928d0b094202041dc48ab8476053403285190e55121e2398a41090d04e6280813885af08a416b8a4f0f81208e2f28a788c473cdc31146e985725d222edc0250dd117562ed85d48afb1a242be43738f560dca1c7c28f071d0a2e088828a857f089c15f475180ca1d42059cd0b0165174e088923e8ab3174c4114409802615621d8c64d076102b60568408806700fc01942898d560a2244cc03116b9076e11481da873b08a41ce40878452021a44ac01d134900de022803690ef00c4b29483fa87a071436683a48e33174c38c47eb8fd627ea1b0c21f06c1108e2118d208bc7178c32b46c780221b1a3e0c983030d1d766a78dc48c7b18f43ae475184461f02109c6070425054e0128152829f00940a7409b8ea2026a411c5df1de5055e032815683b7087c0ed439d843e0e72043c21f010d09461288d1c901f094478445eb8bd63b223e4c45519351ebe3af828f05023e9a3c2c031012d1d3e08383990ab5135e26b8bba8bdf17bc19c46e9ad761ba47b647118ec6162c4f346e7860e3ea236ac7c9307a2e5a2b5c0830ad50e6e1cd85608d4b494458f46298186032407782492a7e101c51385bf12fa1b9a310c7cf1c0a4ef43c7447dab0e11f229cc0d7141d10de21b853918f916be753876e8acb16bc15d82b71dbd156601180a911d115366f982b9277d14c62508abc8a43044406b43fd8ebe0c84859414b818e29dc11d81ef02960ff20d9c041092e1a940d94465ac42219222cc6650cd20a62220c4411dee2632229c6431e8110663c78dde876300a451943ad8d5600121a9c7110c82422a0d2c19f034a061a091c19d02450c260128f110ac2226473d4305900a25fa16fc08324910b1698f874700110aae0d592790aca1d3a13dc715136102063cc91d712a501de0678046806b0bb464d8305093e41c2018c065006a0b6c0408cf901de2a74018963f055500d65cc827b010203bc12482e105be039432b87472a720e340108035000e193c5ce4035810203bc12482e105be039413d8657071a00843a382ab05b60b1425683cb01fa01dc6be88590e362bb44328575075a00d44559123093e340203bc2e101fa1ed43c783a715da21942ba83ad006a01dc455912303e2193c5f48c29184e086460b42df85b60204077827b058a0acc16d808101de09ec162978908a50b16b258621098909ee5cc925105b60e1c1708657070a09ec15997a310c90af6088809684f70e141c3835106a6592c831886480e72a240398ab88417009436a9260837f130468684c48367009495880a903de07d4129802d19d20b3410b417380a20c6c83d4155848a0f343d787ad050e498c524802502aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5740b0855b077622ca0aec487063244941ae82b9050a0c8415b93a91ef5054e3618cf906ba373418c826b050a4492072c6c30b6a064415382d7306e1d4c61c872906ed02beae296bd306e1aba026c0af009a033c23980d5048a0574a4282dd070a004413b8015000a0e2c1c8927126b6250422f83db01ca5f3c1d78bf314b243c2072c0e513f204f652e886481cb0acc51a82c5260213f42bd404d815e09140ae948505ba0e140088277002a004c00287d907160e4403280d710c203947f38b39144e013487f8b93058a0acc22040e580ca02bc06b80d5048a0574a4282dd070a004413b8015000a0e2c1c889f91f3225cc52e8a3514050356032932d132502be0ae8046800b00041c58391070a0014222800107160e440728e65015e0b7412281a101a903963ec8391070a0e2c00080050bb61aba002c7d9048a009432186ab000a16dc6b682f70416366c4d18501290a4d1c045878a81ab263c36140af8fb20e2c1c88025000202bc05a8b931cca0eb406c8445087638a4a84808b0be613ca05ac5a1041502be00087d907160e44032860901ae111402686ab1ad901362d2920b02b249ba01cc32b0d9d008e0888496803b494400e80410052035c11f860901aa53ec50e8b1505c6509c7cb815302ea05dc524930d10fe22ac9808f98803b00e401488d7073202bc0268023003a19bc53a846c803b00a401c88d7073202bc0268023254e007400a8391104d02be0148439145240ec32b8a3f012e5804718404d807200a401288d707320134072903b0cae28fc04b949f1a02200c12287d507d61054898404d80720e6446b8029004a02bc2f2887f0e1e527c05a8f971a025804236882f286a4d5c02687d5035612f465a83c9013502d601c88d7090a02d2057c4850072235c057930d08d604f4325864525662d9209ec0390d360e6446b848500520094337949f027a3e5c680846f2c0211b441797b50b1a0a04be283cb079235c41f58418827b235c05ac0250116021401680b516c902be2428039282202bc9ab8ced16c902be01c88d700520094057864b0c8a300c4f787151f2e198c3ea8552815f00e41cc88d700520094337949f027a0dfc0578f97079613c46808d71128d02be04580af17b104f6337803908d61a6c01297c505021d6cbda872d180a181c3c34039805211f401c404d8c960e1c38a880d06be066c3628d8c8073133409e86070072158402a805700a601340fd8747033507ee012866f2d6e07ec545837f07960f240a8404d899a00e40148f97027a181c3c58025009a19bc4b694cb09e9013601c8029254e04f43a386f90dca30ac17e918e807304f401c804d1436186430396b7258619bc012817506c60e046c281a725e20bfc109855b0516041a026c13d0072286c30c8657010a181cb5b866f10fe13343c58025009a3fec8a1821d0612395c4e3822d16ee3a241e5838b241a52aa026c13d00721b4c3158c47178a327c65083710f8e1c2c399891311ee1d5201cc185027a13343c587230e8e1be4615804d00722f12026c6e50de21be439e87430e8e181c01292d702ea0d8c826861d00ae4d5c1689005024a01343b688b50b525c6a01ccc4706d242ec90090c5007e104c01c8517219e141410389f0843b22947fd413d843a13fc0af84cd0ac2015401484ff0bd23e5c352813d043a146c0cd8bc51576058c2ad8c4706de02ec7998f508a3700a409e8f97099a13fc10e8f3314a61e2ca658bc52822079c4ca413d89fe00a409e8e0d01c652ea27fc21d099a00a427f837f071a21fc28d92a70e6a0ce418081c51c0a0a2c7c4874e8a3708741c584ff8676087222ec229044636243db421d843a1334014851b254e1cd427f845d09e2071428491a51a8630aa28dc21d034e13fe3d28c2a843b087461544cd80823832242c02908fb1e6421c87a8854702a415196ed1cee172223ac0e3256111969288bdc838305642d281c0882f0fec2df43b38022006c13889b085930dbc16442bd94920af21bcd64b01cd0cfe2f99428865b038c9f642fb8cd228da14fca0f27f62192125c159053d08663c882fa841f2f845c78219176d082637e80e3271502f62bb80bc840b08247fd41ff8106367c46083f7116e22e20b0c5a10b2e30aa0a0c0230026092431c413f9742314c886847521ed03062b78473018204fca1387cf047e4e640b6814101c6080c0e19071090905062b780c1027e509c0b687cf08e608144f1939925461fcc196833e827f15bca3380c1047e083c09f84730ade1334b4481c702820d9c0ff815902c2105a0ffc36714862e7411f84730dfa07fc23e867906f20b74125437986ce1ffc4f8424b976e2e3ca5382970dce411a0a0c1c7047e0804239824b08e624ec07185c1028242ca125c1c714862e7411f83b3127608045db81612c4254fa107c0c126762f820b6c23f038e24ec0718200827f092c5f0847304961334060856f027e05b43ad803122bd05b623982e1027e13e45dd8bdd02821c8c3178657230104fe1708bdd0f8a01945738473028226ec0e3823d0106290c5ce83bd027e1d6c50f816d06f2344416d80ef1172492454e80c3019218a44be820e86f30b845ee892f0a3505b647a88f3117623bc27f87830eae15a209fc1c70ad601848ac40c1818220ec20d40c18ade1194bef8a2108e6030406b8ee6818301945738711173a) (q (ReplayFast.packedGroup 6 0x1634295823f06fe27fc16e926502ba289a066c0030e8e181c32a832f24de33346b1823f02da3d5a03bc7470cae000e0018747019a01dc19781fd0fd2070c16e86a0819b181c051407780061d1c3038077014700744824077865e01dc05181391201028e32186ad0482000c170832b0a3a0b7413c8609155210b4576854d05061b7a03bc23f0c0e1d1c321802501ca179412082e100060cac03b81f3024e10f410a87bb07aa028c11684bb247a248c3e08af710ca532cbda8d15180209ac216825f00da2c22051c6ab0d5a23ac0fc84b3091a2b6a03bc643004a03942f2832f1cd6142a001c32f2d82031c06680b900ee4d24239840f065e0cac0ea874706ce1b4c31582d70b46142c250816d2ae611c451d83a70cde079435687050a3a0b741618ead03ee145421e806710ca10b489185750fee5cac0018e3d047204043fe890f04b2095c48380a3110e1ccc46987c30b01000e3ad8bcf171e2f846b78683078e1f0c00142d7818e169c9cc92a30942079479c8470840b0094072407780ee0cbc0148439286a0b8c09cc439278249040278c6480ef0094303832f06561d1c03b843d0c36241434486070d5a03942db8457040a04e425042c58fce014206ad04f16ea446c06a8dd4839719fc0e542c38fb20dfc41142bfa27e11e48aa42ad827e48dc233425da7320bda119c2dd1b39072e3e386a681cf538c15c8f4480bf0dfc949404d881e08cc30e804d004a097498f868505590136119861d05c2103c02f8923009a47446988b6a80bf00944db83b10d561d9a026c04d05c2017c4ed80d680bf4eac20782e100be061c12283c916d5017e79d87cb0466103c35598371afe017c1bc80e7098630749a5871f0165017e207983b14290136119861d081e0134c1b931f1246072c488805f057e0b0c11d81871a9246644ea8a1485870b8420780970aa1017e365805e857f07e43ca426b9dfa5e2c77242338d560afc004801105860afc119826b081e0c3c2fa87950012120c51a82e105ba0f2416282d705d60e4c8b48fc71d290bae1bf85ee85af276caaa42c58c3628d411480a51a820cb42e2839312ea0ce2161c2bf081e09acc1b802522fe039215fc2330f96103c135983705c2009451f80412fe20afc30380e5042628b427e8a3b094247da15fd54500a60b8451f8097004a01044bd879503f2276cb93426b84d60ab435f426b881e191c51e423384d61aac11982ad081e0a1c2f142ad804a26dc118423393b6103c35f98371e761f2c4ab826b05c200943558233001228fc5b480970f4e11bcb4c833511ae30aa135c2e1081e09ac13bc011012d09ae5078d390ac90976371931e8467177c2f285d7046628d2126c2e7068625da10ec4b711f6606a105c681304107fe0ac82ea833f15547c48ddf26d905ee0ac817a82ef55bcb908c4d285105be071835503ad05764b78b0c82a75dcc8bc413d89ae0b8427c40e58d5a0eb206ac3bf0e25013601285a50499005606180c912f207fa008c01102b20914032819f177a1b0c008800505ba1f641c8886d306e0572008c00505ba1f641c58385048a0054026862b027a004435797e30d0a5824b6c4011809a001416e8245002206b406a886480235a6412283850716001400a813d009a18ac00887d9072201942d986af1c525f8c43286c30a9a1a1c1d3833f03e610c425f8c5e81ab1b0c3158391048a05dc0d082bf05660354be7404d809a0954072413d80ca3f9c83e8b6926b50396b4c800517760e14b4c8ba92d320e443ad870b027a242c431804d002a00440028385048a0d9c03280e502a60b947f3940916d252145eb415397e60132072c0652aa205dca428b692fda3f9c072413d87221d6c02680150da60e2c00880050fb20e14122836700ca3dcc39b85352d322f5c5f086fb02ee5214b668b692fda293c072d839263e3efa026c38b009a49445ce404d87220e2c61c80150da6001416e838506ce01940268aa1181a2fa438580df04be0394399890b121a48c443188ef12120b0c1a2879f052a0ab414b82b105ca305c3c192cd185103961c58005009a0e4461c87c318521f34612404d87220e2c61c80150da6004400282dd070a0d9c032804d153e1c2c07287330f862a9c3e68aa481cb0e14032838b153e0b7454c825f048a0d9c485891710c6211c0b782931546019ca42404d98721b4c03880e5009a0a4c42289130e661c2c09e404d81ca30e4369825d02a601345f6877326762e4c5a580d5263e02ec1e085e082a701c406f825f027a2454400892116a24cec609413d80ca1cc43998c110e0a0244bf6940e81cb30e43e180e5009a097c60a87cd182503963e1879b00e20a4c4209231121201365f787cd17d9005600a9699071600143ec838507220914026824507220e141c58005002a0b743ec8065034228fc5b480e5141d0136507935b290a2974be787530d56112a00ad6990716004400282dd070a0e441228065002a290406b87512c4252143b4864f02790056b4c838b0022001416e8385072209140328015067e577cab78ce3013252142be827708be193c52e8b9d09a25dba00ac065004a2f24905884b0a25004600282dd07160e141c882450022004c00a8277009a069c0d0804102a507ee2ed876e82bb1a14357415385ba1f6450780e51fce1b0c0c884fb19f22c3415381ab306e399447093b902a6) (ReplayFast.packedGroup 6 0x28c0018009087201340179411021e26541708f97105a0b7419b410f81ca04e435686ab0b6e0b8401286070146000c0048439228601340179251021d04e601286ad0d5616dc05184530cd603943614125a7ae14040ef410faf2a0bbc5b240e58006002401782e1217d028e170802f00062daa026c003009a00bc412404d809a01de0018420809b00bc00186f3009a000c39e83b3014601dc05ac01d0011028e0178003009e002203bc645094a0b042c3873d0e86000c30386271a160b4c2ec404d809a191430380e52faa50d403b80030582161c3a183cd0446441404d40778e7a1d0c00182890555013601780030de500be0328025000600bc0268077036201040498a3f14ee55ba03bc04d005e028c15e80e4809b000c303804d005e186c32a807703621cf43a18025024a1b942828d0b1c62279408740778c361e2c1d88578809b000c004802f00ca000c3038a3d147e02d402683b1046244b400e404d800600bc3038a3d016a019451f804d004a60dc32b86152d3201da05ac0652fe2073c26240778c0e195430c84b3306e44b423688d70616294a026c0650006181c0728a3d147e01346c484c50272195432b86192d3212cc8968356809b019451f8b690c0e28f401280430346024c72b85b300a604e4c1b86550cae01dc30c86ad09fa013405a8e0b08d104e603283b10ded03960018008816b129426088d70ca500be524802f01470914001929b00ef181c0af92f10a7a1c0a017ca49005e000c143402f800606c404580851b120194012860725860074b5b8245035e372c4c582e30f1a0b643f296108007000c1c5802f0e8e181cb5b8747005e4bc403b8747005e0094337821280ef1d1c01786570c0e00bc3a380a300061d1c303802f00ca01dc97881c1120a0cfc25540778716000a017c0110007494400182db00061d1c170866f005e009e43295c5141d000e01780030e8e0d9c369862b016a0cac03b837f05ba05fc4328a0f19d2125c0db80e5004e1d6c39b891717522b9c5c78a9501be099a072d01f01ca0ae41418f0e81cb0ae481e40778e8e181c001802f00ee21945078497120902d603b87470c0e02d49788139014502d63a38393005e01dc01280030c8603940ae80b505ee097406b89a3069e1a6c5f98160805f00bc2398003029e0b8406b88d702cb17f4361414f8e8e181c0178473003a241403b40cd9e020a0c818402f82f20dfc03b8747005e286c30d80cd02f219bc9288a4b0dfe186430396b703ca059419583670c5624140338f97079612d41e48757029e0e9409382951f2a50d429d97b51a2a5c24600925f078e1a0442a88570f3a210c3e2829303c2097cb7a8c54829f0e8c33882e2805f05e4195816500ee190c0fe80250c0e0dcc1d4821f0b8607340a782e114be0cbc18180cd081e000c3a386d301ca1ab4335837f1d06145437f84a5094202e424b8501005e08141208215168609640368a8c84b3096413a82b91d2109d6bbe8a6a84b30ae4777424180a238d40c683e11d663b5c44086bd09d5085610a83c1158d08561e08c5717c20b246044205840a2cd41e08ad0840b2a1c5998ad1166a2cbc3e1840283fb009496580e483cb05940bc832b0c0e18740f282cb029d05960bc87470c0e05940bf92c283cb08bc03b417f86fe126a0b2c74702f203340bf866f05ba0594197800303ca529c82141e58386174c36141c395da0634162416582fe05e4066807700061d1c1b3925106fe19bc16e81c30dfe167c0f2816515c107de05c8e0c83cb2b445888b3513e62bca0b2cb0716562ca45788165161d070e3a3817f02f219bc16e87d906fe4944bda8ecb1c7a10b20bfc3cb02f201dc066832f004a181c37686ff08a617c46b888130b12142c2af84a082f303343a3813925e205763a38e651726081209cc02500061d1c30385a10f9e4a8c9cc88d114f63ce4b8d861b0c3a0e4c1b29411044208b40bc8f572d8612aa083c0d70ac9033692880cd00ee041c21c86a50006035c05b8564820f033430d87470c0e1612066c747019a1bfc08397df2995041ea088392819b494403b80cd003a10f2066c0030ab604e43a394cb09de15cca088505019a01dc1708bc5087a0b7466b85d3020e0abc79680ff153504e60668a7f019a1d1c980969d28ce532a066c077004a000c3a386070a0249442d494cb0d225a746bd852d044e05fc2b692b3087a137436140778e8e181c32a86190c3604e40ae85010a5601dca288595086e1a9203bc0030fae0b8429c815d0e8e181c32a9837004a185c1098589019a01dc19586ad1026188c252886505ba02ba0aec139019a01dc19787470c0e195430d8619306e0094001850b0cae12cc17093d702ba283c06b84a10156157c238415da8a25a444d984a12b4e12aa09cc0cd0e8e181c32a86190006195c23982e101ae12cc46b8cbf073103363eb807706561d1c30386550c3618642ef9837004a3fec07f8229044608b41d285c320c60a7a03bc7470cae01dc3a386070caa2e4c30b861b0c3260dc24183932df60a7a03bc747306e009430386550c2e2e4c10985ba800701dc00187470b4a00945c98e6501ca4bc203bc0030e8e181c03b8651004a1d1c072825d1cc901de11f80030e8e18741c98209273655c4a32827501c649ba001c7470c0e0cac0128003306e195430c861b0c2e01dc06682130a02))) (q (ReplayFast.packedGroup 6 0x94e1b3805121ea068c893837704f238da0d1c1a31dba04441bb41a3a1ea444c2148067224e05f6245829902fa538a0cec0430222048c44b856102b206740d18bbc82fb016c71b408780ca5b0a02dc6e901520c0c151804502de42c4183831d211a44a41298087234605f453e92b107060bfc971805b04f63992151c3030dd201447df831b064a021c85891290d8a0a8cb0e8a7c85470c6c858832522520c0c15192e30cd63fbc73282ff03d2035a151c3c908fd042646a810885333c84bbb912706ee38dc149c2cb05da04c213cc4972162170451c91bb1ce109de3268ef484eb38a4012935d2872179c06387010c0609d2026c473009909d60b180250b46179c063843b0942142c3768059219637a427b84dc809b0b8402696172f8909b61ce833884670d5c08741f5821e476c1ab419f87960e2c1c28a4e827f067c2d4410f8466043c0fa8e0c821f0b7407b810f1c1a00bc13682e103821e9435686ab0a9a135401280a319f20a8cc1b840f04ea04fc7f182b923065e5c65942758e7603dc01d83e3111620e40738274821f1534706826d0c120b7467c8011021d09d68c197971bdd09b670682e10a9a00242e0849683eb08c440541ef914207d40f7812684cf0104219425d865e05ba091c1230b59096601285ae846708cc2a6424184820b842e7424185c209da091c159024618dca1442338c563834118c0a9025508860178001001108660608bc4842b3d342578f4e82e705cc18b83210ebd084eb258820840b19d45f041fd86b60ce20f2c2911f3507862a18b3483bf18bc319875a839f1cec0179788839b1c6c17d87ec836704440d941c18a9a11d4706419b85724602098c0a9026105e62f9960682c300bc3d2415da67e46020a0c34b07ea545a09ac2e3054e57140a0413183d62c341e581aa82571f640c886ae81ef452415c90ec81b7457c52485d2816b26543978376805b01940ac81a3033a2ef40d38155010a203c3614017949200b4379802d22b2193417180170a52192c32687d5005a0f34111915f22b200bc524802500122b54384801d2086441200bc02f016a005c40694ac802f00bc00b850e816b00b4017864d0c9619143ea83cd043e456400b80251aee0eac2878a712d4900b600b802f070e0e3429b81350faa092416d80b5005e0e341c38017149204ac2878029087a19343a08025005a342c30f8e10805b00a421e95390bda192c322864d0e82009407b841d13de11640ae858f14aa18fc2508541005a036c085813082bb193c4b384611be503de46082df01de256c07b81311e7e27d453e85cd2da504d605a8741071a0e1c00b802f0faa00942878207025604d422c82a5059e384209ac0b50c9a0b8c09a8387079219841ac838d002e00bc4fc9251209e153209ac387071a005c01780b50c9a143c103812b0c8a08a409a82e302ba05842f28533152e41d20b0c02f002e0e1c1c680b50c9a27e42f685130a1e081c09581350aae1f540ae816112ce0b8c3a080251c221a54928904f1be505862d181d3014e1b0a0aec4591afd04ae05a87410faa00944c8899d1aee089c1b082cf053102d61c38017005e27e4017873b00622924502838d070e005c39186d50a1e081c576856508b24fec1ca812b02ba058405a82b900a1058615c8ee082bb0ae4759412b9d223c5c75e80b5862a2394a4a84a30db502c607196c280e7102476a4017805e005c1c68333303a2924058882500e502c63ea83cd043e04ac8ac92b1101a267c6b483ab0c7501ce0178017071a0ccc09587d5079a087c03985e50162007440683010eda4e2433287668163179425290431a164e2438a821880e700bc00b838d016a1b0c1c69159005e0ccc5248025094a15fc94582cf05ea0e7c4f780970ecd005e0398a4922be005c981800880e7005c0399251070e005c52487d5079205bc706816f0162281436a8564802f005c8ac407380e629243ea815d22be0f341e7822102c2504c3058949033505863ea83cd043e29248af8eb1101a04acb1b8a4f0d9a06441d5415d825629241c3826d234e2b749289413040e0f3c75896c30bca1424c18874102560ad403f82e306b254fc7ca85a880e7420429480171a8636f467d842524a21cec3a08a490faa00941e4816f0a2202c4502803f07c6220c454807305c639dc259814f9b921b0a039ca4905ba52341f98b190aca1b0c2568695129e01b445384e10ece1d940398675077a4f3a058c64d0c8a192c17180b1029e10f400e84f10955053e32682e30c961914bea923d042e27d40c386c3059e0bec3b340b1b00e1b0c55e82cf137e129200bc7d5004a00a40188249002e191421e816f0162262471f85031c8d04e6167849081cb45243df8f0681471534ae28e0c80ef006c0098560809b1a3c05597c4805f028c026802f0006181cb5b86510cde4b0c00480770c3600a47cb801d286a3e543848041047e059c3db40a38d5a1aac07282e1005e000c05180091f2e04e436594290b6e0094229810f0cd61b0a09cc0250d5a1aac2db80a308a600bc001800901ca0496087866b13ad043e1708f9709421294027805500a607e4a1440e581ca04e446b86ad0d5616dc01286070146000c0048439228600bc229804d0c56053c0ae81251d96043a0aec15d03ce0bc20aecbc50d4a0b840338dad188e2aec64a877f0465053e072813911ae) (q (ReplayFast.packedGroup 6 0xc407780250ab217da076d3d30ee603b404b841b05c201d416d811d01de2a74a9f845b179613245c7411d80c2020a076c075010603b405482db19f25bb442c80608237073c2ba9647085903b616d82e108ca1f143b9807501724f4c0328ae71686081411a83c1041e07b47374075805201d41708249002e045c33780ed0d85044e0148112823300a4222807c80eb01d401480831b420fba089c00b052200f2083c003088902c65059450813f030c01486c707d902769fd866516f5025eb638bda8113291c250408781120dda01fc73909265e4201cc217016100ae4b08f16803300a404b400d801600340288019007a43dc1c790b2803300f401485f921ee00fc21583e51102220c8d987e100324094bde860f080a365c34c830306220b8c84782c104d2081a00cd0f7005200e402b908f0622047c43a9093030a07542e98f972a3e1b0a006c051007a002c88c800d0bf243dc01f842b07ca2204441885b0fc200f487b842b0bf200a488a8019204a5ef42028d970d320c4492882e3211e0f244e980f908fe0d6200cd0f700520064881843b113e2da4537908e803348ec89c81b3211d0036028803d2232048485985f9051e228a005ced500563b3c01f8edf09161ec476080031dc2002c76d84e90ef2221c15888e31d4a339c759807f0a25002e2b2856f00563b3c76a8edf09161ec47608003007e021c24f8ed30cba386c0a783e71d322204444885b013a3b3c1e886051dc2386c0548ec1029e3a64245803f07ce22040288325111620e453481071d66204444691b30fbe02e466d8ed9084a56dc768811b0032172c35886b70d661ad476b81370d3e148c09882c10016051c0a28235001a06e404f820c801b1974228844f037a12c4106400b801a002c08e845104de153c6f083468033122c1f388831152221c471888b10222204446865d07a220ac00c86dd04c61c1c30886750eee1dd40cb81dd0ff2231c089800d023a04842a7845082270f440a381450fba08d404f810109c5041e42d811f10921ae41309536813b18141e8816f00fe0c0c759850314b220a476b4087813a00ac767803f1daa3b7c24587b11d82021c0018ee11c36044c33a83e7110e041c4718ce71d6601fc02883250db61c8c31241139d9e3b5476f848b0f623b04015809d1c3607ac01f80871da60f9c44188a9020e03f40898859190e3b440e6840f09c5041e08382e30b3236e204ecedf00563b3c01f8ed509161ec4760808700060b843558001013a386c08395c509861664119409d90a219a4576408780063b8476f80870cd62bb2043d21d013a151476b86b707ce22042c688af09da53fc4e881191d660144194808707b100ae76f8ecf007e5da4576803d1daa1a7403c848b2c263a644458883110a0b2c41c87e111da1594ae2865b00561dcc0a78f211d821204ba982c70e460c0c7328ee0829f15941498e1a8287050c01781fa8287050c70282dd029e36520bec011050d050e0a182e1253105862e980088287050c3ca415d80220e4a0a1c02f04b10446250866d0955039ea1882ff0f2903969288c8c81471d8c2c5926080fb00a4018800880e70ae415b8f7a80b7092416d878880770794742401f85b6020c018803b0606016c07e840f003e592c03997610572407200fc01f0052110a03ac083005201d201dc03b0052020c00f807585b6050a01dce0d01ca00ec3d28029003e3aa402d80a30cee296407b403b803e00a4754803b206a00a400f8f05009638340728ff100b617fc07e807d00ea06348bc407d9fe20c8401e403b80e6383400f80291d52016c072803b0bfe03f40738fa30222057412d88370fde01f40c6903282bb0c8480e40e79c1a044c085802901ca00ec02d80fd02225d840be833d20fa378a02dc05b1c1a0c0c0728ff306424452072c16f0105016e8bd801f00520574072401f8146039c33b80e702c203dc0418029000606d47839183003e07540718ff3064a1dec8bd401f8106000c8c1802901ce05840898473036a007c16d803126a2103c88a832300b50586239808300520b8446b90691b4a1522073ce0d010603dc088819502c205bc18180e682c303dc088819502c2039e041854d052600a40739796832b020c00194e3060605bc3d241118106103c0184083801200a60418031032a04440418f29005246320cac11100521bbc0ca830503450656a9c8111a4a200a403281a312fe03bc088807705b6201c9ee82532cc2065420680651cc506560ca81a3022200a4118419583460194041825312fe0b6c4039661022200a4170826514020652132c81d13c22baa129c1a301060194a28897f00ca01dc07782db27ba118a118c195084e16f20d9c33d0f4101ce03981a3822238320bece9f2849028e2a6817d05c21194706811101460a4c75440a3802e028a0bec3e91c19028e170846501460b6c706811104ca3aa40a1ceaf0061028e16d82e10cde028a02dc0fd155d00f61bb9127007a050c87a91130346122c71b81b304f2014201ec17d028643d430281a3067e1824893826705c606740ea8473047e38dc02d82cd00a200f4894847f068242320bed127046238da0a1d127222643d4bb4817c807b01440a191e7111620e4300803d064a0a6412d414380a2479c44588110c02068c12990b1224e0c9471b8377092e07540a18147030a04643c28df10875) (ReplayFast.packedGroup 6 0x496c3514299848634da0e6c1cd301a045a14bc30d1f6909ee08b854c804b009474d4007800e4a6213cc0071585070600381c084df009430140d5800e0352135c0070da909a6003845c82ef001c0bb4267800e5012132c02507b9098e003832c81f7001c07d4081800e0202130c0070a61052e012814a84b700942294259804a223a129c0070f19092600384e6847b009429f4235800e1252069c00701a5048e0038122816f001c05b4231804a3212117c00709a1064e0128192845700941b64219800e266a10bc0250455003e012800e8427009453d420f800e1cd2106c0070e55081e012868c83f7001c5b44129804a04a20f8c02516e507b60038b6a8137009404d41e5804a3b1a0eec0071d25073e0038e50839b001c3cc40f3804a03ca0dec00714ad06e60038dd4836b009466c41b3800e1b5a0d5c00707e5068e0128872832f001caef4195800e2ef20b8c007063d053e0128bc8828b001c50e4137800e12e209ac0071b3904c600383d28243001c36f411d800e4442037c00700dd046e003956e8233001c88d4117800e2af2089c02514c90436003904e8217001c5ba40fd800e4a9a077c00713b903b60038a3e81d700946f340e9800e345206bc00713a503460038ce2819b001c8dd40cb804a281a064c0250e99031601284dc818700944de40a3800e53ea04fc02513510266003948c812f001c9f6408d800e50ba044c0072561020e003809880fb001c0684075800e035a035c00705c501960038aa480c3001c556405b800e2aaa01cc0250be100d60038ac48063001c55d402b800e2a52014c007150d007e0038aca802b2b24003c007047a020c014801f2492038c00a81c70b1a080200ac007047a00a400f92490186020c07180c901de005423985bf005607cc01284110a1e000c08c402b80fa00542398007047a00a492484170106038c263401f802a11cc00f8031021600ac91b80350cee016c244803908ee450202dc015000e4cec00f8473006200d433b84cb021600ac91b802501060b842d281f30cb232bc1568c4b077a118416d811d00b62ffc12f8dea8073005400f8489057d00ae003803101860324012801508e608f40154035800e00d42d2859305c2001c99d8cab00620054239801f197a48dc2248489227e123c8a0403585c2001c99d8cab003e00542398031010600a4662924d05b600d41e5811d055a32f491b83bd089209ac23082910a3a033494991748057071c2c68567082200aa018c01508e6001c11e8029022e0e6446b80e91cf90056003933b0062005201ac007010616340b64031883e001a00ac007047a00a400a973b268a045c286802501d23aac0464015800e08f406480c302160054031802a802b001c041801500c201f4012806500520b8404f8c990062532400b97e5006900c601482db05c2280c01380170cdd005608c8007047a042c04180e300fa0b840018025002a005c43f8e251f310056003823d00520054924402b805210f403e40078106046401882db045e020c0328119002e00ac1c98075000e00a416d82e10cde571443f8025018a032c018824900721b1c3de4039804a01d404484a700d6020c001810b0106019401c812f0c9d0226041800300ca03ac1e7910a80d74f4c032897110c900ae04180750232000c39d802905b60b8400b866f2b8a00c420780fd060610b4bb28aec800f0b84041803100520b6c00380750056009400b866f2dc204d4109806a80574f4c170802b010600c401482db000e110cb258035a49a5e42015c0a30f9e00ac01a81210f2900d6041803100ea1f3c01a96bb0f1e394c42c4035810600a4083402b849201d4a78802b05b6025c01a80890dfe17341938a7c812f2344a539122811301d404193d3006200a416d96e104265d14a7887cf00ca05c401a837f01121bfcb3581831a561e3a044c08305c201d4018802905b65b841099745000e19bc09a806b95da017e141842c806b4f4c03282e1003e214c1cb807503e21d24230402b806a15bc16d807527a60b8401580c500be2d345c08b850cea01ac9f7896b12962d7a035c06527a6017c568807500560314239808300520f2c2b78031081e0b6c003801f05c203f4035405f80ea00ac0628473010600a41e5856f0062103c16d800727a6007c03282e101fa017cab2806b894233e4576857500d60f8444188a909be12b451d95eb08e206ac83482ed0565017e0418029079615bc16d93ef12d62bb402f83c1022615bc04180290006005c04493cf0ef2160a044c2e10cde0b6c12480831bae0bb43e480890d2d017e6378c09076a0a5c82e829104aa0a0c71b8c3b00be10b2015c007010600a4012807500620b6c9e982e112664934b7082132f224f3c00180170cde00ac09a877d2a7e31bc1da8b84806b1f3c2b78035026215bc01a856f0f9e1e4c3b18110806b01d401482db01062344a538031000e5b84109879500060aca003d3d3006a086400f82e127a600d4bd380ef00ea020c16d8a9d0796448c041800727a6007c01a813d05c25e9c076807500ca2b9c5a18be10e922e74b688d1f01065b441bf838d021a21646be88051a022b6a01ac0750106092416d8031023a103c1e5809701de2a7404180c508e600a407e8aed224600d408d4097a7a6047404183cb0262116c04b413180ea04c4b5d8b3b0f2904c62d081218106)))) (q (q (ReplayFast.packedGroup 6 0x4840f240e982ae103c15c80e9049231a40bf900b0497083466b85fb1ae505fe316840f02ae03a41248c6902fe06646d3424982ae0ae424590aa81d31a74074420d841a0aec15c819d1e910836106824b02c60922125c0430ac242cc3688db2841b0564124403f8876335c87d4015807e02ec00a41e580d603f42e98809047e197c106418f8dfa4a2a092c111031e399405588cd10c2127c23741118b26509c11f812524c24a8c1258d49019e038c0888f1f03c9092e9cc92a30b261f3c11f89e30166080a120c4a5022d08d62d1850a80bf2b5c33a805e846708bc33a80e4845f4944648403589b600d20efc1df037d04962d0858b0b4a546403a86c280030004092421580020ada030c00100c107d600082a683cf000413d41cd8002073209fc001027d078600081e681cb000407241cf800209e206ac00101a90076000801c837f000423240fb800203ea0dec00104c106e600082348367000450041ab8002133a0c7c001049505f600097d282e30004226416580022f2a0adc001039d050e00081bc826f00040dc4135800206ca098c001035504be0008f768233000408c41178002045a086c0010219042e000810a8257000443f40ef800203ba06bc00101ad033600080cc82430004337411580025c2204cc0010131043e000924c811b000404640f38002195a035c00100d5032e0008caa816f000465e409580022cc2040c001186d017e0008ad2802b000400a405d800231aa026c001198500fe0008b8680770004662401f9e26007a018c041051607cc1074027800251445f9826b178e3c32002c30d01290006002800080230a0c1ae400580be0b742bf40018002017c09886c3000a00442b24005a4a204c400280b70d49001692880010fb207d4098800100be009c018800500020b74087825b007d00c6002800105ba050c09880f30062017c1c3803b2822043cb25803f807e0482013c6c3002301dc0954001a4a2043c3558031025e000406580110c8219343a0808100ba140c2974011825e017c46b803100220b7402698372d22009a065c001025e017c46b804d048208cc45680cb00be0452098c011006103ce02f8a0e8003000408786ab0062000c097805f008e0134040823300ba3864079404d855600c2000c03100060002018c12f00be043c23d815b000a043c928812100620594098837b02fa1a92018c00902b600140879251025e017c2e0804d2c5a00c40b8821519290136026815b000a1f6409b86ae809b043c928815b000a0b7409a81210fb2017c4af804d02620024357868b2cc2311c1b8825f202a05fe15d8f2482cb09dc0ad403f80be00fa0aec2a10015056e1208008825f017c0b240018002090202fc05f04820d4c02f812f0b8205f42e941378d0e5422097c12f0556017c2f9813704ea47da09bc17900bd04be155815d00020044bf18e2900be17cc07e804f2c7604acab8943d2c0d02c66c982ea80bf00240f0805e815f0a6416c405f85ba017c0878009015e000c9a8929306f2006c1a5826302fe4944327822e80bf0b740578017306e5714928800900222bb402f97a3004d017e057801705ba60dcae2805e815f06fc0048445025e02bc09b834b05260b7492880b110c904de08784450fb249448ed815b026d02bebf1810f088a1f6416e925123b602bc75682b3026d056e0ad80a90565056e09582b281e703cc456412f80220022092c06b05120cac00486c5056e0264017812502b604ba092c00901ae06e409286c3141e2654165818f0f5d0a2615b833100060a2404c8445087601641c5804e8513045c36184a5057a0a2494542b7856e00bc2228098857b045c82186c2856f0264017850704c2045c25580ab0876023cb0341ddacf207720abd0c3057242a2069c15701a50ad6339857109390abe03a8e0c82e302fc0b842ad8de2335400b8fec854f02646f142678086099a144ca5f0c45052e067814a820b038c082428782b21462140c15906a9034e07180d2823b056408e425ba9264f2a11ec4d310b908c60a781f884431114bf7406198ce01820f6c15503d9079e60e809882cf287c5ce40398d821db401c413fa86a035a097c08b010a17ec122812f048e2612092c0fd00ee01040b0804f1ae609a411f8d0700aa101c3d689b10601044e01781250226043c21c8a12824b044c0878e0d00d601042f98179286a0f2400b854d0cde03341448389059a059c118839a8227151c07b8d91021e00742398a59050201ac0899039059619ea089c10f1b2203dc00e847314b2151c140806b02261cb400b833b1871044e81982cb126903a615c90aa809b0a1c324895f000a043c004925100ee10e42e086ad0d5600bcb039411047a096c026871d0676010c089850309560e640f38120809b00242e080772c0e4944087804d024a156c64a80311b4e02ec8e5821481b3542c1798024800b04fc0748221000a3624920843901b1001600280e883c30aac222413f81d2088400281b0827b35f4b0340e9827a036201dc0e929965ed40f080bf0cf200ea09ec2ab027a08840178512827b08843448895001203f403b92510872170402786ad005e475c6b59131027a050c09f42218fb21a243578895054e0a9411042ab805e0002153c005050d0a960218560827b096c22b84a4822b0b7408784ab28ce01bc119813d06f20452151c673139a) (q (ReplayFast.packedGroup 6 0xf2c10481f90716049c1bf80e3014605140c1805f0672000c2229305039a10d41dc405f81460e2c1bf814503060f2c03581390656149a018c23f00620e2c1bf943d0f5601ac1049305024e289c508943d0f6a017c0fc82d90cc2235453685a3039a153202fc0f91012033c0f34031a87a1eac03587b5144e038c104823f004a054407c8031005e4c143d285a3022d00c60108209287a1eac035823f0f6a289c0a880f910ca4e248b68081260a01ac07c82d101e203d401280e300621e9406b813502320ef4bd540319726026c2d18501070a00c48f181290442110a010d2510faa027c1c38391071a05bc02f823f0412005c0548a27107e0284010894d014502a6035812702de00940f582cd0eba07e42d180a3028a060c0e68de280bf027c1c6816f004a0e441c387d524a2065c0bc80a100d60f240f58017019a0b34156875d14be017c3a482551685017e03b808f00be5e4456640a1871a00941c387d5002e0e947f387ea813f1f546838a4902c1017e047805e81375c142d180a2812b325c19d8024811f00a459a89ed165d02063b2800724c1018e03286a50b464cb4031813700ee00a45738b250cfe12842238fe5113a23c4a798fcb0101018e03286a52872168c11f8095018e01aca1a80f90986018c047818f06b10256032935d0d4901960328077a4a20252038c4d90f8a15dc1e080bd11f6249c994406580521364032933b00d601dc59a8593165e026c33b8029017e136457386a3047a23ec5928801020601c458c8111098501de04d8677005202fc26c8077038e028404f8af315ce1a8c47a88fb11e6219c40088ef020602a458883b7118a09542b78a43004902a60338ae7047e24c4a9f8191059a0b2c203828d050605a4750945307960844584409f80524cc44978b1111e235e4a9f4077805201dc054809f26762c92054d33b165d01de239809b0e4619dc01484d900ee01ac5728631098646047068121243901de239809b00521364035807715ce0a8c1db83bd16220094254883280ef01ac01480bf09b201dc4e6892711364e9c15a407780d611cc1de80768137026c99d8b32813f1f1433b821c81374944c0e818881270954012408181024944bf28b3481032cdcbef8b3280ef0094672883280cb11cc1574029a4a200a202ac23f038e16340b68009024e03f403b80c8804b494401240538b42276c37d821280874fec2a6402580860d9c040802500ca014c61d809b17da024c5ce8a4922be2bfc5ab80552521026e0298c3b00860d9c040802500ca1a0406f892f26624ffc4788c1b16ae48c468381c524be1eac9da4093987202040298c3b0cea010c1b3802500ca2e7444987d30d462bfc478824502ea21c41e687ad26b24b5416882cb05ca061c0db809318361b24a9f8b5713da30d2049c3b728d1015640088fb051e46a2029cb9d00860d9c42f82ad0fa62bfa021c081004a2e7402980430a9a383406680a92f2e3aa433a80030c4230ea029c05515fe010c5ce806700a6020403280931862026c61c839327f25ebc619409b8086019c5ce805515fe02040128065070e0ab46098c3b02d6026c40081f70205026e43588fb29e646a43d182850691024e03282390102009433f86e1238e30e440082ad11f653cc61d405580862e740298067010200940328391070a01ac61c863100aa30c40e5887911f608dc4008b57020602e40ff405581f22f6412c894e80a7010c02a8c2501022e7431981df007a014c15c8f1480a7077c6128081173a18cc01e8065004a21dc3c281a1224a30e405c9545085e05dc2e8810300a61b2440081b911f6072c6184055984a026c03240438012015402180931492457c1334093813e010e02a8c39240228345398043048a2462021c055184a010c049920100aa016407990b6813f0204900800900aa055c612842b013e1fd45d790e4813f002404080250225026e0388b9c812f01540044025813e49440868097004a30e40ad814304ca116c61d84a1186a168c4f68b56812f009461c87d524a204340ad8143013e115c22a8c35012e2324465887d102a219c42b80e91866099404d8c3b06ce0e441c387c50eb22bfcbd08c13173a0f1438686eb0b3a07645f6813b0cfa50d407c8c1d1ad60fe41e48251221503a604f9251021a025c465885702b6601cbd78bed173a082c6094097804a30e4928810d0286115461a8457088e1f540ad82ad18764d0c5ab823f01d215bc04b809b26ba038c9cd8e5881d34944086814308aa30d4223802518720ab461d934316ae1d643ea854b09ca341c9ae816f0469027e9288064812f605413f85d5013d0096928806524a2050c086845b24a204340ad81430e46025c1fb95ff2f5e35ec21e802515fe0e4c0744097a4a2056c0a181e5012e168c9ae84a1024a4bf204bd251186a050c5ab89ed187607a49d585a10156025c0cb8e5883cb49446198aff27f22e7203dd5b3009601ea0efc01701e505fe31a81de81d3015492880e91b9e2e72074c05506d6015458483751751031625080c509550156106805507fa05fc074805502ae103c6cb824b0c7905fe02a820d0ebe10e4089802f21ce0c940359251286a0cec08640e9928a01560748055041a01ac0bf8439003a00bca1a84a5227a55cc6d3417f85763d5202ac0e9041a0ae402089d70152020c125822b0082013c06d8055007a) (ReplayFast.packedGroup 6 0x48340fe802480bf017c04a4073881e01ba02fd7f300bd01c633a806b005602ec03889ed14a22f145ed9335179d01be00a806a80b7003cc054053801e20f201ac0b5141d005600a805b00a607b401a872301e600f415c8b48806b005439180f311321e140d381fb06ee17ec01280210069016e02d806f24a204c2037c0150e4603cc0379251036501be0cd803c80b7005439180f301ca18c401e819b03da016cbef80150e4603cc0728631007a003c04c835909864a2c010912480b708cc02d822e80a71c8c0bf404d8776009200ac015009a014c0918877012a00bc02680530246005443b805f0dde1f54524802110f65f0c31d405380de10d400b8014809b38340378a0f084a01cc00f403786664204012401f9eb20aec87b4015802a007c0ef800f0eb60b54029403585f23efa00fc899006d0056037800f01e61d6c00a80350c25005699d801f2fbe0054004401f80de007c01ac0350099007e044875a802b1d6c079800f01da18f4b038499002a19d400f408981e6003c309408180421fa2037d25100dd016e0ef800f00a65ef444c805a80fb0c6c028406f991e0ab40378a49003101be5dd823300a5016e1de802480a7003c0ef9790806f009412a875a801f49440078053006e1292029c05b0332014a02dc00f00a603fc02bc1171c19014e007803716ca326c08b400f801e00dc037837f14120e341818053005e0a4c03582d107920f2c16985b700ae06a44348aed04ba0b142ba80212f1201f404084731206222c37f80e5045e08ccba883c1076e38845d88c6300b61b8462e40818356153203ec053005e003c037837f227201ac16883c907960b4c2db8057035210fa037c00f00d60b4402983c907960b4c2db8057035209740178037004a01bc89c8a0924a210fc0fa406f80a6003c1e4806b05a20f2c16985b700ae00bc14981a915da00dc138838506a2090c2e6818700fa01d40fc85ab088a01ba03ec07d019e030a03ec021032e074c2ae84a080af0cac4ec400f80423414029802700be1b1402b802f2f1200842ba89d7058a003c2398aed10d2062c481888b10de01f41818e2103aa065c180833d051a0df203ec021004e4694ab88235032d017e19881730049015e010802700a6015c6b980db00d6217c12282d1035e17ec13e8d3106622e4a007d263006e01d40a2805f1ae601ac0078a0903cd017e01382c513ae2bb40c581b10061014e035802700420b4c1688045812a0f2c1e48080806f011401b80ab00a6015cb0380411ae601ac11d814f01860b440c3405380d60b4416980370042011424f946700be239c3d8854d13ae0f2c1e4807d010216dc0448351048609cc0c386670ac6014c3b84089a27210fc0f040818ea602c4012407d805e18743a9814106720092032d43500d5017e47380270d85011603582d105a6239c36180ab05d201d40a28027001208fc50c83cb015e02cc6808200806f239c361403180ca1a92013c02702de00c401b81d7047e205a018c159048a0f7c0ca402782c601d4013832f13b60dfc140804500fa05e405592510106046c0358797006260c40e0803981ae042c09b811907822bb49e7806d0cea073a018c06b03ba07840e04027833a0022010c021038a029cb038009043e089c0ca81d1004e0e8cbdd8031071a00940c887450c9d00c601081d1038a009cbdd80a72c0e002410f8227032a49c4928822900620c0c3278bf307260f2c0c880031b5220d2018c02103a2071401397bb0746029cb038009043e089c0ca927100ea4944239811b039208a40128339000600c403583cb03220a7438081f1036a081ca2884c501f6054c7c840318042071405396070012074401397bb043e089c0ca81070671009e01081c5014e581c004821f044e06549288229006201ac01387b507420b6401c84c5227212a401287530006378c2228255026100e60108229038a087c11381950236029cb038081004e1ed41d0806b05b249c49288039126e12a401280d51bc500e604c854c804f00840e880a7043e00c40358229038a046cb038009015e1a54af58227032a49c403a84a100d601d424f84c3004d00c601081c5014e581c1e58008804300840048031047e341c09387ab050e0eaa018c021001205840118245048e0eaa010c021013e01ac07c8031044608b40ca8179035a009e9288865058a1534576818d026d00860188021011204141d2402180be00c492881790042024400183c9030e00e4254834d030211140134039800605e408d819707263f9c0c183a9074a042438080390802026a048c02100be0244012837f006249440bc806b01420eac3da82d92272131407d854c814300c40cb811b0042017c048802506fe0f240c38183079601ac19c852702710246181864f07260d34127405f806205e40cb838b048a0e14140802500be193c22f81eb033d017e1c58385048a00840408003172641f41c58025050200c40bc809124a2046c1d2844503ea102c07f40318042020405c823f0412038c2b78031052a017c01280a126760e141e5810903d6027c3a9875d04622f64369800307521d5c054817102ca2f843c083bd109d02a608797908143017c012803101c6082411f80210726027c0fc872103022fcc99d83d6813f0b34035405f806201ac16682090b46017a04dc003000210d475484451775017e018823f0212))) (q (ReplayFast.packedGroup 6 0x85a006c00700520004037801d0056008c042808b02f600341d789f704b24a72006c01d004a00a40038001034e01bc015802317e600bc0338051001a0c440184023805e00040d3808b0d8a00b403585fb07fe008ca5581331d3a03c407c8b930f6609bca84402d87220002015c029000e00040d3801d004a1c9c3278fc100a217ec03583250562008c82f402980de00740128097005600b4014403185763d1a015c31700f9007600e815f0051007600e838b005100760378097003a001c0158029081e0c0c8d5816514921d6c6cb91510e5e455a015c06f0052001c035808b081e0c0c23994e30fb609140a685eb01ae03da014c007000100760038001000e00740148113087201ac35d813e805303cc0a481310225008e16681db17b1006600c8050800f09540078023004a0e2c1228007079a1eb49ac8087071609141e687ab1492007401781df0256129401b80d90f21008e01185e9000e021c01182a500b2001c00e86c300ca2a42011c007004600bc00780868047024c07e800706760ce41e5837f07921b0c0358139073a0b3465a8527030d007e00f83212269007e14b805080330c448044007800e01bc04b840f008206740bc860903aa006407e804f041e35cc0248059038e07cc0498513060611cc017832b2f12095c01182b91c2a007a011c03d00a25ea41428147023e402200fd789003e0f8c44087df004640fc306902e80470a149039166803f44048ab40198b462332003c00700320d9c0aa4007800e0a3c1b3801f1ae618f415c803c803f0d9c00f852103de02642fd80a300bd007e035804106ce052c0418245010a001c0ce80d104d217ec8da803e800f0d9c017802701290006928806b0582001c5a1823f037e000410280290f8a007c011981d00aa005c0128bdb10f60ef4a0f8ba9123a21c44bb8bb7038a00840408203007a3da408e80530ac9008e00f9251000e2d0c11f800100462edc0e2802101025114101850702ce16d2011d25100d601bc00781bf0002081401580290f8a0e541db859b223e2494bda88f730362f3c1fb8a62803f4944035806f037e00041028007168600ac01487c50ade008c5db8d6f07860edc00f875b223e5ed4c0380d7179e19fcc0d82a911e61c94ab6401fa4a2001c5a1856f0182008c5db806f00d606fc00082050052103c00f8723303a1f5402a8017004a2f6c43d8d0f17522e9436c82e7049a428c72e9094805349440008be0804700849c54007a4a2001c0154001afbe000407782af284e008c15683932fbe00a4bda800f238a1694468402980d608fc0128865141e0b3439080e317e5008ebee80012fbe03bc157400192ca5f7c00094270b4e2cf456080e7055a0bfc3b0800f0726349c0114001afbe00ac0008b42803f00a49288063003d008ebda829e803f2b34003c007001207540378001000e008c01886c300d6007c945805b0481007e011806f000e11140ea800100621b0c1e483cb087a005c0178121025601ac04f803900fe159450782370536297c01d83f7003e01b402183fb034601a41c94043a42e023c08a403b9f2a045a01cc2cf008e1d4c022802509520ce413681391fd60bcc4da4031801e002401080270792111421e8017024201ac30d93fb00b639cc01c40239c1a008401180170242010a011ce0d00de0754011401f807606fa009c04701d5001e00980071c1a008400f4013800e3834009800700ce000405d823703aa0084020960701a202940188c6f195e0f0c0dd80e1043605a40c382450ba500c605d8103100223ec00781d529e601ac33e82528027019c05d800702061fec40d8001001e08dc0ea80cb01c2026c706807500420104b03805d250601ac2b782530f6a501a003c013022e001c030802115221b0a003c001002604641e0812f022e01bc05d800f046e075406b803109a619d43e289ed1952001c494863d0ade00bc0de84ab004e44f2018c1bb0002004c08c83c1022e019c05d823703aa032c07081010ff6206c94181e30ade05f409d90590956046c062401380260e5400fc05b00d5004e0378031095a000405d800f046e075400f84d900d61a5409e803b0bc212641e09125002618c4663403b80e22f82018c43900c9007e007803b00ba0f04010801f06ba1b0c7b4807901fe10e41bb401383aa0e340268007881e003c0bc801f06ba17845a284391eb5000600081d50f9e381400396bb0f1e004c01386c30c4202b417d801b0b220a92009c095008a027c0bc86c2800f000470287cf00de07542fa879500120f2401880570026001c361401387921f3c3c796bb0bea381431080ad05f602240098225034a024202bc7cf0f1e1d84702829f0f2a5aec2fa82ad030a01b40c680770d86188405680891d62140cbda89652d8a015a03bc027013a0b12018c565013a2bb2000c02f00de07540188001088a05e442f400183aa00c4017806f0002008a01ac1c310c9008e2a680230889000601781d5000204dc03b8035004a075c1dd803d12561a7422280670019000601781d5000200d401281d70e9100d60c9813d0889000600082150e920092018c06f0176383405086f1006200bc37f93ab004a02343a481dd006900c69d58030814300bc007835d06ee46ac01283bb1ed201e400f409b80760f0405d81d502fa1fc405b409982b20202048c9650061022602287531c0a) (q (ReplayFast.packedGroup 4 0xc00b8013004a0ce401380108003000400680150006002400080050015005600581dd00dd001606981590026001410c919e801700040058003001a004c327400b80020034003803300020614009806b058225440058fbf00e601bc03d93c9002900361c580248013001c00484730026003401380190036009419c80030051006e009864f0016000c1488fbe8033004c0008185071601cc012801f0016181406e800f00960052006c3c900d6003400c838d06fe00a409080113062198489c801b286a382a008c0070022159200cc093001b004c000838b004a00640018005001a467a00cc001071601bc012807300d60b04b3c800f0002061400980071cf23efc005807b0029005e002815d05060fc200ac013002a0c844aa401580260062005c013000e002c190830d1d0d003600280130b6a0aec006400580260c8c0024013800e00ac009802504aa00040048017048a0e140958d4a802700ac017806b000e0074194800f002a103c1c6837f07920f2c011812b059a0b3c1ce813905d6061c3f28021002500ae0358007002a00241e483cb005200041c5838508460b3c34986950d8605bc6a24029801e001c6d04023800e15d42168035025a2bb200ec00700110036189908e800f00a40038001034e01bc042808b034200343048179129a) (ReplayFast.packedGroup 0 0x1d0002004c003800f0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40024 : (runProg 6 (evenMask 217) (s40024,get4 s40024 0) p40024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h82 h84 h86 h88 h94 h96 h98 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s40024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R Z7296 u94 94),(R u1 Z3 1)⟩,⟨(R Z720 u94 94),Z4436,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1808,(R Z5495 u48 48),Z1808,Z1808⟩,⟨(R u49 Z2549 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z172,Z3632,Z7577,Z172⟩,⟨(R u18 Z972 18),Z4732,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1931,(R Z5764 u48 48),Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R Z6720 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3843,(R Z7702 u94 94),(R Z374 u24 24)⟩,⟨Z1287,Z4976,Z1287,Z1287⟩,⟨(R u106 Z2168 106),Z6031,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3011 106),(R Z6861 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4124 u84 84),(R (R Z7830 u104 104) u118 118),(R u79 Z557 79)⟩,⟨Z1423,(R Z5187 u48 48),Z1423,Z1423⟩,⟨(R (R Z2374 u42 42) u48 48),Z6300,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3198,(R Z7007 u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7349 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z4504,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1827,Z5543,Z1827,Z1827⟩,⟨(R u113 Z2633 113),Z6600,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7629,(R u1 Z213 1)⟩,⟨Z1069,Z4816,Z1069,Z1069⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5812 u48 48),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R Z2881 u24 24),(R Z6777 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R (R Z7726 u94 94) u108 108),(R u1 Z415 1)⟩,⟨(R u18 Z1305 18),Z5026,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2214,(R Z6096 u118 118),Z2214,Z2214⟩,⟨Z3068,(R Z6899 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z599,Z4186,Z599,Z599⟩,⟨Z1492,(R Z5234 u84 84),Z1492,Z1492⟩,⟨(R u106 Z2391 106),Z6404,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3239 63),(R Z7057 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,(R Z7397 u118 118),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),Z4600,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5613 u48 48),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2678,(R (R Z6648 u104 104) u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u22 Z267 22),Z3726,(R Z7649 u98 98),(R u22 Z267 22)⟩,⟨Z1129,(R Z4894 u48 48),Z1129,Z1129⟩,⟨(R Z2025 u104 104),(R Z5865 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6818 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3998,(R (R Z7746 u98 98) u118 118),(R Z481 u42 42)⟩,⟨Z1356,(R Z5065 u84 84),Z1356,Z1356⟩,⟨(R Z2266 u42 42),Z6139,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3106,Z6942,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z645 79),(R Z4244 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1520 22),(R Z5277 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2504 u104 104),Z6460,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R (R Z7446 u98 98) u104 104),(R u65 Z129 65)⟩,⟨Z926,(R Z4680 u48 48),Z926,Z926⟩,⟨Z1911,Z5669,Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6687 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3791,(R Z7681 u108 108),(R u15 Z309 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4929 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2053,(R Z5992 u98 98),Z2053,Z2053⟩,⟨(R Z2991 u42 42),(R Z6838 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z4064,(R Z7788 u108 108),(R u106 Z503 106)⟩,⟨(R Z1390 u95 95),Z5136,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2339,Z6248,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z6986 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,Z4384,Z691,Z691⟩,⟨(R Z1734 u42 42),(R (R Z5309 u48 48) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2532 113),(R Z6520 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7129 u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3408,(R Z7321 u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R Z4456 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,(R Z5505 u48 48),Z1814,Z1814⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6572,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩⟩,⟨⟨Z180,Z3639,(R (R Z7583 u94 94) u108 108),Z180⟩,⟨Z979,Z4750,Z979,Z979⟩,⟨Z1935,(R Z5779 u48 48),Z1935,Z1935⟩,⟨(R u127 Z2840 127),Z6736,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3854,(R Z7706 u94 94),(R Z379 u24 24)⟩,⟨Z1291,(R Z4987 u48 48),Z1291,Z1291⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6056,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3024 63),(R Z6872 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z574,Z4140,(R (R Z7848 u108 108) u118 118),Z574⟩,⟨Z1430,Z5192,Z1430,Z1430⟩,⟨(R u106 Z2379 106),Z6316,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3209,Z7012,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R (R Z7355 u98 98) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),Z4554,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1831,Z5550,Z1831,Z1831⟩,⟨Z2645,(R Z6612 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3690,(R (R Z7633 u94 94) u98 98),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R Z4834 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5828 u48 48),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2885 u24 24),(R Z6786 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7731 u94 94),(R u65 Z437 65)⟩,⟨Z1317,Z5034,Z1317,Z1317⟩,⟨Z2235,Z6108,Z2235,Z2235⟩,⟨Z3085,(R Z6922 u98 98),Z3085,Z3085⟩⟩,⟨⟨Z608,(R Z4202 u84 84),Z608,Z608⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5243 u48 48) u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2398,Z6416,Z2398,Z2398⟩,⟨(R u63 Z3247 63),Z7070,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z7423 u94 94),Z88⟩,⟨(R u96 (R u79 Z792 79) 96),Z4610,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1873,Z5623,Z1873,Z1873⟩,⟨Z2685,(R Z6656 u108 108),Z2685,Z2685⟩⟩,⟨⟨Z284,Z3737,(R Z7660 u104 104),Z284⟩,⟨(R Z1154 u24 24),Z4901,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2031,Z5872,Z2031,Z2031⟩,⟨(R u113 Z2953 113),Z6826,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4016,(R (R (R Z7752 u98 98) u104 104) u118 118),(R Z485 u42 42)⟩,⟨Z1366,(R Z5072 u84 84),Z1366,Z1366⟩,⟨Z2312,Z6147,Z2312,Z2312⟩,⟨Z3115,(R Z6971 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),(R Z4252 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5283 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2514 49),Z6472,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7116 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z147,Z3577,(R Z7459 u118 118),Z147⟩,⟨(R Z939 u17 17),(R Z4694 u48 48),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1918,(R Z5694 u48 48),Z1918,Z1918⟩,⟨(R u113 Z2744 113),(R Z6696 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3797,(R (R Z7688 u94 94) u98 98),(R u79 Z328 79)⟩,⟨(R Z1257 u17 17),(R Z4934 u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2105 u42 42),(R Z6004 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6842 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z512,Z4072,(R (R Z7798 u104 104) u108 108),Z512⟩,⟨Z1396,Z5154,Z1396,Z1396⟩,⟨Z2344,Z6260,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R (R Z6990 u94 94) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4400,Z695,Z695⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨(R u113 Z2536 113),(R Z6531 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R Z7145 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R Z7338 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4464,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1819,Z5515,Z1819,Z1819⟩,⟨(R u49 Z2607 49),Z6580,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z189,Z3645,(R Z7587 u94 94),Z189⟩,⟨(R u18 Z986 18),(R Z4774 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1939,(R Z5785 u48 48),Z1939,Z1939⟩,⟨(R u127 Z2849 127),(R Z6746 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3861,(R (R Z7714 u94 94) u104 104),(R u88 Z391 88)⟩,⟨(R u18 Z1296 18),(R Z4998 u48 48),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6068,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3049 127),(R Z6877 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z583,Z4160,Z583,Z583⟩,⟨(R u96 Z1439 96),(R Z5220 u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2383,(R Z6324 u104 104),Z2383,Z2383⟩,⟨(R Z3226 u94 94),(R (R Z7020 u104 104) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R Z7375 u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),Z4568,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1835,(R Z5562 u48 48),Z1835,Z1835⟩,⟨Z2665,Z6627,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3699,(R Z7640 u94 94),(R u65 Z237 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4859,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1981,Z5835,Z1981,Z1981⟩,⟨Z2912,Z6806,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R (R Z7736 u98 98) u108 108),(R u65 Z447 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5051 u48 48),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2240 u108 108),Z6123,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,(R Z6930 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R Z615 u108 108),(R Z4216 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1506,(R Z5248 u84 84),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6428,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7080 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R Z7432 u118 118),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4628,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,(R Z5643 u48 48),Z1896,Z1896⟩,⟨(R Z2695 u84 84),(R Z6668 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z294 u86 86),Z3745,(R (R Z7668 u104 104) u108 108),(R Z294 u86 86)⟩,⟨(R u88 Z1161 88),(R Z4917 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2037,Z5959,Z2037,Z2037⟩,⟨Z2961,(R Z6830 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z492 106),(R Z4034 u48 48),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u106 Z492 106)⟩,⟨Z1375,Z5102,Z1375,Z1375⟩,⟨Z2319,Z6156,Z2319,Z2319⟩,⟨(R Z3121 u108 108),(R Z6975 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4336,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6495 u94 94) u98 98),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3295 127),(R Z7120 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z160,Z3589,(R (R Z7472 u104 104) u118 118),Z160⟩,⟨Z960,(R Z4710 u48 48),Z960,Z960⟩,⟨Z1923,Z5705,Z1923,Z1923⟩,⟨(R u22 Z2766 22),(R Z6704 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R (R (R Z7692 u94 94) u98 98) u108 108),(R u79 Z340 79)⟩,⟨Z1264,Z4958,Z1264,Z1264⟩,⟨(R u106 Z2112 106),(R Z6012 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),(R Z6847 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4092,(R (R Z7810 u108 108) u118 118),(R u79 Z539 79)⟩,⟨Z1403,(R Z5161 u48 48),Z1403,Z1403⟩,⟨Z2356,(R Z6276 u108 108),Z2356,Z2356⟩,⟨Z3175,(R (R Z6994 u98 98) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z704,(R Z4408 u48 48),Z704,Z704⟩,⟨Z1788,(R Z5439 u48 48),Z1788,Z1788⟩,⟨(R u113 Z2540 113),(R Z6539 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7155 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R Z7343 u94 94) u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z738 15),Z4484,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1823,Z5523,Z1823,Z1823⟩,⟨(R u113 Z2622 113),Z6591,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3665,Z7611,(R Z193 u84 84)⟩,⟨(R Z1049 u17 17),Z4799,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1943,(R Z5803 u48 48),Z1943,Z1943⟩,⟨Z2859,(R Z6768 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z406,Z3866,(R (R Z7721 u94 94) u118 118),Z406⟩,⟨Z1301,(R Z5017 u48 48),Z1301,Z1301⟩,⟨Z2192,Z6080,Z2192,Z2192⟩,⟨(R u127 Z3057 127),(R Z6890 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z588,Z4178,Z588,Z588⟩,⟨Z1470,(R Z5226 u84 84),Z1470,Z1470⟩,⟨(R u106 Z2387 106),(R Z6343 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3233 63),(R Z7032 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R Z7382 u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4580,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1854,(R Z5582 u48 48),Z1854,Z1854⟩,⟨Z2670,(R (R Z6636 u104 104) u108 108),Z2670,Z2670⟩⟩,⟨⟨Z247,Z3716,(R Z7644 u98 98),Z247⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4867,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2015,(R Z5858 u48 48),Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6812,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3976,(R (R Z7741 u98 98) u104 104),Z455⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5059 u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2252,(R Z6131 u98 98),Z2252,Z2252⟩,⟨Z3096,Z6937,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z620 15),(R Z4234 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,(R Z5268 u84 84),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6448,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7100 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R Z7440 u94 94),(R u65 Z118 65)⟩,⟨(R u22 (R u18 Z877 18) 22),Z4644,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1901,Z5650,Z1901,Z1901⟩,⟨(R Z2699 u84 84),(R Z6676 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z298 u86 86),Z3765,(R Z7672 u104 104),(R Z298 u86 86)⟩,⟨(R Z1181 u95 95),(R Z4923 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨(R Z2986 u42 42),(R (R Z6834 u94 94) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z4050,(R (R Z7768 u98 98) u118 118),(R u106 Z498 106)⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨Z2329,Z6167,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R Z6982 u94 94) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z684,Z4370,Z684,Z684⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5301 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6512 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7124 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z164,Z3595,(R Z7486 u118 118),Z164⟩,⟨(R Z965 u84 84),(R Z4718 u48 48),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1927,(R Z5757 u48 48),Z1927,Z1927⟩,⟨(R u22 Z2773 22),Z6713,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R (R Z7696 u94 94) u98 98),(R u79 Z346 79)⟩,⟨Z1282,Z4967,Z1282,Z1282⟩,⟨(R u106 Z2119 106),(R Z6023 u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3007 106),(R Z6854 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4112,(R (R Z7824 u104 104) u108 108),(R u79 Z550 79)⟩,⟨Z1410,Z5171,Z1410,Z1410⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6287 u118 118),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3194,(R Z6998 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z712,Z4420,Z712,Z712⟩,⟨Z1797,Z5470,Z1797,Z1797⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6551 u98 98) u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3392,(R Z7166 u108 108),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,(R Z7302 u108 108),(R u1 Z4 1)⟩,⟨(R Z721 u94 94),Z4440,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1809,(R Z5499 u48 48),Z1809,Z1809⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6564 u98 98) u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨Z174,Z3633,(R (R Z7578 u94 94) u98 98),Z174⟩,⟨(R u18 Z973 18),Z4737,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1932,Z5765,Z1932,Z1932⟩,⟨(R u63 Z2826 63),Z6728,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3847,(R (R Z7703 u94 94) u118 118),(R Z376 u24 24)⟩,⟨Z1288,Z4981,Z1288,Z1288⟩,⟨(R u106 Z2169 106),Z6032,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,(R (R Z6864 u104 104) u108 108),Z3013,Z3013⟩⟩,⟨⟨Z562,Z4134,(R (R Z7832 u104 104) u118 118),Z562⟩,⟨Z1424,(R Z5188 u48 48),Z1424,Z1424⟩,⟨(R u106 Z2375 106),Z6304,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3199,(R Z7009 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7350 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z4506,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨(R u113 Z2634 113),(R Z6603 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z218,Z3686,(R Z7630 u118 118),Z218⟩,⟨(R Z1070 u86 86),Z4820,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5813 u48 48),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2882 u24 24),Z6781,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R (R Z7728 u94 94) u118 118),(R u1 Z426 1)⟩,⟨(R u18 Z1306 18),Z5027,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2229,Z6099,Z2229,Z2229⟩,⟨Z3071,Z6917,Z3071,Z3071⟩⟩,⟨⟨Z602,Z4188,Z602,Z602⟩,⟨Z1493,(R Z5237 u84 84),Z1493,Z1493⟩,⟨(R u106 Z2392 106),(R Z6408 u94 94),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3241 63),(R Z7061 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R Z7412 u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),Z4604,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5614,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2679,(R Z6651 u104 104),Z2679,Z2679⟩⟩,⟨⟨Z275,Z3729,(R (R Z7650 u98 98) u118 118),Z275⟩,⟨(R Z1150 u24 24),(R Z4898 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5869 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6819 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4000,(R (R (R Z7749 u98 98) u104 104) u108 108),(R Z482 u42 42)⟩,⟨Z1362,(R (R Z5069 u48 48) u84 84),Z1362,Z1362⟩,⟨(R (R Z2268 u42 42) u48 48),Z6140,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3108,Z6943,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),(R Z4246 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5279 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6464,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7107 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z7450 u98 98),(R u65 Z130 65)⟩,⟨Z927,Z4684,Z927,Z927⟩,⟨Z1912,Z5670,Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z6688 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3792,(R Z7683 u118 118),(R u15 Z315 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4931 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2056 u48 48),Z5996,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2992,(R Z6839 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u106 Z504 106),Z4066,(R (R Z7789 u108 108) u118 118),(R u106 Z504 106)⟩,⟨(R Z1392 u95 95),Z5148,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2341,(R Z6252 u94 94),Z2341,Z2341⟩,⟨(R u127 Z3153 127),(R (R Z6987 u94 94) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,Z4388,Z692,Z692⟩,⟨Z1735,(R Z5310 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R Z6524 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R (R Z7130 u98 98) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3410,(R Z7332 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),Z4458,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,Z5506,Z1815,Z1815⟩,⟨Z2594,(R Z6575 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z182,Z3641,(R Z7584 u94 94),Z182⟩,⟨Z980,(R Z4751 u84 84),Z980,Z980⟩,⟨Z1936,Z5780,Z1936,Z1936⟩,⟨(R u127 Z2841 127),(R Z6737 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3858,(R Z7708 u94 94),(R u88 Z382 88)⟩,⟨Z1292,Z4988,Z1292,Z1292⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6060 u94 94),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4142,(R Z7852 u118 118),Z579⟩,⟨(R u96 Z1432 96),(R Z5208 u84 84),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2380 106),Z6319,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3215,(R Z7014 u118 118),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R Z7359 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z750 79),Z4556,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1832,(R Z5555 u48 48),Z1832,Z1832⟩,⟨Z2647,Z6619,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3691,(R (R Z7636 u94 94) u104 104),(R u65 Z227 65)⟩,⟨Z1075,Z4839,Z1075,Z1075⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5832 u48 48),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u88 Z2892 88),(R Z6788 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R (R Z7732 u94 94) u118 118),(R u65 Z440 65)⟩,⟨Z1318,Z5035,Z1318,Z1318⟩,⟨(R Z2236 u108 108),Z6112,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R Z6925 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z612,(R Z4204 u84 84),Z612,Z612⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5244 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2401,Z6420,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z7071 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R Z7424 u98 98),(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4612,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1892,(R Z5628 u48 48),Z1892,Z1892⟩,⟨Z2687,Z6660,Z2687,Z2687⟩⟩,⟨⟨Z286,Z3738,(R Z7662 u108 108),Z286⟩,⟨(R u88 Z1156 88),Z4903,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2033,Z5874,Z2033,Z2033⟩,⟨(R u113 Z2955 113),(R Z6827 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z486,Z4020,(R (R Z7753 u98 98) u104 104),Z486⟩,⟨Z1369,Z5088,Z1369,Z1369⟩,⟨Z2316,Z6148,Z2316,Z2316⟩,⟨(R Z3118 u108 108),(R Z6972 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4320,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5284 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2515 49),(R Z6476 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7117,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z155,Z3578,(R Z7466 u118 118),Z155⟩,⟨(R Z940 u17 17),(R Z4696 u48 48),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1919,(R Z5702 u48 48),Z1919,Z1919⟩,⟨(R u113 Z2745 113),Z6699,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3799,(R (R Z7689 u94 94) u98 98),(R u79 Z331 79)⟩,⟨(R Z1259 u17 17),(R Z4935 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2107 u42 42),Z6007,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,(R (R Z6843 u98 98) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z518 15),Z4084,(R Z7800 u104 104),(R u15 Z518 15)⟩,⟨Z1397,Z5155,Z1397,Z1397⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z6991 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4402,Z696,Z696⟩,⟨Z1770,Z5422,Z1770,Z1770⟩,⟨(R u113 Z2537 113),(R Z6532 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7150 u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,Z7340,(R u65 Z20 65)⟩,⟨(R u15 Z734 15),Z4466,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1820,(R Z5517 u48 48),Z1820,Z1820⟩,⟨(R u49 Z2610 49),(R Z6583 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3647,(R Z7588 u98 98),(R Z190 u84 84)⟩,⟨(R Z995 u24 24),(R Z4775 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1940,Z5787,Z1940,Z1940⟩,⟨(R u127 Z2850 127),Z6747,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3862,(R (R Z7715 u94 94) u104 104),(R u88 Z393 88)⟩,⟨(R u18 Z1297 18),Z4999,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6075 u104 104),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3050 127),(R Z6879 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z585,Z4168,Z585,Z585⟩,⟨(R Z1444 u84 84),(R Z5222 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2384,Z6328,Z2384,Z2384⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7021 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3489,(R (R Z7378 u104 104) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u79 Z757 79) u95 95),Z4572,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1836,(R Z5573 u48 48),Z1836,Z1836⟩,⟨Z2666,Z6628,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R (R Z7641 u94 94) u118 118),(R u65 Z238 65)⟩,⟨(R u22 Z1085 22),(R Z4864 u48 48),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1989,(R Z5853 u48 48),Z1989,Z1989⟩,⟨(R u49 Z2914 49),(R Z6807 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R Z7738 u98 98),(R u65 Z449 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5052 u48 48),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2241,Z6124,Z2241,Z2241⟩,⟨Z3093,Z6934,Z3093,Z3093⟩⟩,⟨⟨(R Z616 u108 108),(R Z4220 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,(R Z5249 u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6432 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7096 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,(R (R Z7434 u94 94) u98 98),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4634 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R Z5647 u48 48),Z1897,Z1897⟩,⟨(R Z2696 u84 84),Z6671,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z295,Z3746,(R Z7669 u104 104),Z295⟩,⟨(R u88 Z1162 88),Z4918,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨Z2965,(R Z6831 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u106 Z495 106),(R Z4036 u48 48),(R (R Z7762 u98 98) u108 108),(R u106 Z495 106)⟩,⟨Z1376,Z5105,Z1376,Z1376⟩,⟨Z2326,Z6159,Z2326,Z2326⟩,⟨(R Z3122 u108 108),(R Z6977 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z669,Z4348,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z161,Z3591,(R Z7473 u104 104),Z161⟩,⟨Z961,(R Z4712 u48 48),Z961,Z961⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨Z2767,Z6707,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z341 79),Z3827,(R (R Z7693 u94 94) u98 98),(R u79 Z341 79)⟩,⟨Z1267,(R Z4962 u48 48),Z1267,Z1267⟩,⟨(R u106 Z2113 106),Z6015,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3004,(R Z6849 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z543 79),Z4104,(R Z7813 u118 118),(R u79 Z543 79)⟩,⟨Z1404,Z5162,Z1404,Z1404⟩,⟨Z2357,Z6280,Z2357,Z2357⟩,⟨Z3177,(R Z6995 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z706,Z4410,Z706,Z706⟩,⟨Z1789,(R Z5450 u48 48),Z1789,Z1789⟩,⟨Z2541,(R (R Z6544 u98 98) u104 104),Z2541,Z2541⟩,⟨Z3363,(R (R Z7156 u104 104) u118 118),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7344 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z739 15),(R Z4498 u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1824,(R Z5528 u48 48),Z1824,Z1824⟩,⟨(R u113 Z2623 113),(R Z6595 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3677,(R Z7617 u104 104),Z194⟩,⟨Z1063,Z4804,Z1063,Z1063⟩,⟨Z1944,Z5805,Z1944,Z1944⟩,⟨Z2860,(R Z6772 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R Z7722 u94 94),(R u1 Z408 1)⟩,⟨(R u18 Z1302 18),Z5019,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2193,(R Z6084 u108 108),Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R Z6891 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z590,Z4180,Z590,Z590⟩,⟨Z1471,(R Z5227 u84 84),Z1471,Z1471⟩,⟨Z2388,(R Z6344 u118 118),Z2388,Z2388⟩,⟨(R u63 Z3234 63),(R Z7034 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3498,(R Z7389 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z785 79),Z4584,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5583 u48 48),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2671,(R Z6639 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u22 Z261 22),Z3719,(R (R Z7645 u98 98) u104 104),(R u22 Z261 22)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4872 u48 48),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2016,(R Z5859 u48 48),Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R Z6813 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z3980,(R Z7742 u98 98),Z459⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5061 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2262,(R Z6132 u98 98),Z2262,Z2262⟩,⟨Z3097,(R Z6939 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4238 u48 48) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1517 22),(R (R Z5273 u48 48) u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6452 u94 94),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),Z7101,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R Z7441 u94 94),(R u65 Z126 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4648,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1905,Z5652,Z1905,Z1905⟩,⟨Z2700,(R Z6679 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R Z299 u86 86),Z3767,(R Z7676 u118 118),(R Z299 u86 86)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4924 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2049,(R Z5985 u94 94),Z2049,Z2049⟩,⟨(R Z2988 u42 42),(R Z6835 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z499,Z4052,(R Z7774 u118 118),Z499⟩,⟨Z1387,(R Z5123 u48 48),Z1387,Z1387⟩,⟨Z2330,Z6168,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z6983 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4372,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5303 u48 48) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z6515 u94 94) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7125 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3596,(R Z7567 u94 94),Z165⟩,⟨(R Z966 u84 84),(R Z4720 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z5758,Z1928,Z1928⟩,⟨Z2774,Z6715,Z2774,Z2774⟩⟩,⟨⟨Z349,Z3831,(R Z7697 u94 94),Z349⟩,⟨Z1283,Z4969,Z1283,Z1283⟩,⟨Z2121,(R Z6024 u118 118),Z2121,Z2121⟩,⟨(R u106 Z3008 106),Z6855,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4116,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u79 Z551 79)⟩,⟨Z1414,(R Z5179 u48 48),Z1414,Z1414⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6288 u118 118),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3195,(R (R Z6999 u98 98) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z715,Z4422,Z715,Z715⟩,⟨Z1798,(R Z5477 u48 48),Z1798,Z1798⟩,⟨(R u49 Z2546 49),(R (R Z6552 u98 98) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,Z7171,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3401,Z7304,(R u1 Z5 1)⟩,⟨(R Z722 u94 94),Z4450,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1812,(R Z5503 u48 48),Z1812,Z1812⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6567 u98 98),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨Z176,Z3635,(R Z7580 u94 94),Z176⟩,⟨(R u18 Z974 18),Z4742,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1933,(R Z5775 u48 48),Z1933,Z1933⟩,⟨(R u127 Z2834 127),(R Z6729 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3848,(R Z7704 u94 94),(R Z377 u24 24)⟩,⟨Z1289,Z4982,Z1289,Z1289⟩,⟨(R u106 Z2172 106),Z6040,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3018,(R Z6866 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4136,(R (R Z7846 u108 108) u118 118),Z565⟩,⟨(R u96 Z1426 96),(R Z5189 u48 48),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2377,(R Z6308 u94 94),Z2377,Z2377⟩,⟨Z3200,Z7010,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7351 u94 94) u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),Z4510,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1829,(R Z5547 u48 48),Z1829,Z1829⟩,⟨(R u113 Z2635 113),(R Z6604 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,Z7631,(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),(R Z4822 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5814,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R Z2883 u24 24),(R Z6782 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z429,Z3877,(R Z7729 u94 94),Z429⟩,⟨(R u18 Z1308 18),(R Z5032 u48 48),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2230,Z6100,Z2230,Z2230⟩,⟨Z3074,Z6920,Z3074,Z3074⟩⟩,⟨⟨Z603,(R Z4198 u84 84),Z603,Z603⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5238 u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u106 Z2393 106),(R Z6411 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3242 63),Z7064,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R Z7418 u108 108),(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4606 u48 48),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5615,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2681,(R Z6652 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z277,Z3732,(R Z7653 u104 104),Z277⟩,⟨(R Z1151 u24 24),(R Z4899 u48 48),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5870 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6822 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4012,(R (R Z7750 u98 98) u104 104),(R Z483 u42 42)⟩,⟨Z1363,(R Z5070 u84 84),Z1363,Z1363⟩,⟨Z2295,(R Z6143 u104 104),Z2295,Z2295⟩,⟨Z3110,(R Z6944 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z647 79),(R Z4248 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5281 u48 48) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6467 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7108 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z139,Z3574,(R (R Z7451 u98 98) u118 118),Z139⟩,⟨Z934,Z4688,Z934,Z934⟩,⟨Z1913,Z5671,Z1913,Z1913⟩,⟨(R u113 Z2739 113),Z6691,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3793,(R Z7685 u118 118),(R u15 Z318 15)⟩,⟨Z1235,(R Z4932 u84 84),Z1235,Z1235⟩,⟨Z2083,Z5999,Z2083,Z2083⟩,⟨(R u106 Z2994 106),(R Z6840 u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4068,(R Z7790 u108 108),(R u106 Z505 106)⟩,⟨(R Z1393 u95 95),Z5149,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,(R Z6255 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6988 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4392,Z693,Z693⟩,⟨(R Z1736 u42 42),(R Z5311 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2534 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R (R Z7132 u98 98) u108 108),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R Z7333 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z730 15),Z4460,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z5511,Z1817,Z1817⟩,⟨(R u49 Z2597 49),(R Z6576 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z185,Z3642,(R Z7585 u94 94),Z185⟩,⟨(R u18 Z984 18),(R Z4764 u48 48),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1937,(R Z5783 u48 48),Z1937,Z1937⟩,⟨(R u127 Z2846 127),(R Z6738 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3859,(R (R Z7710 u94 94) u118 118),(R u88 Z385 88)⟩,⟨(R u18 Z1293 18),Z4989,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6063 u98 98),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3037 63),(R Z6875 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z580,Z4152,Z580,Z580⟩,⟨(R u96 Z1433 96),(R Z5214 u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2381 106),Z6320,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3224 u118 118),(R (R Z7017 u104 104) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R (R Z7360 u98 98) u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z751 79),Z4560,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,Z5556,Z1833,Z1833⟩,⟨Z2654,(R Z6623 u118 118),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z232 65),Z3692,(R (R Z7638 u94 94) u108 108),(R u65 Z232 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4845 u48 48),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1977,(R Z5833 u48 48),Z1977,Z1977⟩,⟨(R u88 Z2903 88),Z6790,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7733 u98 98),(R u65 Z441 65)⟩,⟨Z1324,(R Z5043 u48 48),Z1324,Z1324⟩,⟨(R Z2237 u108 108),Z6119,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,Z6928,Z3087,Z3087⟩⟩,⟨⟨(R Z613 u108 108),(R Z4206 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1499 u95 95),(R Z5245 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6423 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7075 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R Z7427 u104 104),(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4616,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1893,(R Z5639 u48 48),Z1893,Z1893⟩,⟨Z2690,Z6663,Z2690,Z2690⟩⟩,⟨⟨Z288,Z3739,(R Z7665 u118 118),Z288⟩,⟨(R u88 Z1158 88),(R Z4904 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2034,Z5918,Z2034,Z2034⟩,⟨(R u113 Z2956 113),Z6828,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z488,Z4028,(R (R Z7757 u98 98) u118 118),Z488⟩,⟨Z1370,(R Z5098 u48 48),Z1370,Z1370⟩,⟨Z2317,(R Z6151 u108 108),Z2317,Z2317⟩,⟨Z3119,Z6973,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),Z4324,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5287 u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2516 49),(R Z6488 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3293 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z158,Z3579,(R (R Z7469 u104 104) u108 108),Z158⟩,⟨(R Z941 u17 17),Z4700,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1920,(R Z5703 u48 48),Z1920,Z1920⟩,⟨(R Z2750 u118 118),Z6700,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R (R (R Z7690 u94 94) u98 98) u104 104),(R u79 Z334 79)⟩,⟨(R Z1260 u17 17),(R Z4936 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2108 u42 42),Z6008,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),(R Z6845 u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4086,(R (R Z7801 u104 104) u118 118),(R u15 Z519 15)⟩,⟨Z1398,Z5156,Z1398,Z1398⟩,⟨Z2347,(R Z6268 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6992 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4404,Z697,Z697⟩,⟨Z1786,(R Z5427 u48 48),Z1786,Z1786⟩,⟨(R u113 Z2538 113),(R Z6535 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R (R Z7153 u104 104) u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R Z7341 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z735 15),Z4468,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z5520,Z1821,Z1821⟩,⟨Z2619,(R Z6584 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R Z191 u84 84),Z3651,(R (R Z7595 u98 98) u118 118),(R Z191 u84 84)⟩,⟨Z1023,(R (R Z4780 u48 48) u84 84),Z1023,Z1023⟩,⟨Z1941,(R Z5792 u48 48),Z1941,Z1941⟩,⟨(R u127 Z2852 127),Z6764,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3863,(R (R (R Z7716 u94 94) u104 104) u118 118),(R u88 Z396 88)⟩,⟨Z1298,Z5000,Z1298,Z1298⟩,⟨Z2189,(R Z6076 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6881 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z586,(R Z4174 u48 48),Z586,Z586⟩,⟨Z1447,(R Z5223 u84 84),Z1447,Z1447⟩,⟨(R u106 Z2385 106),(R Z6332 u108 108),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7025 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R Z7380 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4574 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1837,(R Z5577 u48 48),Z1837,Z1837⟩,⟨Z2667,(R Z6631 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3704,(R Z7642 u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1086 22),Z4865,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1990,Z5855,Z1990,Z1990⟩,⟨(R u49 Z2917 49),(R Z6808 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R (R Z7739 u98 98) u118 118),(R u65 Z450 65)⟩,⟨(R Z1337 u94 94),(R Z5053 u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2250,(R Z6127 u94 94),Z2250,Z2250⟩,⟨Z3094,(R Z6935 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R Z617 u108 108),(R Z4224 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u22 Z1508 22),(R Z5250 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6436,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7097 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R (R Z7437 u94 94) u104 104),(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z875 18) 22),(R Z4636 u48 48),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1899,(R Z5648 u48 48),Z1899,Z1899⟩,⟨(R Z2697 u84 84),Z6672,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z296 u86 86),Z3756,(R Z7670 u104 104),(R Z296 u86 86)⟩,⟨Z1168,Z4919,Z1168,Z1168⟩,⟨Z2042,Z5968,Z2042,Z2042⟩,⟨Z2969,(R (R Z6832 u94 94) u104 104),Z2969,Z2969⟩⟩,⟨⟨Z496,Z4040,(R (R Z7764 u98 98) u118 118),Z496⟩,⟨Z1377,Z5106,Z1377,Z1377⟩,⟨Z2327,(R Z6163 u118 118),Z2327,Z2327⟩,⟨(R Z3123 u108 108),Z6979,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z671,(R Z4354 u48 48),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6500 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7122 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨Z162,Z3593,(R (R Z7481 u108 108) u118 118),Z162⟩,⟨Z963,(R Z4714 u48 48),Z963,Z963⟩,⟨Z1925,Z5753,Z1925,Z1925⟩,⟨(R u22 Z2768 22),(R Z6711 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,(R (R Z7694 u94 94) u98 98),(R u79 Z343 79)⟩,⟨Z1268,Z4963,Z1268,Z1268⟩,⟨(R u106 Z2115 106),Z6016,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3005 106),(R Z6851 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4106 u48 48),(R Z7815 u118 118),(R u79 Z544 79)⟩,⟨Z1408,(R Z5168 u48 48),Z1408,Z1408⟩,⟨Z2358,Z6283,Z2358,Z2358⟩,⟨Z3182,(R (R Z6996 u98 98) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z708,Z4412,Z708,Z708⟩,⟨Z1791,Z5464,Z1791,Z1791⟩,⟨(R u49 Z2543 49),(R Z6547 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3365,(R Z7157 u104 104),Z3365,Z3365⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R (R Z7346 u94 94) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z741 15),(R Z4500 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1825,Z5529,Z1825,Z1825⟩,⟨(R u113 Z2624 113),(R Z6596 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R (R Z7625 u108 108) u118 118),(R u1 Z206 1)⟩,⟨Z1064,(R Z4809 u48 48),Z1064,Z1064⟩,⟨Z1948,(R Z5807 u48 48),Z1948,Z1948⟩,⟨Z2871,(R Z6774 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R (R Z7724 u94 94) u108 108),(R u1 Z411 1)⟩,⟨(R u18 Z1303 18),Z5023,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2199,Z6091,Z2199,Z2199⟩,⟨(R u127 Z3062 127),Z6893,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,Z4182,Z593,Z593⟩,⟨Z1490,(R (R Z5231 u48 48) u84 84),Z1490,Z1490⟩,⟨Z2389,Z6347,Z2389,Z2389⟩,⟨(R u63 Z3235 63),(R Z7036 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R (R Z7390 u108 108) u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4588,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5585,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2672,(R Z6643 u104 104),Z2672,Z2672⟩⟩,⟨⟨Z262,Z3724,(R (R Z7647 u98 98) u108 108),Z262⟩,⟨(R u22 Z1096 22),(R Z4879 u48 48),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2019,(R Z5863 u48 48),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R Z6816 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z465,(R Z3982 u84 84),(R (R Z7743 u98 98) u108 108),Z465⟩,⟨Z1341,(R Z5063 u84 84),Z1341,Z1341⟩,⟨(R (R Z2263 u42 42) u48 48),Z6135,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3099,Z6940,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4240 u48 48) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1518 22),(R Z5275 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6455 u98 98),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z7102 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R (R Z7442 u94 94) u118 118),(R u65 Z127 65)⟩,⟨Z917,Z4676,Z917,Z917⟩,⟨Z1906,Z5664,Z1906,Z1906⟩,⟨(R u49 Z2706 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3773,(R Z7679 u108 108),Z300⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4927 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2051 u48 48),(R Z5988 u94 94),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2989 u42 42),(R Z6836 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4054 u84 84),(R (R Z7777 u104 104) u108 108),(R u106 Z500 106)⟩,⟨(R Z1388 u95 95),Z5128,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2331,Z6236,Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R Z6984 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4374,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5307 u48 48) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7126 u94 94) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z166,Z3613,(R Z7571 u104 104),Z166⟩,⟨(R Z967 u84 84),Z4726,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1929,Z5759,Z1929,Z1929⟩,⟨Z2806,Z6716,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3832,(R (R Z7698 u94 94) u104 104),Z353⟩,⟨Z1285,Z4970,Z1285,Z1285⟩,⟨Z2122,Z6027,Z2122,Z2122⟩,⟨Z3009,(R Z6856 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z555 79),Z4120,(R (R Z7826 u104 104) u108 108),(R u79 Z555 79)⟩,⟨(R Z1415 u32 32),Z5182,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2372 u48 48),Z6291,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3196,(R Z7000 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R Z718 u94 94),Z4424,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1799,Z5479,Z1799,Z1799⟩,⟨(R u49 Z2547 49),(R Z6555 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R Z7172 u118 118),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3405,(R Z7305 u118 118),(R u1 Z7 1)⟩,⟨(R Z723 u94 94),(R Z4454 u48 48),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1813,(R Z5504 u48 48),Z1813,Z1813⟩,⟨(R u113 Z2569 113),(R Z6568 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z178,Z3637,(R (R Z7581 u94 94) u104 104),Z178⟩,⟨Z978,(R Z4747 u48 48),Z978,Z978⟩,⟨Z1934,Z5776,Z1934,Z1934⟩,⟨(R u127 Z2837 127),Z6735,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3849,(R (R Z7705 u94 94) u104 104),(R Z378 u24 24)⟩,⟨(R u18 Z1290 18),Z4983,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2181 106),Z6052,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3023 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z569,Z4138,(R Z7847 u108 108),Z569⟩,⟨(R u96 Z1427 96),Z5190,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2378,(R Z6311 u98 98),Z2378,Z2378⟩,⟨Z3201,(R Z7011 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R Z7352 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4512,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1830,Z5548,Z1830,Z1830⟩,⟨(R u113 Z2636 113),Z6608,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3689,(R Z7632 u118 118),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),Z4825,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5824 u48 48),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2884 u24 24),(R Z6783 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R Z7730 u94 94) u118 118),(R u65 Z434 65)⟩,⟨Z1311,Z5033,Z1311,Z1311⟩,⟨Z2231,Z6107,Z2231,Z2231⟩,⟨Z3080,(R Z6921 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z605,(R Z4200 u84 84),Z605,Z605⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5239 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2394,(R Z6412 u98 98),Z2394,Z2394⟩,⟨(R u63 Z3244 63),Z7065,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3515,(R Z7421 u118 118),(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z791 79),(R Z4608 u48 48),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R Z5621 u48 48),Z1871,Z1871⟩,⟨Z2684,(R Z6655 u108 108),Z2684,Z2684⟩⟩,⟨⟨Z282,Z3735,(R Z7655 u108 108),Z282⟩,⟨(R Z1153 u24 24),(R Z4900 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R Z5871 u48 48),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6824 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4014,(R (R Z7751 u98 98) u104 104),(R Z484 u42 42)⟩,⟨Z1364,(R Z5071 u84 84),Z1364,Z1364⟩,⟨Z2300,(R Z6144 u104 104),Z2300,Z2300⟩,⟨Z3112,(R Z6960 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),(R Z4250 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5282 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6468 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z7111 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R Z7454 u104 104),Z141⟩,⟨(R Z938 u17 17),Z4692,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1917,(R Z5683 u48 48),Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z6695 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R Z7687 u118 118),(R u15 Z320 15)⟩,⟨Z1236,(R (R Z4933 u48 48) u84 84),Z1236,Z1236⟩,⟨(R Z2104 u42 42),(R Z6003 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2995,(R (R Z6841 u98 98) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z506,Z4070,(R Z7794 u118 118),Z506⟩,⟨Z1394,(R Z5153 u48 48),Z1394,Z1394⟩,⟨Z2343,(R Z6256 u98 98),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6989 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4398,Z694,Z694⟩,⟨(R Z1737 u42 42),(R Z5312 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2535 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R (R Z7135 u98 98) u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3418,(R Z7336 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z731 15),Z4462,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,Z5512,Z1818,Z1818⟩,⟨(R u49 Z2598 49),Z6579,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3644,(R (R Z7586 u94 94) u118 118),(R Z188 u84 84)⟩,⟨(R u18 Z985 18),(R Z4770 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1938,(R Z5784 u48 48),Z1938,Z1938⟩,⟨(R u127 Z2847 127),(R Z6741 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,Z3860,(R (R (R Z7713 u94 94) u104 104) u108 108),Z390⟩,⟨Z1295,Z4994,Z1295,Z1295⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6064 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z581,Z4156,Z581,Z581⟩,⟨Z1436,(R (R Z5218 u48 48) u84 84),Z1436,Z1436⟩,⟨Z2382,(R Z6323 u104 104),Z2382,Z2382⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7018 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7368 u118 118),Z35⟩,⟨(R u79 Z753 79),Z4566,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,Z5558,Z1834,Z1834⟩,⟨Z2664,(R Z6624 u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3697,(R Z7639 u94 94),(R u65 Z233 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4848,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1978,(R Z5834 u48 48),Z1978,Z1978⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6791 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R (R Z7734 u98 98) u104 104),(R u65 Z446 65)⟩,⟨Z1330,(R Z5047 u48 48),Z1330,Z1330⟩,⟨(R Z2238 u108 108),Z6120,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,Z6929,Z3091,Z3091⟩⟩,⟨⟨(R Z614 u108 108),(R Z4208 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u22 Z1505 22),(R Z5246 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6424 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7077 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3534,(R Z7429 u108 108),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4620,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,Z5640,Z1894,Z1894⟩,⟨Z2694,(R Z6667 u118 118),Z2694,Z2694⟩⟩,⟨⟨Z291,Z3741,(R Z7667 u104 104),Z291⟩,⟨(R u88 Z1159 88),Z4909,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2036,Z5955,Z2036,Z2036⟩,⟨(R u113 Z2958 113),(R (R Z6829 u94 94) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4032,(R (R Z7760 u98 98) u108 108),(R u106 Z489 106)⟩,⟨Z1371,Z5100,Z1371,Z1371⟩,⟨Z2318,(R Z6152 u108 108),Z2318,Z2318⟩,⟨(R Z3120 u108 108),Z6974,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4332,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R (R Z5288 u48 48) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2518 49),Z6492,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7119 u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨Z159,Z3587,(R Z7471 u104 104),Z159⟩,⟨(R Z943 u17 17),Z4708,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1922,(R Z5704 u48 48),Z1922,Z1922⟩,⟨(R u22 Z2757 22),(R Z6703 u118 118),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R (R Z7691 u94 94) u98 98),(R u79 Z335 79)⟩,⟨Z1262,Z4952,Z1262,Z1262⟩,⟨(R u106 Z2110 106),(R Z6011 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,(R (R Z6846 u98 98) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),Z4088,(R Z7806 u118 118),(R u15 Z531 15)⟩,⟨Z1402,Z5157,Z1402,Z1402⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z6993 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R Z4406 u48 48),Z702,Z702⟩,⟨Z1787,Z5430,Z1787,Z1787⟩,⟨(R u113 Z2539 113),(R Z6536 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3357,(R Z7154 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z7342,(R u65 Z22 65)⟩,⟨(R u15 Z737 15),Z4478,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨(R u113 Z2621 113),Z6587,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3661,(R Z7596 u98 98),(R Z192 u84 84)⟩,⟨(R u22 Z1025 22),(R Z4782 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1942,Z5793,Z1942,Z1942⟩,⟨Z2855,Z6767,Z2855,Z2855⟩⟩,⟨⟨(R Z401 u104 104),Z3864,(R (R Z7717 u94 94) u104 104),(R Z401 u104 104)⟩,⟨(R u18 Z1299 18),Z5012,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2191,Z6079,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6883 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z587,(R Z4176 u48 48),Z587,Z587⟩,⟨Z1469,(R Z5225 u84 84),Z1469,Z1469⟩,⟨(R u106 Z2386 106),Z6335,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7029 u108 108) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3495,(R (R Z7381 u104 104) u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z760 15),(R Z4576 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1838,(R Z5581 u48 48),Z1838,Z1838⟩,⟨Z2668,(R Z6632 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z244,Z3706,(R Z7643 u98 98),Z244⟩,⟨(R u22 (R u18 Z1093 18) 22),Z4866,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2001,(R Z5857 u48 48),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z6809,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R Z7740 u98 98),(R u65 Z452 65)⟩,⟨(R Z1338 u82 82),Z5056,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2251,(R Z6128 u94 94),Z2251,Z2251⟩,⟨Z3095,(R Z6936 u98 98),Z3095,Z3095⟩⟩,⟨⟨Z618,(R Z4230 u84 84),Z618,Z618⟩,⟨(R u22 Z1509 22),(R (R Z5254 u48 48) u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6444 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7098,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R (R Z7439 u94 94) u108 108),(R u65 Z117 65)⟩,⟨(R u22 (R u18 Z876 18) 22),Z4640,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1900,(R Z5649 u48 48),Z1900,Z1900⟩,⟨(R Z2698 u84 84),(R Z6675 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z297 u86 86),Z3763,(R (R Z7671 u104 104) u118 118),(R Z297 u86 86)⟩,⟨Z1171,Z4920,Z1171,Z1171⟩,⟨Z2043,Z5980,Z2043,Z2043⟩,⟨Z2978,(R Z6833 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z497,Z4048,(R (R Z7766 u98 98) u118 118),Z497⟩,⟨Z1381,(R Z5111 u48 48),Z1381,Z1381⟩,⟨Z2328,(R Z6164 u118 118),Z2328,Z2328⟩,⟨Z3124,(R Z6980 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z678,(R Z4356 u48 48),Z678,Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5299 u48 48) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z163,Z3594,(R Z7484 u118 118),Z163⟩,⟨(R Z964 u84 84),(R Z4716 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1926,Z5755,Z1926,Z1926⟩,⟨(R u22 Z2769 22),(R Z6712 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R (R (R Z7695 u94 94) u98 98) u118 118),(R u79 Z344 79)⟩,⟨Z1274,Z4966,Z1274,Z1274⟩,⟨(R u106 Z2116 106),Z6019,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3006,Z6853,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z545 79),(R Z4108 u48 48),(R Z7820 u104 104),(R u79 Z545 79)⟩,⟨Z1409,Z5169,Z1409,Z1409⟩,⟨Z2368,Z6284,Z2368,Z2368⟩,⟨Z3188,(R Z6997 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z710,Z4418,Z710,Z710⟩,⟨Z1796,(R Z5469 u48 48),Z1796,Z1796⟩,⟨(R u49 Z2544 49),(R Z6548 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3368,(R (R Z7165 u108 108) u118 118),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R (R Z7348 u94 94) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z742 79),Z4502,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1826,Z5542,Z1826,Z1826⟩,⟨(R u113 Z2632 113),Z6599,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3682,(R Z7626 u108 108),(R u1 Z207 1)⟩,⟨Z1065,Z4813,Z1065,Z1065⟩,⟨Z1959,(R Z5811 u48 48),Z1959,Z1959⟩,⟨Z2880,Z6776,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R (R (R Z7725 u94 94) u108 108) u118 118),(R u1 Z414 1)⟩,⟨Z1304,(R Z5025 u48 48),Z1304,Z1304⟩,⟨Z2212,(R Z6095 u118 118),Z2212,Z2212⟩,⟨(R u127 Z3063 127),(R Z6894 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z594,Z4184,Z594,Z594⟩,⟨Z1491,(R Z5232 u84 84),Z1491,Z1491⟩,⟨Z2390,Z6348,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z7055,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3506,(R Z7395 u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4592,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5608,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2673,(R (R Z6647 u104 104) u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u22 Z263 22),Z3725,(R Z7648 u98 98),(R u22 Z263 22)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4890 u48 48),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5864 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z6817,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,Z3994,(R Z7744 u98 98),Z471⟩,⟨Z1343,(R Z5064 u84 84),Z1343,Z1343⟩,⟨(R (R Z2264 u42 42) u48 48),Z6136,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3101,(R Z6941 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),(R Z4242 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R Z5276 u84 84),Z1519,Z1519⟩,⟨(R Z2503 u108 108),(R Z6456 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7104,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7443 u94 94),(R u65 Z128 65)⟩,⟨Z922,(R Z4678 u48 48),Z922,Z922⟩,⟨Z1907,(R Z5668 u48 48),Z1907,Z1907⟩,⟨(R u49 Z2707 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3787,(R (R Z7680 u108 108) u118 118),(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),(R Z4928 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2052 u48 48),(R Z5991 u98 98),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2990 u42 42),(R (R Z6837 u94 94) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4056 u84 84),(R Z7779 u104 104),(R u106 Z501 106)⟩,⟨(R Z1389 u95 95),(R Z5134 u48 48),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2338,Z6244,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,Z4376,Z690,Z690⟩,⟨(R Z1733 u42 42),(R (R Z5308 u48 48) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2531 113),(R Z6519 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7127 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z167,Z3620,(R Z7576 u118 118),Z167⟩,⟨Z969,Z4728,Z969,Z969⟩,⟨Z1930,Z5760,Z1930,Z1930⟩,⟨(R u63 Z2814 63),Z6719,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3842,(R (R Z7700 u94 94) u108 108),Z366⟩,⟨Z1286,(R Z4975 u48 48),Z1286,Z1286⟩,⟨Z2135,Z6028,Z2135,Z2135⟩,⟨(R u106 Z3010 106),(R Z6858 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4122 u84 84),(R (R Z7828 u104 104) u118 118),(R u79 Z556 79)⟩,⟨(R u96 Z1421 96),(R Z5183 u48 48),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2373 u42 42),Z6292,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3197,Z7001,Z3197,Z3197⟩⟩,⟨⟨Z719,Z4432,Z719,Z719⟩,⟨Z1800,(R Z5484 u48 48),Z1800,Z1800⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6559 u98 98),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3395,Z7295,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40024 ok40024)
