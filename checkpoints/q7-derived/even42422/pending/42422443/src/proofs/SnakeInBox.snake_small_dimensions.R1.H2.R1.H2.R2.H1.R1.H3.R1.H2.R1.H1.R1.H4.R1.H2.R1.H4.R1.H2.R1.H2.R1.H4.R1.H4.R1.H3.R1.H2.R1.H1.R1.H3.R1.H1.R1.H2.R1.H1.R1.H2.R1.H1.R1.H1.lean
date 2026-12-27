import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35539 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522871) (lf 909835981346619440) (lf 155653)) (node (lf 303139) (lf 774704905868115996) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 882810540257738772) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 846774590507466764) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454791) (lf 3244397) (lf 8560199078488010473528) (lf 92918464454791)) (node (lf 1400875) (lf 1134999473396580392) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 122608700719172) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 891794094777827348) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 426019) (lf 1098993765584699474) (lf 3422724115)) (node (lf 62125695688721) (lf 589876) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101255893) (lf 747672307484622856) (lf 15101255893) (lf 15101255893)) (node (lf 68727329235005) (lf 882798990016725028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85232590957988797898440714) (lf 7895990169053459496976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524279136297) (lf 1135039055815114824) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 891787500258377736) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 1044926379994775590) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3293511) (lf 134148204101680) (lf 1597587)) (node (lf 56628540203047) (lf 10469965852) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 127556167467044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389500973) (lf 1098981670956531724) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 3424633) (lf 8560172059089269456956) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 7896026213243641315372) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102157552558725185994768402) (lf 115455097012306) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908754148) (lf 7231952420594004721684) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 46730922074131) (lf 14362632278) (lf 46730922074131) (lf 46730922074131)) (node (lf 1089973376620322978) (lf 116560447045686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 747672311108517896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 846774590507466788) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 954842291477479440) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 105012487553032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 765693303332175884) (lf 7852564517) (lf 7852564517)) (node (lf 3244315) (lf 801734195516145706) (lf 3244315) (lf 3244315)))) (node (node (node (lf 107762072748165) (lf 3277139) (lf 8560181060790966075442) (lf 107762072748165)) (node (lf 8486322024707295297670) (lf 6862963506918730334248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477237857281671176) (lf 105015306240048) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911055) (lf 1098989367538040844) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 3408255) (lf 891820485607211076) (lf 1140973579)) (node (lf 59926672416781) (lf 927836089292013612) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995624981) (lf 1099005865245966440) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 8560172037099036901396) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 774698303697911824) (lf 116558232961156) (lf 116558232961156)) (node (lf 64325524332597) (lf 15033172040) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369941) (lf 1044909887320358920) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 1098979471933243428) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 954857684640038936) (lf 270363) (lf 270363)) (node (lf 33539064504365) (lf 1098983321566609416) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257863) (lf 97859890610188) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 93465736871978) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 846777891189915704) (lf 13355901063)) (node (lf 57728185999397) (lf 102265856147496) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628107) (lf 105015306715186) (lf 7315628107) (lf 7315628107)) (node (lf 140753663541480) (lf 891794094777729044) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 774711505823563816) (lf 909835983628353606) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 11677532206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416773) (lf 74774038544392) (lf 16443416773) (lf 16443416773)) (node (lf 8255135803) (lf 1098959680724238356) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 6346436645261274316816) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 119861129461846) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 828737105475076104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 108858899480612) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 14362001432) (lf 1826971) (lf 1826971)) (node (lf 138551150198940) (lf 115455096930316) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500509225) (lf 93461709930508) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506479) (lf 1044936275599491120) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1098987168514752560) (lf 1138821)) (node (lf 1368227) (lf 981870486713958428) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1044940126843371540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250155) (lf 1098976173398310924) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 3408241) (lf 945857084065988664) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 783720901215895596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16175079631) (lf 945864779774967878) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867109) (lf 1044916484390125588) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 4832264227) (lf 127550597431388) (lf 5570453523)) (node (lf 62125695639569) (lf 14630469684) (lf 62125695639569) (lf 62125695639569)) (node (lf 1835220) (lf 828737101985251336) (lf 1835220) (lf 1835220)) (node (lf 114852675792889672658288700) (lf 97859890708516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 954842291477315600) (lf 14698127515) (lf 14698127515)) (node (lf 66524279119897) (lf 1080980466855444564) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 909801898767892488) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 8560172046994641551398) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 8560118010396182773810) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 8265096193911231774748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 134153237332004) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211047) (lf 1044942872669356044) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3539321) (lf 9002902924058358759484) (lf 15944059559947)) (node (lf 26941055131661) (lf 113261241024556) (lf 26941055131661) (lf 26941055131661)) (node (lf 133605092925651) (lf 115455969452114) (lf 133605092925651) (lf 133605092925651)) (node (lf 138554908639444) (lf 828743702544842772) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 29138736029701) (lf 15033720928) (lf 29138736029701) (lf 29138736029701)) (node (lf 33538930286643) (lf 138550679928886) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 7231889363602151653384) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 97862709297188) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 774704900767711256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 860285394489851912) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547845) (lf 846758097832804364) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 93465736511530) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 909824988512075826) (lf 4764803079)) (node (lf 22542605918217) (lf 8043555127638289121320) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107521035) (lf 111063492804656) (lf 6107521035) (lf 6107521035)) (node (lf 1974385) (lf 1098993765584617484) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 89619861536784) (lf 909834884116725828) (lf 5301723147)) (node (lf 59927477723149) (lf 9298122878036193493036) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 74769206706184) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393785) (lf 8560181044298291658772) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910035) (lf 9663873040) (lf 1677910035) (lf 1677910035)) (node (lf 33538661720085) (lf 116562057658446) (lf 33538661720085) (lf 33538661720085)) (node (lf 794719) (lf 7231925392399170682888) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 103361341259812) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 1135001672419213336) (lf 221199) (lf 221199)) (node (lf 68723570860077) (lf 6375637004) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 108856349065228) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 828760191729549360) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 7305793459875714990136) (lf 13745036271623)) (node (lf 57727649128457) (lf 117659019165736) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241689613) (lf 105015709368376) (lf 6241689613) (lf 6241689613)) (node (lf 7852679219) (lf 1044916484390027284) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175837705) (lf 11274838056) (lf 1044943972449714246) (lf 26939175837705)) (node (lf 131403384971431) (lf 119858445107246) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098995421161226388) (lf 6272559592575707807752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 765703198936973348) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 8855193839290336739344) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 100617327796375) (lf 138552827412566) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 846751502910849032) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 1044946171204288548) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 983064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516155) (lf 14966030348) (lf 516155) (lf 516155)) (node (lf 132506789404841) (lf 1098971775351734284) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 909830483788398640) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1098989367538040880) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 100066027552796) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125357547602052) (lf 12818186276) (lf 125357547602052) (lf 125357547602052)) (node (lf 8389501035) (lf 945857082320945164) (lf 8389501035) (lf 8389501035))) (node (node (lf 1138699) (lf 3506545) (lf 1098979471933538360) (lf 1138699)) (node (lf 102815948431499) (lf 94562832252972) (lf 102815948431499) (lf 102815948431499)) (node (lf 16107962574) (lf 108858899480639) (lf 16107962574) (lf 16107962574)) (node (lf 68727329169461) (lf 6936777493816350752788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 16912449588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357895706) (lf 909801896485879816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 108856349163556) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 113259361976336) (lf 14698111115) (lf 14698111115)) (node (lf 1515702) (lf 1080983765390327898) (lf 1515702) (lf 1515702)) (node (lf 7315726437) (lf 9002956938666584981512) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 909818390368567334) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 8560136024794692288562) (lf 2483134469)) (node (lf 100616656707719) (lf 981870488727535644) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 860288695306485802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 108857825738764) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957189) (lf 3391869) (lf 1044938474623041596) (lf 1140957189)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 7248511039) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 846758099980615700) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371656237074) (lf 16107044931) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538661834789) (lf 123157785346106) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869853) (lf 801715503818473480) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 846777889042399268) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 92362466721816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 945830694914506760) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986815079) (lf 945837291111350284) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 8560118005998136262698) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 1044932977064902706) (lf 79187223900077411688054791)) (node (lf 57727649128487) (lf 95668786282536) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 12818677808) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 70926084153393) (lf 127550597431308) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731956875) (lf 10939924496) (lf 9002956971651933814852) (lf 9731956875)) (node (lf 12617883818) (lf 9298167914032467279916) (lf 12617883818) (lf 12617883818)) (node (lf 12544308438262509879316) (lf 828737101985054728) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 909808494763917332) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838659591) (lf 1134986279256260624) (lf 5838659591) (lf 5838659591)) (node (lf 93091568025198314593337380) (lf 131955220676686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843423) (lf 801715507710803976) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 945863679390810148) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 131948911951896) (lf 1319067) (lf 1319067)) (node (lf 68723570810909) (lf 105015306240012) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 127550328438796) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 97863783039024) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852209157) (lf 3228003) (lf 8560172056890246201400) (lf 40133852209157)) (node (lf 128105521160359) (lf 11275272232) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495254456089477132) (lf 909834889686761540) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16577896691) (lf 8560036929110215540756) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244966473436872716) (lf 11543273516) (lf 945866979670638666) (lf 10035244966473436872716)) (node (lf 1071961176664260750) (lf 138550143057966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 6936642379230459625480) (lf 14430134471) (lf 14430134471)) (node (lf 16846250171) (lf 882796790993436708) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 774698305577123856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9076653869361651925158) (lf 138553095848026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 7453367386077380771848) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 127550328897572) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 1135039055815114776) (lf 6509830173) (lf 6509830173)) (node (lf 1564855) (lf 7248535564) (lf 1564855) (lf 1564855)) (node (lf 1080992019110461608) (lf 107756703318028) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391797) (lf 1098981670956531760) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 7248511024) (lf 1204363)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 111063492804644) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389533805) (lf 1098979471933243404) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033385995) (lf 3309941) (lf 7305793462074738245692) (lf 5033385995)) (node (lf 129205167055019) (lf 1135001672419278892) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429406352) (lf 111057050501194) (lf 131956429406352) (lf 131956429406352)) (node (lf 112434676557187076642734132) (lf 8560090972305744085012) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161240211) (lf 1597512) (lf 14161240211) (lf 14161240211)) (node (lf 92487031319405306755432466) (lf 1080980466318344244) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1126021967331868874) (lf 1098953083654012936) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 127550328537124) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15944730714125) (lf 123154966773776) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 74773166129160) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1044909887589253128) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 91266713616422) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 8560172053591711318066) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1080949680529866780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 105014769713194) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 945866977925742604) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946263557) (lf 3506557) (lf 9003056046445689634876) (lf 1946263557)) (node (lf 26941055082509) (lf 1008900880974020652) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929206034056095482002) (lf 134153237332060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 7305793440084505690132) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412517) (lf 13825065032) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555767837) (lf 891787497708060680) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 945857082320945188) (lf 2056439) (lf 2056439))) (node (node (lf 87971467575444) (lf 94561490010136) (lf 87971467575444) (lf 87971467575444)) (node (lf 9224227824150620029082) (lf 122604674056200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 1098959680723648524) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 882798991627550762) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 9003056040948131495986) (lf 13355786375)) (node (lf 31339370061861) (lf 927833887449972776) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 909832140035276850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209264) (lf 801722100888141844) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 11745222795) (lf 1597464) (lf 1044942872938086468) (lf 11745222795)) (node (lf 61026184060971) (lf 11677368366) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916693) (lf 909801896485683208) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 8560235087493820203028) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 85771570872336) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 123159530176596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 7305739390291907379208) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 1098986069003108388) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 12482723864) (lf 1826977) (lf 1826977)) (node (lf 139100906021021) (lf 108864469516300) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500738633) (lf 91265639432204) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309867) (lf 891813885987192880) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 3424615) (lf 8560181064089500958776) (lf 40134926082057)) (node (lf 127555698237606) (lf 9298113868637915480104) (lf 127555698237606) (lf 127555698237606)) (node (lf 12322920488879339913230) (lf 1044942878508122180) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 801722100888240148) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715081) (lf 94568939716652) (lf 1044946171472969802) (lf 10805715081)) (node (lf 26941189365777) (lf 12214255668) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430036119) (lf 666607517815701512) (lf 14430036119) (lf 14430036119)) (node (lf 68727732084845) (lf 91266713174052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 774698308798349328) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 16107110512) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 882780301003620360) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1099005860212703268) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 94568469331996) (lf 10805813393) (lf 10805813393)) (node (lf 614467) (lf 105013292859412) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 6174408716) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 107758314094640) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 108857825738800) (lf 155655)) (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 891817739512496148) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 97862709297164) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454789) (lf 3211631) (lf 909828287046959160) (lf 92918464454789)) (node (lf 32438747504683) (lf 783720896652492844) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165199) (lf 1098986074036666436) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056519836713138) (lf 909808493555744788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 1335348) (lf 1044950569519480914) (lf 5570207763)) (node (lf 26941055115281) (lf 13825065012) (lf 26941055115281) (lf 26941055115281)) (node (lf 15034138836) (lf 765686706262540296) (lf 15034138836) (lf 15034138836)) (node (lf 68726792364093) (lf 891806189405683748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 819734300642934800) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136281) (lf 138546787582024) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 9002902895471056437256) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 91266713255974) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 6936804531906789441586) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 138548935098396) (lf 56628003266567) (lf 56628003266567)) (node (lf 98531217821732469624815622) (lf 7248273444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630630956) (lf 891820483057057804) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3449251) (lf 882808888305942588) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 9297978762848117375020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 1044950575089516626) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754132) (lf 7305739396888977145876) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 29139004465171) (lf 14362894422) (lf 29139004465171) (lf 29139004465171)) (node (lf 1089971177395601554) (lf 123157516910646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555817045) (lf 8560036922513145774088) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 882803388063301668) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 8265123208911926280208) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 122604673597448) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 81367081844748) (lf 6778560549) (lf 6778560549)) (node (lf 3277083) (lf 828755793683021866) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3293523) (lf 891810590002561074) (lf 1105927)) (node (lf 1384489) (lf 94569274638376) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 105015708942384) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 115454895603724) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3441023) (lf 9002902928456405270596) (lf 3154255887)) (node (lf 33538124849165) (lf 9298086849239174463532) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 134153237332076) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 882786898073387028) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 783705503086870544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339638464533) (lf 16107044936) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820701) (lf 74774038839304) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 882808885621522468) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 963864884028997656) (lf 270359) (lf 270359)) (node (lf 33539064504349) (lf 105013292728332) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 101158828146700) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 1044928579286925354) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 8560136028093227171896) (lf 13356032135)) (node (lf 57727112224777) (lf 11274879016) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241738765) (lf 1098983324385181746) (lf 6241738765) (lf 6241738765)) (node (lf 1990771) (lf 909808493555646484) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 774711499381112872) (lf 1044943972181180486) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 113261375242286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 1098953083653816328) (lf 14295802005) (lf 14295802005)) (node (lf 16980599027) (lf 1044916484659019796) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 756683905725431824) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088922144) (lf 9002839845076273135624) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3195139) (lf 1098987168514752548) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 14630469656) (lf 1237135) (lf 1237135)) (node (lf 1135011022429847708) (lf 6174531596) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 108807751488355205487820840) (lf 882798990016725004) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178801) (lf 101162317971504) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 945866977925742640) (lf 1204357)) (node (lf 1400995) (lf 1008892084880834588) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 105013293449236) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772246187) (lf 846777889042399244) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368171745412) (lf 3441009) (lf 9002956965054864048184) (lf 92368171745412)) (node (lf 102816082665643) (lf 9297942734051098345516) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101190289) (lf 108864469696582) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867093) (lf 81371108605972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 116553870114851) (lf 1099005860212703324) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 15033172020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 846751500763168776) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 101158828245028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 100065222246416) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 8855446081551400173658) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 9002920909869565952008) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 882796793678037030) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 828760195219259442) (lf 2483101701)) (node (lf 100617059377319) (lf 8855392004271011168284) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 860288695038050342) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 107759387836428) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957195) (lf 3187075) (lf 909830484996472892) (lf 1140957195)) (node (lf 59926672416811) (lf 116559775957036) (lf 59926672416811) (lf 59926672416811)) (node (lf 118211795902611) (lf 1098993770618060882) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 9002839851673342902292) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 1080963974181027894) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241869909) (lf 765686709618032648) (lf 6241869909) (lf 6241869909)) (node (lf 974959) (lf 1044932977064558628) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 10469212184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 882810539452432392) (lf 138001394393259) (lf 138001394393259)) (node (lf 134155989721284) (lf 882786895388639244) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473693) (lf 1098971775351783466) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 9002920932959310135346) (lf 2617368583)) (node (lf 57727112241189) (lf 8264916056523206393896) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 115461539381296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 127550328897548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239495) (lf 107212047581200) (lf 9002920942854914785348) (lf 3154239495)) (node (lf 12617883818) (lf 8265123224305089069100) (lf 12617883818) (lf 12617883818)) (node (lf 51132995510293) (lf 747672307484426248) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 891794097328144404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 927820693310210064) (lf 1677910023) (lf 1677910023)) (node (lf 64325524299813) (lf 117661569302606) (lf 64325524299813) (lf 64325524299813)) (node (lf 778331) (lf 7305712368694143107080) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 1098981670956531748) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 11677319192) (lf 188431) (lf 188431)) (node (lf 68723570860061) (lf 105014769303564) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 111055640756236) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 882803388063301680) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 7453367412465659838520) (lf 22541666164743)) (node (lf 57728185999369) (lf 119858042454056) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315431437) (lf 891820483057057855) (lf 7315431437) (lf 7315431437)) (node (lf 7986896947) (lf 81371108507668) (lf 7986896947) (lf 7986896947))) (node (node (lf 82208726765350394861289480) (lf 13087604776) (lf 9003056051943247773766) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 123156980039726) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 666607514862911496) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 91262686642212) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 774698304234946576) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135801968418983) (lf 123159932829786) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 8560136001704948105224) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 111057922768932) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 16912449560) (lf 1318945) (lf 1318945)) (node (lf 516151) (lf 127556167467020) (lf 516151) (lf 516151)) (node (lf 132506789388457) (lf 97859890708492) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162419) (lf 103360267518000) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 115454895603760) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 102265050841116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 105015306240036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478765) (lf 101161244229644) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3539313) (lf 1044936275868319800) (lf 2885787659)) (node (lf 129205167038635) (lf 954857684640104492) (lf 129205167038635) (lf 129205167038635)) (node (lf 15034073232) (lf 108864469827654) (lf 15034073232) (lf 15034073232)) (node (lf 112434676557187077582258228) (lf 7231925398996240449556) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013723795) (lf 589859) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 116553870278708) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 74772964999176) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 111055640854564) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698373275) (lf 116557896908816) (lf 14698373275) (lf 14698373275)) (node (lf 12416630952) (lf 12818571312) (lf 12416630952) (lf 12416630952)) (node (lf 7852597349) (lf 1044909887320719368) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 8560199068592405823526) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 9002857882564526833714) (lf 4630618117)) (node (lf 127005875314855) (lf 9298140883638609985564) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 882810541734133802) (lf 57729259987013) (lf 57729259987013)) (node (lf 110620845065368920025317422) (lf 1044943972181000204) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740957921293) (lf 3416479) (lf 103361341521980) (lf 24740957921293)) (node (lf 59927477723179) (lf 131952938975276) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056162730178) (lf 12818677852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 8560136008302017871892) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 16107724912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 131953878499386) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605853) (lf 828737101985349640) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 882806686598234148) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 11274616856) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260044443) (lf 74772965220360) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 81370034634764) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 828755797172748330) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 97863783383090) (lf 9597689991)) (node (lf 31338833174537) (lf 819747494782468136) (lf 31338833174537) (lf 31338833174537)) (node (lf 981897982089117834) (lf 134153237332016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 1099005860212703244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 13087408144) (lf 1044942872669552708) (lf 9731956871)) (node (lf 1540269) (lf 1080958476622889004) (lf 1540269) (lf 1540269)) (node (lf 12544308438262509764628) (lf 846751500762972168) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872496543863466164280) (lf 909808495837659156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838921751) (lf 6198808649475800924176) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 13825409102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827035) (lf 9002812823478508863496) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 107758314094628) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 138546787024920) (lf 1319063) (lf 1319063)) (node (lf 68723570745373) (lf 107764957872140) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642343) (lf 7248052236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 1098976173398310960) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3260771) (lf 882806689282687032) (lf 22541666230281)) (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 945863686705791044) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 765693303735009300) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035244966473436872712) (lf 13087637548) (lf 1044946171204436042) (lf 10035244966473436872712)) (node (lf 1071961176664227982) (lf 8265069182209072152622) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 7231790284410349322248) (lf 16577650899) (lf 16577650899)) (node (lf 16846119099) (lf 909818389160312868) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 7895981161854204739600) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 7748515291257270468616) (lf 1925349) (lf 1925349)) (node (lf 3408135) (lf 7248511012) (lf 3408135) (lf 3408135))) (node (node (lf 2214797329) (lf 92369446043676) (lf 2214797329) (lf 2214797329)) (node (lf 1564847) (lf 14966161420) (lf 1564847) (lf 1564847)) (node (lf 128108541542568) (lf 108856349163532) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424565) (lf 891820483057057840) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 134148203970608) (lf 1335435)) (node (lf 30239724216359) (lf 117658213859356) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435608825863) (lf 115461539381284) (lf 43435608825863) (lf 43435608825863)) (node (lf 68727060930605) (lf 103360267517964) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3252619) (lf 7453367414664683094076) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 100067101294636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16107962512) (lf 111063493083210) (lf 16107962512) (lf 16107962512)) (node (lf 139104664576213) (lf 801722104780570644) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (node (lf 102816619585683) (lf 1008926169741606964) (lf 102816619585683) (lf 102816619585683)) (node (lf 999919527894007962) (lf 747672308155727880) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140754468946108) (lf 7248150564) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 33537051025429) (lf 131951059927056) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064487979) (lf 666607515869544456) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 9003056017858387312648) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 1044926380263669798) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 882803390747803698) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 6420241649148895789096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1477237857281687620) (lf 1044940128319766570) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16175194287) (lf 111056849027084) (lf 16175194287) (lf 16175194287))) (node (node (lf 3020136461) (lf 3539325) (lf 1098981670956924988) (lf 3020136461)) (node (lf 59926672416805) (lf 1080958476085690412) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 134148203995228) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 7453367392674450538516) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987412501) (lf 14227767368) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389402717) (lf 909801896485978120) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 101161244229668) (lf 2056431) (lf 2056431))) (node (node (lf 103364831715482) (lf 11543085080) (lf 103364831715482) (lf 103364831715482)) (node (lf 9224227824150619963546) (lf 1044940126038065160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118569510) (lf 91262015537164) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178789) (lf 882798992701292586) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 1098976173398786098) (lf 11208351879)) (node (lf 26940786647049) (lf 963862685005807656) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241738821) (lf 945860937054306354) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132188991536) (lf 828743699055018004) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11745222791) (lf 10940022812) (lf 9003056050843736145988) (lf 11745222791)) (node (lf 25841409253391) (lf 954858784151732270) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 945830694041518088) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615723) (lf 9002956945263654748180) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 702640711539064848) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 131955623329876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922204) (lf 7748461248061741924360) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17248952545) (lf 909835981346619428) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 589848) (lf 1269911) (lf 1269911)) (node (lf 139100905906333) (lf 108858027065356) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642313) (lf 1044926379994693644) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 909828284765110320) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 891813888537444408) (lf 79790579942186610048679940)) (node (lf 127554691580040) (lf 8855446054063609479208) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893198023) (lf 107759387836479) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 828743699055116308) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 107213927415852) (lf 1098989367538319434) (lf 87970662170760)) (node (lf 62125695688749) (lf 100060390408244) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650839) (lf 8559955857719852957704) (lf 16577650839) (lf 16577650839)) (node (lf 70926889558125) (lf 93461709930532) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 9297933711458680799248) (lf 6107144219) (lf 6107144219)) (node (lf 31339772813337) (lf 138554572243056) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 9002893888271801679880) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 134148204101668) (lf 3293449) (lf 3293449))) (node (node (lf 15100813469) (lf 774704902646890524) (lf 15100813469) (lf 15100813469)) (node (lf 680003) (lf 860280997248581652) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 127550328537100) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 1044942872669356080) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1044943972181000240) (lf 77978150488493595035746308)) (node (lf 352291) (lf 10469408796) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 909832138022010900) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1044932977064558604) (lf 16040943787) (lf 16040943787))) (node (node (lf 756683911430455428) (lf 3285391) (lf 9002920936257845018680) (lf 756683911430455428)) (node (lf 58827831894059) (lf 95669054717996) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 909835989198389318) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 945837291111579668) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 548916) (lf 9003056058540317540434) (lf 3422773267)) (node (lf 62125695672361) (lf 14227767348) (lf 62125695672361) (lf 62125695672361)) (node (lf 1753300) (lf 74770012209160) (lf 1753300) (lf 1753300)) (node (lf 114852675792889672658419804) (lf 1044928579017981988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 9664102416) (lf 10537361547) (lf 10537361547)) (node (lf 31339638497305) (lf 1080977168320561230) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925315) (lf 909801897694150664) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 8560118003799113007142) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3375433) (lf 7231952437086679138354) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 954848888547246108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 12818677796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 909834881834975244) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3473785) (lf 9002893916859104002108) (lf 13624500363)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 1044950569250971730) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 134706416615636) (lf 828743701471100948) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 29139004497941) (lf 14631067738) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089973376418857106) (lf 131953610063926) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321755) (lf 747672312182259720) (lf 6510321755) (lf 6510321755)) (node (lf 1056879) (lf 891810587452260388) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 9298140877041540218896) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648923) (lf 860280996443275272) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443580645) (lf 801722100888010764) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 846770192460939306) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 9002902918560800620594) (lf 1006706695)) (node (lf 26940786663461) (lf 774711499716657192) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107553867) (lf 107764957872176) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 1044950569250865164) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3473791) (lf 909834883042984004) (lf 5301739535)) (node (lf 59927477723173) (lf 954857687056285740) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 134148204101727) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 9002893894868871446548) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 116558702747780) (lf 79168327057424) (lf 116558702747780) (lf 116558702747780)) (node (lf 64325255864357) (lf 983112) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718556701) (lf 1098953083654111240) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 103360267517988) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 1080958476085461016) (lf 270351) (lf 270351)) (node (lf 68723570860085) (lf 81370235961356) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 103358119837708) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9003056036550084984874) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 846777892263657528) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 113260972589096) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315480589) (lf 882810542673657912) (lf 7315480589) (lf 7315480589)) (node (lf 8255348851) (lf 945837291111481364) (lf 8255348851) (lf 8255348851))) (node (node (lf 26939175854093) (lf 11274616867) (lf 108858899660870) (lf 26939175854093)) (node (lf 91277957943849737030778894) (lf 116559910174766) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416725) (lf 666607514057605128) (lf 16443416725) (lf 16443416725)) (node (lf 16980599019) (lf 9003056024455457079316) (lf 16980599019) (lf 16980599019))) (node (node (lf 31338296188937) (lf 92368640737296) (lf 31338296188937) (lf 31338296188937)) (node (lf 135802102669479) (lf 131955757547606) (lf 135802102669479) (lf 135802102669479)) (node (lf 2105569) (lf 7231970428395444469768) (lf 2105569) (lf 2105569)) (node (lf 3219847) (lf 945866977925742628) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 15033171992) (lf 1564815) (lf 1564815)) (node (lf 138551150084252) (lf 12818546700) (lf 138551150084252) (lf 138551150084252)) (node (lf 108807456308923179341512744) (lf 891806189405683724) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211569) (lf 1098979471933243440) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 111056849027120) (lf 1335429)) (node (lf 1466531) (lf 1080949679992504348) (lf 1466531) (lf 1466531)) (node (lf 125358554259650) (lf 81371108990996) (lf 125358554259650) (lf 125358554259650)) (node (lf 1126030764498567338) (lf 882806686598234124) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 92368641532038) (lf 3457393) (lf 1044936275599786040) (lf 92368641532038)) (node (lf 96218878664843) (lf 819749693805723692) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174932113) (lf 108858027245638) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867061) (lf 1098959680723877908) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403094675) (lf 12215148598) (lf 134148204101724) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 16107044916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133398278219) (lf 882780298319003656) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 103358119936036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111123) (lf 102264245534736) (lf 14698111123) (lf 14698111123)) (node (lf 12416630952) (lf 1008926171352268890) (lf 12416630952) (lf 12416630952)) (node (lf 8929278100447367282850) (lf 945830694713180168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 9002893904764476096550) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3539273) (lf 9002839868166017318962) (lf 4630585349)) (node (lf 96218610196615) (lf 8265123215508996046876) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177349128326) (lf 105014769352746) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 1098986069003108364) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263563) (lf 3219847) (lf 909830486070214716) (lf 1946263563)) (node (lf 33538124898341) (lf 117659287601196) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361361107) (lf 127556167467100) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 7231970434992514236436) (lf 8121147507) (lf 8121147507))) (node (node (lf 46732801187861) (lf 16107044899) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 12482838586) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605909) (lf 765686710691774472) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 97863783039012) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 85766739034136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 891817738707189768) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 891794094777597964) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 801734198334734378) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 945853784457363506) (lf 4764852231)) (node (lf 31339370061863) (lf 774711502937882664) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314800843) (lf 12818546736) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 7248510988) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723143) (lf 756694357259911184) (lf 945863680062013508) (lf 5301723143)) (node (lf 12617883818) (lf 981879284820557868) (lf 12617883818) (lf 12617883818)) (node (lf 64327672045589) (lf 765686706262343688) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515496) (lf 9002902902068126203924) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691192343) (lf 954842291477086224) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299797) (lf 119860592590926) (lf 64325524299797) (lf 64325524299797)) (node (lf 778327) (lf 801715506637062152) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 891820483057057828) (lf 8658067569) (lf 8658067569))) (node (node (lf 516111) (lf 426008) (lf 516111) (lf 516111)) (node (lf 33538661785629) (lf 4228251660) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 115454224138252) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 97862709297200) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 7748515317645549535288) (lf 40133852209159)) (node (lf 89464347826477860678582280) (lf 123156577386536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7315628045) (lf 891820491177246788) (lf 7315628045) (lf 7315628045)) (node (lf 8255332403) (lf 1098959680723779604) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035172900632860393480) (lf 11543085091) (lf 1098987168515063878) (lf 10035172900632860393480)) (node (lf 855780147877691534) (lf 131953073193006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 6567707497755597504520) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 828753594659684388) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 6715389541134645952528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 131956025983066) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 846751503984590856) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 1098989367538040868) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 116553870278680) (lf 2214830105) (lf 2214830105)) (node (lf 516143) (lf 127550328922124) (lf 516143) (lf 516143)) (node (lf 131957033582820) (lf 101158828245004) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309875) (lf 1044938474622779440) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 115455969345584) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 10469572636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 107764957872164) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 1044936275599491084) (lf 7315742765) (lf 7315742765))) (node (node (lf 5033271307) (lf 3178869) (lf 9003056044246666379320) (lf 5033271307)) (node (lf 129204227498123) (lf 1008900880973856812) (lf 129204227498123) (lf 129204227498123)) (node (lf 16107815056) (lf 108858899685446) (lf 16107815056) (lf 16107815056)) (node (lf 112434528969722038816768052) (lf 7305712375291212873748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 1335368) (lf 14161207443) (lf 14161207443)) (node (lf 32439284441139) (lf 131948912115764) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855771) (lf 1044909887320260616) (lf 138003407855771) (lf 138003407855771)) (node (lf 140754468946164) (lf 115454224236580) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 8043618171440365453450) (lf 117657408552976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416630952) (lf 107764958093380) (lf 12416630952) (lf 12416630952)) (node (lf 7047258181) (lf 74774039199752) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 9002920926362240368678) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 7305793456577180106802) (lf 2483200005)) (node (lf 100617059360903) (lf 8855446047466539712540) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 891817740988891178) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 108858899480588) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 3441021) (lf 1098981670956793916) (lf 1946296333)) (node (lf 59926403964941) (lf 11543707692) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 7248535644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 846758101054357524) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840616371454885892) (lf 1335416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 12483231802) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510321749) (lf 846751500763267080) (lf 6510321749) (lf 6510321749)) (node (lf 2105567) (lf 891813885987192868) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638229) (lf 954855485616750616) (lf 103914654638229) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 105012488011784) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 1044916484389896204) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 846770195682263082) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 1098976173398655026) (lf 10134560903)) (node (lf 57728185999399) (lf 11274715176) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 882810542271004722) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488510992432) (lf 134148204101644) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745239183) (lf 107213926793240) (lf 107759388033092) (lf 11745239183)) (node (lf 1433647) (lf 9298239971626505338924) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 882780298318807048) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259417144) (lf 9002920916466635718676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 6420169578360718196752) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025198314593222676) (lf 138552290541646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827031) (lf 6936804508817045258248) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 1044942872669356068) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 12214255640) (lf 1319055) (lf 1319055)) (node (lf 103916399599773) (lf 107758515421196) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500755017) (lf 134148203511820) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195179) (lf 846777889042399280) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 9002893914660080746552) (lf 40133852274697)) (node (lf 128105521160329) (lf 954855485617012776) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322920488879339946054) (lf 107758515617860) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16443662547) (lf 8560054943508725055508) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244966473436856328) (lf 927848737165393964) (lf 111057922916426) (lf 10035244966473436856328)) (node (lf 8781505959233624260750) (lf 927837188803641390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134423) (lf 7305577260705321746440) (lf 14430134423) (lf 14430134423)) (node (lf 9298289549712696230074) (lf 91265639432228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 8043555114444149587984) (lf 1946378259) (lf 1946378259)) (node (lf 9076653869361651826838) (lf 15033368672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 882780299929878536) (lf 1990885) (lf 1990885)) (node (lf 3457287) (lf 134148203970596) (lf 3457287) (lf 3457287))) (node (node (lf 6509830169) (lf 8264898035527627112476) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 134153237331980) (lf 565315) (lf 565315)) (node (lf 131957033582760) (lf 111055640854540) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506485) (lf 909834881834975280) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 127550597431344) (lf 1597579)) (node (lf 56627600613383) (lf 123155772080156) (lf 56627600613383) (lf 56627600613383)) (node (lf 47833655336967) (lf 12818546724) (lf 47833655336967) (lf 47833655336967)) (node (lf 7584194605) (lf 1044938474622779404) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 3375481) (lf 7748515319844572790844) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 819749695013699628) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 111057922941002) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 9002812830075578630164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 1135039055815114804) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331868826) (lf 6789149491433807593480) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000128700) (lf 134148203610148) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 18143888187405) (lf 9664659472) (lf 18143888187405) (lf 18143888187405)) (node (lf 94902964506261946789871642) (lf 860268901815189512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 1098953083654602760) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 9003056034351061729318) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 9002893911361545863218) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 774711498374479912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477220814650114056) (lf 105014769844266) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943823) (lf 1044946171204288524) (lf 16040943823) (lf 16040943823))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 7453376426261984362564) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 94566053642284) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995625029) (lf 127556167499880) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 116553870278691) (lf 85771907383428) (lf 85771907383428)) (node (lf 33538930286629) (lf 14362001480) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510321693) (lf 945830694041813000) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 1044936275599491108) (lf 2056383) (lf 2056383))) (node (node (lf 103364630364308) (lf 94562832187416) (lf 103364630364308) (lf 103364630364308)) (node (lf 9224227823600260169882) (lf 105012488142856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 93461307228172) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 891806191956049962) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 7231970454783723536440) (lf 13355835527)) (node (lf 57727649128485) (lf 1080956277062271016) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315480645) (lf 105015306584114) (lf 7315480645) (lf 7315480645)) (node (lf 16175194345) (lf 846758097832935444) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 13087506460) (lf 1098986069003436100) (lf 13892706439)) (node (lf 61026049777679) (lf 100067235512366) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 74772964802568) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 1044916484390486036) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 8264843985735028801552) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 14228062292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457348640) (lf 828737104401334280) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304157569248) (lf 108857825738788) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1269903) (lf 13825064984) (lf 1269903) (lf 1269903)) (node (lf 103916332482716) (lf 111063492804620) (lf 103916332482716) (lf 103916332482716)) (node (lf 66528037642281) (lf 91266713174028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 945857082320945200) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 9002902921859335503928) (lf 79791760605864921497911300)) (node (lf 1044936279962468488) (lf 1008898683561574440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040714443) (lf 107764958199876) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 846758097833033748) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 11678277678) (lf 1044950569250947154) (lf 1204243)) (node (lf 26941189333009) (lf 1080963973643681844) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 666607518889443336) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 828755793682972708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107127819) (lf 95667175669776) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136309) (lf 16912449656) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 7453376393276635529224) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 828753594659766310) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 7822194192156302082076) (lf 15100813457) (lf 15100813457)) (node (lf 1614019) (lf 105013292957716) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 7248150540) (lf 7315742795) (lf 7315742795)) (node (lf 3473719) (lf 107759387836464) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 1106053) (lf 3440955) (lf 108858899480624) (lf 1106053)) (node (lf 417827) (lf 85766739230748) (lf 417827) (lf 417827)) (node (lf 5704851525) (lf 81370236551188) (lf 5704851525) (lf 5704851525)) (node (lf 16846250187) (lf 97863783038988) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3375473) (lf 945857082992246840) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 783720897994670124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 945864786217418822) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 81370034864148) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570256915) (lf 1597492) (lf 1098993765584830546) (lf 5570256915)) (node (lf 62125695672337) (lf 14362001460) (lf 62125695672337) (lf 62125695672337)) (node (lf 1835222) (lf 801715503818375176) (lf 1835222) (lf 1835222)) (node (lf 114852675792889672658419772) (lf 93465736462372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 79169669464080) (lf 12550643867) (lf 12550643867)) (node (lf 66524279119913) (lf 8265123246295321624660) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925283) (lf 8560199052099731406856) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 882796792604295206) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3424585) (lf 828760194145517618) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 8043735265026314502172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 7248535588) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211051) (lf 107758314094604) (lf 7584211051) (lf 7584211051))) (node (node (lf 909820593553129611) (lf 3506553) (lf 8560181066288524214332) (lf 909820593553129611)) (node (lf 26941055131685) (lf 11543314476) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410953392339) (lf 115461539594322) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 8560117993903508357140) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46731190542357) (lf 14631329882) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 12214796342) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 9002758780282980319240) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 909824986230177828) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 9298167898639304491024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 105012487651336) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241477) (lf 828743699054886924) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 1044928579018031146) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 909824987438334002) (lf 2617319431)) (node (lf 31338833174565) (lf 7600833269868454576168) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181295691) (lf 108864469516336) (lf 7181295691) (lf 7181295691)) (node (lf 8855513644349823500462) (lf 115455969345548) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239499) (lf 3506559) (lf 8560199085085080240196) (lf 3154239499)) (node (lf 59926403915789) (lf 963864886311043116) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 666607512983797768) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 891794096254402580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 837748699420622864) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 16912449608) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369885) (lf 6789203534629336137736) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 1044938474622779428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 94566053412888) (lf 221207) (lf 221207)) (node (lf 33539064438813) (lf 12818087948) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 107756703219724) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 1098971775352274986) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3490145) (lf 9002857885863061717048) (lf 1122313)) (node (lf 57728186064937) (lf 116559507521576) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315628101) (lf 105015709237304) (lf 7315628101) (lf 7315628101)) (node (lf 7852679251) (lf 81370034765844) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854089) (lf 11275624488) (lf 1098987168514932806) (lf 26939175854089)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 6124985639985762959368) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599003) (lf 1098959680724369428) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 7822176171160722800656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135802102669463) (lf 14362280022) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843361) (lf 7305757404690416893960) (lf 1843361) (lf 1843361)) (node (lf 3227907) (lf 111056849027108) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 16107044888) (lf 1826959) (lf 1826959)) (node (lf 1564735) (lf 6376095756) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 93465736462348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244337) (lf 882808885621522480) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 111057922768944) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1134992876326256668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561454579844) (lf 105014769303588) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584194667) (lf 909828284765110284) (lf 7584194667) (lf 7584194667))) (node (node (lf 92368641532036) (lf 3482023) (lf 101162318266424) (lf 92368641532036)) (node (lf 129204361732267) (lf 11543150636) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079569) (lf 1044943978019749958) (lf 16175079569) (lf 16175079569)) (node (lf 66528305913909) (lf 6789203541226405904404) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 12483584058) (lf 1099005860212736104) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 983092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 891787497707962376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 107756703318052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 9664266256) (lf 12550627467) (lf 12550627467)) (node (lf 12416630952) (lf 9298167939321234718810) (lf 12416630952) (lf 12416630952)) (node (lf 1876069) (lf 945830695786921992) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 9002902911963730853926) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 846774592655032370) (lf 1409392645)) (node (lf 127005338443943) (lf 8855419025868775440412) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 860285396771553322) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 909835981346619404) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740152582149) (lf 3375485) (lf 9002956967253887303740) (lf 24740152582149)) (node (lf 24741897609229) (lf 119858310889516) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 127550328922204) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 7453331363877431509012) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 16107462768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864371) (lf 117660227125306) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369947) (lf 9002776794681489833992) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 1098976173398310948) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 774711497837576216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 909832137216704520) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 909808493555515404) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 7231952432688632627242) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 945853785531105330) (lf 4765048839)) (node (lf 26940786663433) (lf 9297933724652820332584) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439435) (lf 127556167467056) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695729) (lf 134148203970572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 774708755769425936) (lf 8560235113882099269700) (lf 5301985295)) (node (lf 1417386) (lf 9298140892434703007788) (lf 1417386) (lf 1417386)) (node (lf 64327135043605) (lf 74770012012552) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 7748542319452104507412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838675991) (lf 981863889643962384) (lf 5838675991) (lf 5838675991)) (node (lf 64324987297813) (lf 123159127523406) (lf 64324987297813) (lf 64324987297813)) (node (lf 778319) (lf 8560090965708674318344) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 909834881834975268) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 4832264216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570810925) (lf 12818186252) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266164902) (lf 6174310412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 1044932977064558640) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 882806688208945208) (lf 13745036271621)) (node (lf 101716168335497) (lf 131952670539816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1495254456089526284) (lf 891820484734795844) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7718199347) (lf 7231871355800711905300) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035244958226898321416) (lf 11544059948) (lf 945866978596896842) (lf 10035244958226898321416)) (node (lf 1071961176664260774) (lf 11677925422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 6789068426640514777096) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 846767993437601828) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 94567664025616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010591510958326464662) (lf 14630715482) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 9002857859474782650376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 1098993765584617508) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 131949449314328) (lf 2214830097) (lf 2214830097)) (node (lf 1564859) (lf 12818677772) (lf 1564859) (lf 1564859)) (node (lf 1080992019110461608) (lf 103358119936012) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326259) (lf 103361341259824) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 127550328897584) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 113260167282716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 108864469516324) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194661) (lf 101162317971468) (lf 7584194661) (lf 7584194661))) (node (node (lf 2885804043) (lf 3277173) (lf 1098979471933669432) (lf 2885804043)) (node (lf 102816082649227) (lf 1080958476085526572) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429406352) (lf 1098987173548294214) (lf 131956429406352) (lf 131956429406352)) (node (lf 112434676543674628493180980) (lf 801722103706828820) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 589891) (lf 12013756563) (lf 12013756563)) (node (lf 92487031301390908245950482) (lf 138546787188788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407790235) (lf 74774038741000) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975676) (lf 6174408740) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 119856431841296) (lf 1286173) (lf 1286173)) (node (lf 1515688) (lf 105012487356424) (lf 1515688) (lf 1515688)) (node (lf 7047258149) (lf 1098953083654471688) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 1044926379995136038) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 882803389674061874) (lf 4630683653)) (node (lf 127005875364007) (lf 1008892086491807772) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 909832139498405930) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 1098987168514752524) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020038157) (lf 3473789) (lf 1044938474891575356) (lf 3020038157)) (node (lf 33538393350181) (lf 138550008840236) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929206032956583854226) (lf 14966161500) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798679) (lf 9002857866071852417044) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840616371656237060) (lf 1597560) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057749) (lf 882780298319101960) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 909828284765110308) (lf 2105535) (lf 2105535))) (node (node (lf 846764701413228692) (lf 783720896249823256) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9224227824150620029098) (lf 74773166784520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449927719) (lf 81371108376588) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 7305793452179133595690) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 1044932977333436466) (lf 11208302727)) (node (lf 57727112241161) (lf 92363808997416) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 891817741525762098) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242032) (lf 81367081975828) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13892722831) (lf 1335320) (lf 1098986069003305028) (lf 13892722831)) (node (lf 26941189349415) (lf 1135001672419835948) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 891787497707765768) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710125199416) (lf 945837291782946836) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642899) (lf 702640710196887568) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 7231952413996934955016) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 107759387836452) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 1080963973643681816) (lf 1564833) (lf 1564833)) (node (lf 139100906021037) (lf 122608700391436) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 91262686642188) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244331) (lf 882806686598234160) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 891813887463702584) (lf 40134926016521)) (node (lf 101166412513416) (lf 954855488033030184) (lf 101166412513416) (lf 101166412513416)) (node (lf 12322920488879339945998) (lf 122608700588100) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 765693307761541140) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 963877534184423468) (lf 1098989367538188362) (lf 9731956873)) (node (lf 26941189365801) (lf 954858786567913518) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650887) (lf 7453151213295266594824) (lf 16577650887) (lf 16577650887)) (node (lf 2072701) (lf 1044926379994693668) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 8264916043329066860560) (lf 1946378251) (lf 1946378251)) (node (lf 9076653868811560468630) (lf 138553498501216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 127550597431332) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 774704901304713244) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 134148203995148) (lf 581699) (lf 581699)) (node (lf 131957033566376) (lf 115454224236556) (lf 131957033566376) (lf 131957033566376)) (node (lf 3359031) (lf 945863679390810160) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3260743) (lf 1099005860212703280) (lf 1335443)) (node (lf 30239724199943) (lf 131951865233436) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687883271) (lf 6376095780) (lf 56630687883271) (lf 56630687883271)) (node (lf 8389501029) (lf 103361341259788) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3408249) (lf 882808887232200764) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 7822239236948668891180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222141603906) (lf 122609103372362) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 6936804515414115024916) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 12214403126) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126021967331803290) (lf 7231871349203642138632) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468896956) (lf 828760191729549348) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 666607518017028104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 81366276538380) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 1098969576329019430) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 891810588928819250) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 6715389554328785485864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477237857281687560) (lf 1098983323848310826) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943791) (lf 111057922768908) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3383707) (lf 891820484533469252) (lf 1171471)) (node (lf 59927477755949) (lf 1135001672419442732) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045651) (lf 127550597431391) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 882786896999645204) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 131952334995528) (lf 116558702747794) (lf 116558702747794)) (node (lf 33538930286613) (lf 14630469704) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057693) (lf 74772965097480) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 101162317971492) (lf 2023663) (lf 2023663))) (node (node (lf 103364831715476) (lf 927836086473162776) (lf 103364831715476) (lf 103364831715476)) (node (lf 1548349) (lf 74774039224328) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 3221520396) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 9002902914162754109482) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 7305757431078695960632) (lf 11208417415)) (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (node (lf 5033730061) (lf 1044940128856637490) (lf 5033730061) (lf 5033730061)) (node (lf 17248952553) (lf 882786895388770324) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 774711497837576227) (lf 909835982554611782) (lf 13892968591)) (node (lf 91276186993368266130636814) (lf 102266258800686) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704470319253) (lf 1044909887320064008) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 81371108966420) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 9297861653864642740240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 138552693194836) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 8560117987306438590472) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 1044943972181000228) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 14227767320) (lf 1564827) (lf 1564827)) (node (lf 138551150198956) (lf 122609103093772) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129453998121) (lf 1098969576328445964) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457327) (lf 101161244229680) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 909828285973217336) (lf 79791760605869319544422404)) (node (lf 127555698237576) (lf 1080956277599633448) (lf 127555698237576) (lf 127555698237576)) (node (lf 13893197967) (lf 107759388057668) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 882786895388868628) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 13087653934) (lf 115455969427538) (lf 1812111379)) (node (lf 62125695688745) (lf 12482723892) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 9002677715489687502856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 846770192460890148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 783705504831881232) (lf 6107389979) (lf 6107389979)) (node (lf 31339772715033) (lf 131949449314376) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 891787499184635912) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 91265639514150) (lf 3178765) (lf 3178765))) (node (node (lf 123156108116112) (lf 8264916049926136627228) (lf 123156108116112) (lf 123156108116112)) (node (lf 1630403) (lf 860285395295158292) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 134148203610124) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 1098986069003108400) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p35539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc41b94327841a0c9a190c20d06410c9610683248547082c151443187fe10c2216c3ff085910a61ff842888570ffc21544558802115222bc40108ad12de20184b68a43154c290451d8aa6147228dc5530a35147e2a9851ea23b100488e44b3880612ca8f3c20b23cd46561069194a2d70fc48b5514b8412452a273c03f09cd48de2d286a0a46b05ac919c8630f33228c3cc42f1847208fc2e382f08f671ecc0e75231806e1022917c57d0d411f4645187d090ab21a442a47fb91461fea916c63b0cc148ae0c381b6a4531a5420488171131489e0809208a44b1e4444c522381b60364011440987ea1022910ce871fd6067c6fc521f86060c144cd521d87e603548a850cd898e433290dc0d103d11ebe40787aea4331ba41db45638a92158a209c03d0825485e2e185f2a42b18dc31a858ca427218c450c8a3114127562a481f10a72157a1c0c38113660e0c52f438187160e044ea520fa41e484c0d181a5198d484e67c819f19b948462e185eea41f33c466981a11ad1483622e846b1c81440677090d7098a4402905c7310e721c52904c3f5006e04cc8e78408a407480c4f452078eae1c5a857ceb7215e131485252058802182c2c643b987de0ee23edc80d0fb5480e538837f164d48068fd91fc810b004c04251ff8e661c6a8fec057047d12ce2a98555096547ee2e585c70e8d47e614583b6862f081c18b51f786022bba164c2bf059236fa25ac403022212d28fac6e9077146663ab9198a3e7100c25a477b90ba1dea8f8c3ff0b8210b28f7c2090b8608ea8f6c56f04521dc443b43bb87de0eea8f5c3ef0dd20eea8f4c1870375479e30580a5054147963a5868d0e110bce1f982f2a3c716542f351e185de4776321863f0b190a2610280930511389671291dd1c4e117472651dd9c4a477422d8e2aa3bf10e42ca8408a3bb1184712ce3f1c76119c71251dba24a476c57c8383161d476e89289cca3b30fbc33986770779475e231845f21a94756102809b0511205e42e8816a3a7040c01a834f098e45848e8d15d02651e4642e8790a39f20643c9c80d0f2547366c68d97098635d28e5c46708d233828e4d1c9099a13046c851c99b1a131c6cb46f58af615f437a512b8b9a44aa8e3c12d0355222645888b3111147162a487550ac1470e2ce85ff040a024c8b9828723831f4c3dd51bf85ea027c06f8454a37b0a3414784568fd722ac3f551bb85fe25f28dcd1b90b42167486e51b99eae16647ac435987d60d628dbc779102546d61ff805d01be10c28d9c189030a114a3eec8bf0fb946c62a48561035246be43091ad91661e9a8d5c6e50dc616328d4c6030c8d08f6104823ca257082489551a78c0e1154228801b0dd616328d2c6e70e35468e0bd8510a3431bac256851ca33f0f6c38e486790d2219a8cec6e102fe0e7a8cdc3ef0de2466631a8746a32f154c1f786f30e8d104601f8410a32b1a0408d8322837f19c435241bd837a07440df51938676133c0808134a323165c10a518f8b72013c211518d814216042bf857b0546062c011518b80fa46263de8779915a1de28c3c34b058a085a8c2c2010f76204443d821508121a3c2f351838dd21d1a8c0c7570e2945fe3738714a2fb05ac8bdc84f117e1e528bcc263042545de2bb8571085945d637e84cd0d2d45ce1008031058e085a8b8c3a903d1220644d8880a2df0d2c8b6c6ff0d2d1dae3b588970d2d45ae361815d06e545a63248494a2cf00740048410a2cb19fc3798324a2c7131c0818134a2c316841a78216a2bf04d48aec7c10f1f22143c7515b829e1ac40b791598daa455e3ce8869114d4556272813ea2a707540e982f30e7e0dd28a8c63b05e5453e1f5814d0d660d6c36a914d8fee22fc44e41458dce147209fc145001604fa047c08f05760ae4670408f99920b0468b408d811e001c04651478802451a8a5c5c304e20d8c02f823ea293447c09e51478c16029422a511f821a042c0f4482f87e60bc238fc5570c8a121a38ec71d0e5e1c7a3e7c20d223d1dc63b887ce90432174410481b915620ba3b0c7611035139e1fe84e68fa722ac3e948418ed6210243ec5b308411d963b2887c903b1d9440e514587fa138c20747c9915a1f22273c5a909cd450e1fe85a70821139e273841285db0fcc1765141805a00ac0138025227244dc6e3513f8ea21b4289ec4e322770ff420951399b8e169c6e847c791561f1a89bc3fd08211f5e44d87d6a26b044426c8142a26721943c3c88f0f0d44c60ab815b004544be0ac8155004544b637381890a3944ae031823e839b07340e486df07421c2c894c803117e22ba893c10f06451aa6040808300451a8e35485750d454496892838906fa2752892cb2706f627a26f0cde71bc20b1c7d44de785760ae41538de69df736fc78d82b51df5448e7bd8f1d05823752890c2c7057637fa88fc10f0cee0c8a88ec1850312115a88dd11b210611ac835511b88ca117c839511983aa07740dd5115899212f4845502d86ba0e42109c2010425408e104857d063a0902194c329204644547a5832b20650ca6816834106520cf479751178e6e1cbc0c383b8a22b0cbc1a28f20a047408c816d02d066a0d2c78f502d9e820cc481650239e62408c19c9066a227016c02f81e8a223444488980270056367a889d11119ca00c46635111805200bc01a8cc885670acc15f82c51df5) (ReplayFast.packedGroup 6 0xf420752dd831206ea96dc10f02814b662b985830d494b3e14892cea54f4a9c23b52d7824e06a296ac0c501e14b4e9428408a4db1cec93652d1909e217c2b152cf8636008a966c86724754b2e0c181850d514a6e0bc929aa593060c0c28022a5370f2c94d52c7829a05ba962c78b105912d633a84b490b3216441a52c38ac648cc0b852c18e621ce438d52bb8eb24aea95fc11109b2050295ecdf91be2116c6fa52bb8dd21c6a95cc6bb0e8d4ade22292b58c6211da959c6ed077219ee33d874685c318c417052b18bce4abe3b287bca55b01640434ff5a55a11a42318ff4a55b3fe422f900ca5571bc41dd52a98ebe1eec10b52a7a47a03c2952c827087d49d61e59274a5471e1c432855ca5431d3c91d529f85161cbc39983bb03ba49b294ec17925371b7c1d052998b5244ea94bc82910c94a5603a80f2a5271c2c45c88670ab54a460fb8075251f158c919816ea51b0bb4179863f05414a2e3cc8784a51306b4943d1ad10c21572942c7c510314a0e8998562a5031f743c0527f8dc249f62228510a4f7033c23c5279824e05aa93bc175035549d60bc853f03e221848d680b5035949ce11591daa4e315d4191526f81aa49b6145882ea4ab18643a6854702f61b74222870b24aa1442935c7a90f3205aa3d9d1ad0f6549a638588bb8f5e22ea933c17f0dc20e82932c2a3059d498e14082cea4c3015c11e525f8e9e14ec31091d6a4bb170c11e525b829e05ba92cc1890a3d495e2e6842ea4ab20ac45c525383260f72920d2410cad1c960e581668cb7064c379851e8cab196c3928654a4a30354417522981aa48a2927c5a50be549360bc81aca49706b4924d1af2475491e373851ea48b18ac20b8478a48746b43cb52418ac648fe43388909127224c079523d90661e02914c63b105d480e322882ea40318c417151f98b8217ca8f0c5a70819477e3c387aaa3af48ec38591d390ee21828e1c2571e3146fe40b87a6a37b1f6c3d851bb829e05aa8d8cfe31fae11ac6f651a790da217a029c05300aa07a28d1c76d0f4d46660e78870a32703c432b88938f16224a8c8c59f2451221636e8884a30b031407951758e9e45be29f923aa2c3036417651538c760bba405c80b10d5453e08d86810649231e2cf918485e3082417848c587e64782461c209240123060f891b0917f10048df455f8ea6157a45ec59922e922ce2d0916e91630e0c8a748ad88ca475a455c02d23bd0b263729198858b0b1416448a387e647e21c0c3812405226e18491ba912f08048e9488f858e470a446c401237922162a591a29107075c8a9487d87ee21f2434c03522c12176100919090b710048d3480f806e464a107c201041d0b861f682e0850f0814143444b87f2112a211c3f708450d6e1f5835a8453080c11442278406089a112c20304490b8e1f682e285bf0fb416f42e587da0b9210ac201042908461008210842f080410b4319840e0c62251c3fb094510861fb8420884b0fdc212449f87f6127a250c3fb094114462a5851088ef153c23b47a3901e1e8a405c80f1015200640788008f3f203c3cf478b901e1e2a0e7c869039d212e434884a8f5b21a43d6483b90d220ea415c86910b51e264348788901b21a4415479d90d21e72002c80d00091f1640687c48efb20343be47ef901a1fba3b6c85d0ed9210e42e88428edf223c3b74879911e223241cc88f107120a644788288fbf223c3ef45bb914616ea424c8a310911fce45187f290a3228c42848279146209a43bc8b3116121664598858908f22cc4234831916620c2402c8b310091fc645987f090db22fc4364775917e1dd242bc8bf10ad213e45f884e906722fc4194803917e200a3fbc8bf0fed1dce442877290eb221444b4181913606023f3c89b0fcd18ce45686328fcb22b43f247b591561ed23afc8ab0ebd20f6455883c8e5b2314396487391821cb2438c8c70e5921be461872c90db22f43964633910618ca2ddc8790b7515be439856e8f7321c42b747b790de15ba3dac86d0add1ec643b856e8f4f21d42b741cf8f6e073a3d1c7b9039d1e863da81ce8eeb1ec40e741818f4206023b9c7a3030101463b980508edf1dd402840058ede00123b6c76d00091da63b480048ecf1d9c00247638ec600123afc75f000915860f885490ac2218445987a702f206ac45886df0e12217c45f880306760e7a8c3c2010b32461a1cec3e907390e7e1f4839e87430fa41d0450f8a96143a276c54d09d913be2a684ee88eb153c23a44798a9e11e2252c3fb094948ee2a4855e8ab715242ad455d8a92157290cc3ef2431104e1fe8412828b154c0a251ff8e7647fa8fec20923f948161059204a3eb0fbc8fa52398b4e3d5a8eac60123a946ce20091b2a2e716748b9517780b245da8b2c20d22c946761f4919ca31f0fdc8c7441187fa10428d0c553234145461f99150a27b169c89e5145807e4512177c3f305dd0bd61f982f4890f155c243429b84160a6a14fc20b053d0a76105829c8a33154c28c440f87fa103a206c3fd08191166200845888a71004229445188021142893c20d224d0dc61f8837086eb0fc41ba437787e20dda1dec3ef07790ede1f783b6876b0fbc1da423f841208fa11dc2090475090610482408543082c150431f841a0c7a191c20d064512e620184b88473082411c442f87fe10ba27fc55509fd0dbe1f8836e86e7)) (q (ReplayFast.packedGroup 6 0x2fee6108cc1197a30ec62f84d509c60ac419c8ca3278e30225e0c3ef07e60a8c5ff8c0f187e30bc61e84e300562f0419c8bfb18722174614d39d11792ffe2d983f7040a2ffc6148c2518262f0427185ff0f6a2fe460e8895067622f25ffc205086e16cc1fb802b17fe318c66184d50bfe0ac465582130cde4da25ffc2050b660fdc5e08bff067221743dd8c5b8ec21ed443e86010bfe11cc22a8c9a97ff2f041028c6109c617fc5ff8c5d0f6a0d3c44a88bc978319a433384d518b52eee5e08bbd175a2eec5d08ba5175217fc1fb85b304020ac433483390f6a1eec10853dda55e17929d9c5ff0f694ac62bd8454a2d315f41934b97985610345cb9136991f040c33384a29833210440f4c058b2e4ac442e4c03a312084a5f5c39f23a92f6614d8c2e978f0a746174b9d82020cdc9d94b9789764f5c1f783f107e6001c004800b004a00fc01e82390482090c2bd857d0b5a170c1518327172e2e746478c351806305c62b8597055e040419b82130f861e4409a81a119152e761f783f305462f1c6048b9d17f22fec2cb843700920abc10987bb0f861ef43b0877b0eca108403e85e508e62f460719168978f0fbc1f8832707e60a8c25d8bc717422e945d482af02020cdc10787c30f2204d40d08bb4978f0fbc1f8832707e60a8c9ec8457180a118c04a8c1d178e10dc6564bc7840201241fb83ef07e20c9c60c87610ebe108c081810109d612e462d4bc38f761f0c3af8791015a04d25cbc3ef07e60a8c5f58bc317b22f445cb8bc727ba10dc19b804908aa217423987bb0ec221f262cc4a5186f210c3e14c198eee1eec03e80b72716084c19b859718bd30166028c85186e2ebc60c8c5907ee0814157809300920cdc08093db27154f765f58bc317b22f445ee8b97178e2f2c1fb8207066e0404024809b10ba4f6e3b687c2a7b31cf40ef84d50a394f5e1f883f327ab17340318240a7a700d41a1816327654f4623d9146a79f13c49e6c059085d4f2e2d4840ca7931ffc3ce816aa78f19a401a82170f761fac08083170f8221d426388970d2e1a549e2c74b11614f0e1f783f12783046c3408326a77f169c9cd513d807e44f29dec8810c454eee4ce82f915dd4ee633b8320a76f00640a053b58b4a1a929d9c13322ba21729d8c3f107214ebe21b85b30092108a9d6c0350266457410a51e3886616cc8f153ab89e24ea62e0842ea74f19bc08484a2a74b0fc48ed53a3822205029d0c5a909c2104a615c3f10722476c615539f842e1a549cec8750f814e6e01e9136a73319a434a5397a2664dba9cac3f107e64e4e02b8238a7230fa436f886ca71f2c041e28b2ca50b4a1410944b18afa10b4258467f8416082417744b1896213fa33dc67f0cf54e3636f870aa71700d41075389816a07bc0d653878d361a748ee5385905e0bcc147822f0b194e0e35886cca703484c36b52b5819e4ad29bfc7310e7e1982981c6b1029e13ba8bac5270dba1d3c0f8917507a24c0a985c1f7018a4c2c2b1537d8056097c2d0834500fe462410a537b83261bcc28e53058e9e4c129bcc1f500ea4b0a9bbc0d101a6008a9bac0ad02ee06b29b9c3d723d54dc63608376a6df07dc2b146b98d72054c1ad536d87a60a0c94e536b8a7e06b2276c14f0d6213b29b4c7c50f61401680284351ff54d9e80e8d9904b63dda9b2c25f1e3149a61e59268a6c74d8c9b28f3d04b63f829b2c26904c63c2a9b1cd331abe0974684535f90c62194450887926be1b529b0c6df23ad4d7e39586529003158c9ab880110d54d7626b84fea6b707c40bd852924954d0e1c19342a6b3200c94e535787060534359835aa6ab4d5416382c11e314d566fd82bb1ba14d4e9a98ded0576370a9a9c2c705823c2a9a8ce1705723cfa9a7cf77203a0ae4728534d8c361c3a9a5c15d09fd4d2636e91d6a68f07d40b753458d621b429a1c14d266d046671288ad218a11ac87a4115823204540f45341894e141a519c53b0a7a1494519533f807a022a99ec9c90c3227124f8c6210c3a27c299dc2c11ee54ce6004801101154cde3a9928f83ea4a3a99ac3ef030e07a2999c18707754b1e03a92c69f4b3c346f782af1f494cc60da911ea65f19dc35245f783f647a22fac5f50ae217da446c6452406037c179888d045a08bc2178486846b036c11a82f2a65b07dc073d28301e503960bc83e903de039c0d380e501d2059e3d0879902cd039e3d487a50f321dd40738166a62b4c540c6831ea657011c114532980ea2d12993c49525fb191497e532583c60dda991c07502dd4c568ca931506414c8630482a0a63f04940f681aaa63b07c48ba531b8dba1c2a98cc79d0ffd49ae93581b0a62f0ce46a25165864a4594340851ca62b19fc28e53138076021a988c15506dd4c3e1768297225d4c3618d9222a61711dc984c83910c9060e0c1813903714c1e087831ea60b48ec981d1d30e112bd606280c315e94c0625c84e8a3af1d3c8eb52ff85e608b411a8392a5fb037c17952fb839603ca97cc01302794bde92181a6a5eb06340f452f38e621ccc976526982f21b7c93481aca5e305c4945d28b01d94bbe3cc87a08ac314fc2b052eb84560bbc176873f25d54bb611582f325d7078c1ba52778516480e06f92028247048c93b52e980ce08642e8827ca5cf029414f52e5a23e0502959c3ef25654b8e01d805300454b868e9923aa5bf) (q (ReplayFast.packedGroup 6 0x87e11c820307de0fcc110821f0f621d7c2fc809105451fbe18c87ef0f61012e10180970096001260bc50d094930563af878c98271f1c1134c0f84ea0fc41ca4c0b87de0fc49dc4c01898e199c8b64bf9858e084a5fac2f915d92f762d985e497b3015c9894bd18602272a5ddc67523e52e5e2d284e1227508e66158b97177608e25e5cb1f07062d125ddd3a517752f1e1a28214977b00b420491b700f92eee1f883f323de09c463283f107e647bc1388c6708ce31a25dac4d723e52eae30091bd23a92ea6056875e974b0e0c54d46238ef6188a11ccb9704722e942cb859518292e9663c85a3184108e65cb823918552e7602b8240972b20e4429488182121d7a40bc14f268a1ede8ab816a8d0f0c04572466d89d61412335c4cf244d188e024807e8bc71b2c58745ad8b061a8226fc09327b5108e3bf80bc87cf19d408884df23e508ee0038013028108e61f3823b176a16b411c8c210672317a11cc66b176a4f5c1f883f3067200e462b8c610866108c11c82431752084c15d8c408b5b305419c8c5484770f9c9eb823b18da31e460a8c7d0b6616b45d5843704c600ac5e382148b5b4f5c63685b3272a09bc1218c4518ca0aec32786cb042212d695785e284770f9c9eb85ad17a2188c11d8c25007212d45de939504de090c63482150d961ef43b291e2896b00e42198263179610242648cb28477188c25a866907de0fc41f9866d0486098c11c823b272a1edc008857b0bfe0a8c5d245ad87ce188c1fa93d71102305c62b8c93040200e49e18687190e090c33384c3042a1eec3e187c1102e21d445586970b5a18443da488188662e749e18687048622046128ca70072130c463d2d3042922063438243278610cc2d983f507de0fc41f9866d1836199c2618881048215ec2be83270032043c1518bf9181e00dc10285ff237e1022440c43307ea0fbc1f883f3008600440098057064e2e842c188ab05462044607820517751a1e1f783f107e608e411d801322d119b601c8201086616cc1fa8215118e1f0c3de88170eca10248f185e50d0e183c3da43e787ce19b45ca8880978f1ef43b285e50c9e31125ced3d707e20fcc62a8c571826318401c84230472090c5d4885c91034f5c1f783f107e622045ce8bb51826318401c8bd90af6108c11c82431752084c15282b1178d2ea612185b30f7a1d942f2864f1881108e5ec857b00720fbc1f9801100ae0a8c5d48c2f04c6108c158821297b300e41f783f107e608ec12082430022015c5d4842304260a941588bd8976b0fbc1f883f3175f0c8418f857d175b004c120488187de0fc44404b9d87de0fc45ce4b9587de0fc45ca8b9d99064ee462a4b95a7ae0fbc1f884331103315c9dc8c968cdb0fbc1f88cc12772317a1f3c3e718f2188e65e846719590f9e1f883f307ce2e542d6862319062eac63e939504de015c1218c4518ca090415d864f065615c42be82110f761ef43f587650bc61a9425d84d709ca31cc600866f021200d45ce8383062d188e9eb83f107e600e43118bbd1986324c9ca826f00ae10cc1218c6904820cac2b8857d10ba1f0c40b840909761a92311c0390b5a4f5c22e88811812188c2fc85ff0cda2e949ca826f185a30c4327832b186a10cc12193dd042d188e3db86630cde188a440c0390b5a4f5c5d78c8517ba4e54219824317e9188e3118243272a2202311c6231103119c5da4623807216b49eb83f107e6015c12085710af619b410987bf0f7a22043b286230c9e119c62646238bca188c21986f7192e321c26b869e8f6f117401c83f50b5a081c1f787b70f6220743e28bad04862174109832b054a0ac45ee91e7186209bc5d24bada7ae0fc41f9823904764e5402180110af62eb45d78455086611cc43e45ada7ae0fc41f985ad0b66090402b8bac97bb1cf41f7874507e20fcc152866d0af618341208011053519b61f783f3054a0aec158829d18590f9e1f3826317290f9e9eb866d07ce31b45e8cc9327ae119c64543e787ce2e5660a866b984a12d62338c1c884700b4235845d09690f9e2d9843700920fdc9eb874503ca0f9c0158423172a31f45ee866b0f861ef4619877b0eca302403e85e5090e2f425eec213058e2f4a5e5c02b0b6610dc02483f11032204c3be87c50eca01f442e82130bca0cac18383911885108e01585b3086e01241fb84231156204440c88130ec21df43e2876510fa01fc03e82130bca179c0f980c5016e1d4430e862b060e464a211c02b086e2f74211846b08ba12d410982b1179512d62d9843700921eec3e187bd0ec21dec3b2887d00fe01f42f281f3018a193c32592a6884712ec2d98437009230dc3b0842309d632cc26584bd181612d46534c37805616cc21b804907e21ddc3dd887b00fe21742f38389072231a25eec5b317ba302464d845f17dd30261f783f317ff182c05282a297bb11ac22e8bff014a2f725ffc3ef07e60a8c14d860b054a2fd610987bd18921d94438c64f0bc919b66418cc308d62fd2335c5b30092081c2ff82b104261eec3e187bd0ec21ed43bd876510fa108c337866d0cd601fc2f285e70c5613b43a8885510e12fee61b84a2978300ac19c885c977716cc1fb8c5a972f30ac9eb8b970b1e169c2d483f307e215c411d82430482015c1f7857300220a8c2ba8013064e2eec0218007081e2fec5e08c9327b2322c22b84611909) (ReplayFast.packedGroup 6 0x31e4674404b840215d42c7833906960d146768cf119de0c8c192835d07320e8c6738ce90b6a17fc8de8c78800b15d42b9858f004a002c00480070206128433380050096345c664887f1a16137c422883d0fb622542b7833b1a0e0c941cc83a318f2340a2b7cd170cce22f468944df894a142c22b81cd88ca3442025c66702060fec0258ce1039a1294285845719b2143466e41cd869e08044228841107a1f1444a885d10d21a5c34a85d70c2615ba025c34f0402318c62f86670206129428584571b1214346ca40058cce040c2ba85730b1e15c426f80050cde199c081858f0ae20fec02585d3040e0cec0e687911086458c0d0890b009202b43b645d38ae6174c41f881d08ca3c9c22a847b08e63c94210c5b3086e012421045d3894a142c22b84651e4d07360e6878d107a31ca0e6c8990cce1a5436386cb00961a5c37c88bd10fe040c1fd9163026606640b0866d10823ca43f68207062e0c640e685d70ba507360e685b50ba718442b741cd8fd21f641ad87f90ffa20143ef83a10bfe0ad4049856f050e1da42d785d3019601a418882e28097199c08183fb184e308c796833b0ee20c5c18c887d11321a5c34a874b0dbe1b1c63988450f26458c099819f033a06640d081610e1622d445c87fb039e073402586cb06b521f63c8916303423dca3b8c7ed108631ca002c58f0ae2316c002824304d6095c3b88f3f19063be23b8c667020615d42b9858f0ae221fc938832504ae09ac3b8887c90ff0d34600819f11321e448b1487d90fa1f6442184a3094a13ac285842f08ae31a243ecc8506ba4d8a3b8c437009211943b8845708aa142c23984a5183221f23b8cf3706ba3bca002c5710b1e316c33381030aea15cc1fd8005069a0d1c19183250ee2208c422887f09461294275850b085e115c63485b3086e012421085e5127a11143d8860f1ed531a67b084651eb51dc61cc83570fb61dc46348c8506ba3cfc7988c7907463bf2642c3991df231e477783a31dd131e62ff82b50511242e25184eb085e3d72002c10307f631cc422879322c604cc589806d121602b40024c738cce040c3364c5b8cce040c337c34f18b5137e333810307f6137c3378c7318b7098c62d4c7387f6199c3378c7918e6090c13582571b8636ec641c35d047d31e63338103108a128c275842f1b9210dc5894c7387f6199c33781030f261dc409981631b860c8c1ab835d1b7631a62da932a8cdf0d3c1a6834706460c946e98dc51b860d5c1ae83a31b7636f410185b504ae011c2ff91ec89bf137c19d834f1b81137e26f826904c636fa26fc66702062c4c21b84df09461294275850b085e115c717850d1c61137e422883d0f8a225442e86971ba61bf46e744a1820615d42c78571004a002c00384a11baa338c13184df1c1219bc19b8c5b98b608522f3c5b3086e179a26fc1031baa098c9e98e191caa137c10a87c30f2204cc589843700ea38dc4c4850918bb122c21644df84c60d2419183251c420d5c1ae83a31bbe37a42da8047056208a461782128943040c2ba858f004a002c1fd84a11ef63674100826327a6425c62e905b09be0d24191832521760d5c1ae83a31f3e3f1c2da8047012608a43e4c7c90ec5137e7bd82011b3a137c10a4c5d84c6040c0128337042a1f0c3c8813503424432250c5750b1e009400584a11a3231746344c6d88ca362a634c1031a32319e8b987c30f2204d40d08d9698bb0b1c19b83491aa635bc62b83251a4e0e641d1824b18ba34ba62bc34306460d746b144a18aea15cc2c78571094211b47ba44a1820600940058009000e0fec10082c704c6084c9e987bb0f8620f43bd84df066e0d2462b8047009231a421784eb0942142c22b846518cd31a683e904518c23e3a633d08520963e54630c35d0645315e41e87c70ec200940058009000e0fec3af8093012a315c191832506ae318421b8c67085e13ac25184a10ad6142c11484571f2a0d748424c679f7e0e8c8544c61815601f262bc009000e412c22b84550a1611cc25084eb085e411461fc43710f9137e3e1879102662c4c0368bc280d715d42c7802500160fec62b810300d6443c7bc8e531b360b1c6308201004a002c19b8349068630fc82c90b9212a0d741928f9d074609240238fc509be084a630c103004a45cc3e18791026a0684885406b8ae615c40128009000e01ac7bb8d991ca208041a78c6118c721143c987c522c602ec4344c618cce040c0128009000e128c25284eb0a1610bc22b90e921f2012404a8c6280d7199c08185730b1e15c4630913919be0d3c0358c6318ce12942858457089238f2633c34f18cb0804422883d0f8a225443486210d2d01ae08180491c6610bc27584a3108a1e4c3e2813300d60852631c2010cce040c1fd8005108a19b2630cc5f08da3dc262fc66702060804163886918b71eec41e866d8cda128a62bcee31dca39a467d8db518b60b1c19c834b068a315c74c8eb31d4e0c941ae8399074639c473a824918bb17fc10991c10511316e33391730f8221d434b86fd1db9315e19c83231d3131568e89172987f0cdc1919058987b028c05283ba98771b0c9a54c398ae615c423d842d186f004422a4c358072085a2fbc3d90bed30c6018802b19a930be3e487bc985721d4612c319101e0f2c34b4c21913a1b5260ec5a10cd2085418b87eb0f75306e084866f0949)))) (q (q (ReplayFast.packedGroup 6 0x146121822319060142111c57d06460d74028c05119cd087601f803d020633f401e803f08da33e2083d37b0a3a06241f040cb854a0b0c1578cf10eee33a2025c66d0ee200f401f81070096040c67b846319f101461228cea80971dc433681070b0617e433384bb007a00fc012800b000e0fec0258ce519ee08042d0809501961eec02887f906960d14192832319e233bc1cc83a306ba33a467382af0512084c5d587d9043a1db2065c57b0bf20fec41e87b50ebe128c275841f0fb501468b98cfc80971dc43368107007a032c336877100960cec10385f90cce12ec01283fb0b4217f402891730fda31543dd87c1033a1fac41e87b510ea0c6418b84a509461a5c34a86e102a60e0c2a586fb02de1adc9ac879480a319b42d0877100960cec10385f90cce12ec01283fb0e5a21a444b87bb0f861f043f5883d0f6a1e4443a83170946458c34b869507061f5c0ce874b0b66456a025c76f0c5e16841a7803d00a2088c2bd85f90cce12ec025802507f621143d884a30fae16cc20f8bc3042a090c2f98d988faf001c2bd84eb085e041c01e8d7d08c635fa3b7c62f007a014411187c510d21cb615c803d1a8518be01e81070195088e1008d1680a3041c01e80510402032e0a88d1080a316642fc866707f6014406587b480a30144012859910fe160c01e800b0f7604246818d070ade342a0a8c4631a250426163886881970094083857b0cce12ec01e800707f620f425184eb085e032c3af841f1a1e35f41a787e91afd032e04a8d11069e02b43f64051804a166443f85f90cce12ec1fd8205056a032c02887b481970ad410287bb10d2032a028c093040a1f4c1448051050d041e01e81071a2e032e01e87fc80a30fec41e875f094a128c0a880cb0446107c8ce880500a1041e0848313000e002c012803f007a012c25d87d70c1617e433383fb04021684396887d0206041c3dd87c1173e2e6c67e8ce90fa61ed443a82c71166223c14486970d2a18bc36f874b0d5e21cc402839e821300f401f883f0e5a04240818cec8e5b12ec2d080070016009401f803d00961f5c333860b10fa1f0443a86950d2e1d2c10085f907f61eec3da883d0af61294251854b09d61b74217889908da34ac35bc6b70402024c447875f07da18bc0a880cb0446107c3b7872c913334b46c08093083e1d7a43ed173042e210e1578d2c907f00f468b87fd88da344a3ebc7d70ff31fe419c833b19c91fe6676834f1a0d1f5e30585830af6199c1fd832506460e643eb8ce51a2e340c0818347040a024c63c8d090fb20d74421876d1a02128c02784eb085e343a3ebc60b0af617e4100834f0b420d1467e8ce919de0b1c63c835d0fa61f5c67387bb0f72084c2da82430be633ea336c04b007a00fc012800b000e33fc68c8d9d058e16743fc87bb042619b46cd8243242e349c1228d448ff300f4012803f19fe040c68c8771097636742ce85fd1ade1ff46c5800b00121f4c41e883f066e354c43e84570a16129433187f890fb160c30583251a5e0e6463c483f807a009401f8cff020634643b884bb18ce36723fec03d08c6365a3fcc32507320e8c63c8d2e8bfb0b0c2fe47eda2be45ca3f4c4c70cce040c0d0850d22c612943efc83d0f191f6e2178cf48eef0e8c150477180961032337c6e70a3119b62cb821704260cdc1a182430496354c6b18d2706ba315c2be823e8bfb0d240cf915f042d175e1a78201098e199c08181a122c61e343c7883d0f821294434850b0a1a0abc6c48d2d0817182c22b404b807a00fc012800b0012101424e85a90816169c002804b23921286004800b004a012c26084c70942393a2e9c3db05a51286004800b004a012c26084c71eea002400580250096128426384c122191286004800b004a012c26084c72216098c2c782c704261eec3b084c7098215cc250845508e6108461c90e68943119487b406b87aa0b4a025c04b1dca12fc76e404b809633fc25f8cf8809715d42b9858f0096128403585d31cda3b5413182c708aa084c23987bb0ec2108423d8ecc8ba715cc2c785d3097e399a2e9c5d3097e3b422e9c45504c60b1c10987bb0ec211cc21084bf08f63b1a035cee71cd63b4c03584550f7611cc3b0842108f63b2a250c46509423b9a26fc3570645128625f8ede80d7098c2e98bc11d35012e6dc84bf1b6500162b9858f0ae200940058009000e0fec0358005009612846db8d9f1b72080433384df0f761d8441e85d71b5e17f43da85b31b5a10bc275849f0a1a36ca2ebc45708aa142c239849f084213ac2178dac89bf098c2ba858f230e2f041098da91b4a0ac42b78da0894315d42b9858f0ae20fec26f8ee71cd6199c100826309423b2c21b80490bae1ddc3dd807d016e084a2ebc5b30ec21ed4210844708e6115476944a184c6199c21784eb0c263a6c2e985d70f763b4c41e84a108ad184e131866702122fec5e045d788c63b7a2e9c21305860abc75a8e770adf0e8c19244df8ae6163c2b884df08da399a26fc263058e084c3dd876109be119476a845508f611cc2108ecc89bf137c232846d1da1137e3338263058e084c3dd883d0ec2115c22a850b08e6129424f800309d610bc61f846d1d8d1286285849e809715d42b983fb19fa339467f8cc70cce012c8b987bb0f821f4c41e8875116633c42508ced1836142c22b846519ed128619283990746) (ReplayFast.packedGroup 6 0x46fe7a48a8f066a0d3479688991cd546f66bc91b79b12117c670519383a2077407d5187a1ba43ec22f8e54a2c315cc2b8847d23ce191c8b08454a307044c19150ad9c3e117c8564c3d8e7611f461e8454836f07e40db5179829e4a3a8bbc05908590c663348101063145b625d86a2a2d345a415f82bd1ba545a66e282c11e91457e2409176a1cf15cc2b890e687370e6c552512d81aa447e0fc80fa862f040418b50e785d208f4855c011053d426e050829e98070ba414e47ed8056300a3c9c4c70f2512ce01887ec80a312cc0285059a3ba4e12825c1f52585411606d92fea047180c22b4c198982306260ec3391839088e3a58222809b16440264ff58a4e4d227e2d355269d3efe3a6934c9f3b07c49b548e183e64b1a2b0c3c50ac1230e9ca88c2917f0fcc45f48cd91c2233265ec1171979328e0f88ca2835b14a40d64c018b2e30025fcc03117f1315601a8c54982f130460b4c698b2a31a20cec3ef0339042610081089dd3033c95b417f82fe49fa143c2b5050d34be1398ee882b305646974ca78d86329a5cdc02b173530c601c8c309f2b07ec96e48ab87ea22aa434c20110d13e3e2a9912c91c30bf417c88e0919f239c17b88ee919b233417b88ce9eb70f7c1f28187077931e62638c789dfb4d8c12c82671a290a1e04985ff050d050e88f81429ddf00ec0a04ee98b4a485a76ac5bd0b7e1d1a1acc6b306b13b1e91d930908f139de2538e7583121472738c03d010d38be03c837f268d36b639f873b0d0648526d0c0610855362e0ed81d3037112c60098157096135fe2e2842c9afb01740f44d2f84620dd2695c26504d64d92693c141037134460fc80d303d1341e1838aa699e3040462f4ced8b6a089a674cce906720cdc7664ce99d2a0d3c8224ce799ce41641a78e9899cf0ce419b8ee49987430486186fd217d300e1248c0300f5330611c8249048a2e9a65ec1e103be32b633d83249957155c06b81e8994f135c9a54ca38a5248ea64dcc9b08ce11748554c9ba13e118484d4c97992e326c582812513bd326e09681271399325e4d58a0502562862649c63d0b19195e30d874d0cad322e399873b0e29321e2a992f4835b05ec0d64c8583e206aa0d6c1f10359320e3a9934498f300d41a78792862f19a418b44ed8ea607d496884ec98d310cc9184c178206305a633c83d0945318e45086d098bf00d48af821498b74d1462bc84f113931561a18214987f1d4c9ad4c3585164dca615c8210f8530661a68c18978745745e145e3868e178a611c4c70d2924f601e893c9833068c38087929803098c10a4bfb806e102440887eb02020c5c9ab920897d74e7410a4bc3806a04ca5e0c26f23f9231e01c88c68efb1df44114bb586ba0c825d9c2050b224eca259c4d709652eae087813c974700c42cb82b904ba084a5cfc6cb15692e6e2cb9178927b09bc485c057011522ce91f86569133043c192488f8b4630d243fc6cd114221ba3c9c6670f26458a39ac7430e6a15442ab8661092121f6420876890e307d43a9923b107f484c36a482b8716456a3b5c76b1029104e26a84128ffb19dc19240cd8ae644ea064c0c9019a1d7a3f4c3a307bd1f6e1d183dc8fb30ddc1c847d7807e138c0a04793a44a1a5a170c0cf05c11dbe35c923a8e5b0f6c38d46b9a47e196235bc2d7044d12ce33a84b28cdb19a408084091022206440a87eb0f2630aa317c34f042917f602c842a8baf1d3c38745b78de6064c1dd455f9fea4af220fc53b0da2484c91d4399841209e216dc06324ad088e2a485370d16157c10ed2130da106763ab918282a3159c07c849880a304545da404d84d221c2025c03d007e002c004849d0ee219b4025804d17462e8402887f9033a0c7c19281511a22115423d847d187619ec2b28506833b344c24e937b08ae118c688419986ba408c1914051807a00fc67281030cce12ec012800902a2344422b850b094a21143c9805082a300f40a84051a2c60684689404d809619b433387710976009410085a1043a01441a785fd04460c4c0ce804d055e21a43dd87c30f821f4c41e879110ea12948b186970d2a06640d0874b0dba1c2c45c88af1056200c5f58510833b0d3c33384bb007a009400491730fda1eec0d0883d094a142c22b84651b090136012821d0cda16843b884bb00a217f41a782010cce00f41fd82db10d2225c3dd87c30f8220f43c88875094a128c8b186970d2a152c0a7819d033206843a586dd0d621c2c45a88b910a220ac2778511012a1db40268bb3039d0b6e1118025043a19b42d08771097601442fe834f009600f401f8009054a0b6c1cc879122c634ac15083a3241d0e662d087c310fa1ddc6b64223804a0874336877100a200f40048223058e365416dc2c70bad088e01285a1097617f41a782010cce00f443488970f761f0c3e087c70fd620f43c88875094a128c8b186970d2a152c0a7819d0332068436e874b0d62353418c831707d20e0c8ad816f0f2a1fdc401884f0eea21b435c929d09de0b6c2db824b0197013c1134051843a19b42d0804b0cce1dc425d803d007e009400480510ff2088c15c8cea80a3087433685a10096199c3b884bb007a00fc01280090196014467783450447088c10b4051801200fc01e804b0196087433685a10cce1dc425d80250016001c028821304471eec41e84a50a16115c67b850d19f1)) (q (ReplayFast.packedGroup 6 0x10c41cb82bf177a457c1378573287e50dc01e91c1010e054414f942d17e905463a287430c8a1d9c0a88052a87f2d0c183898ea87b50d47ab543b80aa13faa1ccca70a0d50de91c8fc508665074a1ac2c11b8d48e66e48f4f85823d824bfcef9058236ea4b4c969243e0c1c4b24431977a15cc2b884310b4e25fc323848108fa50cc7a79238a8672d0c9ecc2fb15c125fe15f897f08624f642fa5347a68e0bec1828a50a8632d0c1828a6288632ef4218943104f615c4a098b4328060b047e2808f086e3722a18c2fb04f615c4a09943328622b82a19c27b05d250b2a0ac19307792e063108b80976b3d3c7b58bb51ead10c62189415177950be031823ca82b50545378b4313ce01e4a15cd0104a23452a0ac57121ce5052218cbbd12fe0afca15830505f615c45318a51285e07f421894318c3a500aa17c2fb060a50a4528542ba1ce50b24bfc97f17795056a0a8b42a2b31acc8ac88e092ff25fca028bf4a82b504c782d41528060aac78284371e0525fe18382fb0ae615c4a1594050c8e25fc240861d247150ae2b8942aa85b3f143278f079e0e0aa46e9542b860a0bec183896512fa263c13d941305d2500c32782ab1e09505668b82ab1a0536f616082ab1b7934663fc8d18a7e31d9c1c8930d07bd366e346821d0ac5360e34693448ecf07749f882ec8303360c6cd84331af504a6346874b018a153c0f986d1114e22743ce883b039e4e44436816b02de11dc07f80990dba0494094806903021d9aa08c06109f210ba987c3a506494c3698681e3261d4c363a287430e7e07a49868376a36b07d48da4bf597ea266a8dac6b3029a1d4c8da4431a82210c29a3ca6f05ee2bb24b4d347243e25a28dac56310c61e643fd88a1285510c632287450e8610c48da8011282950ae1ac816b06761b42a08c6450e8a1d0c27c8d7f0022036ca0854298c8a1242a13c12b0d1e0d52a12c1fd0921508e3a5868d0da14666359814d23314fee3a993f583ea158a5decab3177a4fd49b293faa843055419253e1a7c22ad2a0fc07914854fe679993f91a1150767bb8f6108663d5a9fad36527e9506e54783851375506641d88a6a82f09d42fa52c7829a4a3a91cd239258e345aa0ac06128234a348b882eca81b1d143a1801100a65034953534f8c322afa5ded34f0b4e0afca0385730ae217d45de93d90c8e11f47a753d984e209d439f87da977b09c413a82430b4a038c2b9858f0ae21cfc91c8d171ef63be40238bbd086a3d8424087db0c8d2ef65488abd0d1e2ef29a7d40701c615cc2b893d9072e090c13794151eee3bdc8af8f5f1ba2013c2dc94110c8e11f49a7541185aa50441135415a7b2501c1cb85730ae2193c6e994150c8e11f460a5415a2be3d841378ef9009e090c07182d519da50463e587e70615502e28092dea7b315c4a05864f1a2a504413d94131ebe2a9c21a8f550b524f62a09c48100c610b2a08d40b0c9e3454a07d3ed137550361d4928ca817502ca0784812819503e13d85730ae2191c1168d7f281b500c553540b9eee345c1348a450bb62ad2a04c5010851501e9b994058c8a1252a01cf7727d6345a952cd0712e126de18089b6a38300248e04837a54a20daa00cd19086a3d8a9fed3fd1ead4fee2d293faa7ff01245de53fd84ee345c21a8f610902018c8f853fb9e7e3d0479d8c8b0dfa2ada9fcc4351e694fde26a8c3aa7eb3cfc3278f3ca7e72aa4553841715594a5e94b8562a7e30ea4050928ca7df0ea415053ed948601e455353eb886e3d829f4c75326d14f8e9f19070a7cf04944fc53e58716290a9f1c46b1c294f861be8a9a9533186454c53dfa46a158a9eccc8b25a14f5e20b84eea7a7290c17f8a84a78f05ac0e381a6a767117423b50ada15a22928b0d161270b078c07d50c1886e10e486051a78dc2469a544c30115111f6e95380d501f60e440e981f90fb60dda935c1ed24d54dce542830112dd4dae08a84b8a53b14bc1cdc44521e90afe1cd82bf25394da641f8562a6cb2ad49adca8f071226ea4fec12b13f90afe15f85a50b523d542358dd0a2c315cc2b88745232603ec65580d50c8d0afe39d87330e2e0afc8b053598d661b529a7c4651ed14d36081875e857f0afc55982bf25a145868b08f46a697064c290534980b247c29a3c30314dd45862d39160a65725bc1848a42a5ff484c2b152f595664b4630c8ab6a53b0e6c968929ca5bb2ad4521838b13754b462d28f76a53b45a494e52c7886a3d82961c75125854a7639d87330e2e4a747bd52c38d664af632986d5256f228444552a781aa0bb294ecab7156a49fe3468a8ea4e32194856c8790ca50e6e856839aa4af2de4586838913cd2c763108b1ca47f2dec5bc868d16190e6e8b4839aa44f2c3c2ed8b00a44b2b641e78af0a41f2de45cfc2fb15dd0e6e1cd85d11e7e099c521827f22be3d845cf85a91eae10cc5534b9f9e7e2e7c7bd52098e761ccc38b8a8f156e2ad48f6c68d230d478e1748646a3932a3c8dfcaa5078a2ada1cdc39b215b45a48564f4fa37e3d3c2328dc6a37f11ac22e8dcaa2c33d0c2358dc4a15b193c559439ba2d20e6a61ed0ad21450e6e2b991bf0b523d5c1cd8c3d23910e6e2d48f57073645848e4cf6b176b117c6e9439b9e9215d42b98c031e0e2ed41cd8f2ca37f15d42b98f7b237e30f46e98c159ed6118c7b94135982a04d28e0c011010d) (q (ReplayFast.packedGroup 6 0x11d40a8860104f245e404d82430ae615c49b2915f18f6122c32382d51ae2193c2ed907b158210cc20b907328162b1a63dd15f04f20864033873f18f535c62b9858f212638545fc87bb0fa60a1c2328fb121020ba49734c7b93762ad455887510bb622c499b8a9b028e142428384ff194e13542d546018c022a9a635cc7b20d631ac8394c7b98f6446c70b4c7b88d63892637c619159118068bc815108ea026c041860126ca11d42d3917901c6090c0a8858f18060b5418587e50f7a084c01c80311c19300e8bc85730ae2122c323460184e6174403382430e7e08042bc85770b1e23c44dd8ab1156a07d43aa93430ac62a6c43183750f32209c0a3815d225e05a421f9337155a024401a8c55083a13b49a687ba8b77084c3df87e70621026e5598aa722f220942b985710c8e11f48bc85bb013611d412181510b1e458455a85db110e169c61882130c0246f2443cd991b0e119466f45bba2f216ec412c64501aa505a40dd3410a1116ee0a8858f08ea090c0158213013645e42b985710c8e120423e881b04f6169c8b08ab50b76180486488ad1c55206e23a809b04e245e42b985710c8e054423a809b22c211f42c782430056084c55a85db0c021b8672886c9a1f2118c88446018bb61d448bc81eb0ae615c4323848b0f760de40a882010b1e183c4788ab1288a4da22ddc4050b75026e553917922c2075404d860108ea09fc2d385730ae2191c23e844b889633546bc84651ae1112e22591b6813745e48b081d50136180632294168137054423a827f0b4e45e48b081d30ae209dca0985a50e66038c2b9873b0e7e191c239847d0136300c14f801104820dcc1d1871725a2482204dc27f04ee17442d385a5013516ee21a8e2508d6117c870444b88ba119c6c2409b956a1d4410c82430402163c312802b04261eec3e9881b104a194c44588870b7631fc83990dd18f643247dd86c9013618048ea886d0dc2112a2ddc3f5086a32447de907b192a43b487086c90c0216eca32886c904b163c121802b04261f0c3bd87bb156a1d44312860f28be2094024807b28c641ac635c46120dd209640d87d320d242f47db8c6f218631ac41254658cca1ed2412c6c90136475421d844b104a1b84436546387122a3aa30c4d909fd517e21a845d08ce437a3cfc79f105951760c9818b096d516e36b834f151d516601c80311c554c66470931926ad515e71a8345019630be6178214a8ab05741ba5453886a38d2a28c751116151366ee944d1c69304e60987baa89f004c043480d901a2242a26c41b0832089aa25d15f2893394471584331c69511e34586d6a88b1ab435787b4a887394467084371c69510669682e91a4950b66cc90d9086a43a29f9c73b0e660f6438d4d29805600e469453bda77a1efa8bcd17927e550960fb8563226744cc07640cb8b72032a9f9d40715654c3e03a896ea1cf08ac1c850c79c4a22b487c90c708ce43ca71fc117261d11d60a884750576379c15c8afd268e439c3b38ddd05720aec6f393470c8a451c71f82450e762994222851f14d511d65598a4302a2096c12e8259057e4f4c32280d5282e11d43a88ab488eb4f4c322849122be2a9c5548625284a11d49f9850115564b7c20385f5072e41c2a12caa7087e11049f98407284314045555417a84a03ea23ac825104e20cc44584750ca6119422e8e330b4e388a82bc4170bb643a26a9d057066e3b8a67fc1930a3d1fe6a098d2d1f7610d47de41c18ff233fc19b8d52835f06bc0e081b08ca31a343a687a90f5a228445c91e50e1e1c9c3285405806a084a9fec7532095070e253937a82e31b5c453879d02db05c40e1816ca7034e042b1532b838e06aa5dec2bb1bce0ae45de83a31caa0ce470351af8a0204fa5dec5750ae60aec6f382b90542395400c8339064a381a57ec2b705760ae470f49698a7e4c748d781b08ca3193c36742bf92d24cac559424d885a036c176415182a22ef457e8dbd177a194415f8151049a4ff40409405086219148a385a7176950362758506a80b10c42b9857104f20ba4601864704820e8c8b5848b0a0d4ff65de9179a80a2fd289cc5770aea1cfc4418375261a50841b8498393a20c1c4c18b2a9e0f0c1c4c94b2b860e26724bfc18b0d5109363288151177a0afc39f8969268e03542188afd21ce25fc12680f9281a022c004928d07460dc44f7c9b314be0dec52a426784ce093477b465182a219445de498392920e0c1c489828ca315c44f7827704fe17442d3808f0862504c1749239286610d432893fc93df25a48b081fd13dd2bf69a98f3e93df50a49a349d193ae2c3c57e838313a1275e4f7838906fa275a4f7cb2b06f627ba5facbf5060e0bec4be4dbda4ae0bec5cf89cb07122b62680cb73143e30fc5b64ced8716279a60ac265049a3402410cf771a2e10e47ab47cd94e20c145bc44319b7a3c1a0a8c431282e0542328c2c1227105465de82bf08620e5c137897f1f8a05441df85730ae21cec8af92390ca22d0ca1b85a90f96191c245847d16e64b7c26a89e7191614640fa8b7b16da18847fa47cb809e038c12182d519da1f2c3f3830e8ca32ef4218839704de25fc8af9239009e3f142da81510486019c1bc82fb0ca233b43e68821182a15cc2b88647139611cc245842522f22baa60acbbd1f8a193c6e9942d0c8a451c60a4f259ec6398419d8f2482a3) (ReplayFast.packedGroup 6 0x494c31d85732806023c8e0829f0861500e033809b0bd615c413d941328060ae4a214ac78e961a2c56353e381760f4c09393e2a4a725bc6f3c09b288a18eca1082f91396494c56c44319bce10c2a2dcae100ea03b43c2878310a220c48af8ae728b6517e2a0840708e1494e31d80b70c722b8c06281f30e761ccc312945f15e22b8403a80ed0f0220cc23b8443088a2ba492c851f24a61c6aa2fc63b0c722b8c57781f307121a34570807522f2515c573945b8a022b92862cd75238211548625421a88a26eca108a8ea18b435471284652189508655a809b0c7618e45548a8503e60e24553944128422adc3cd8aab28b31a74645479b80ea0e2406281f302561a3c203816d0f2a1e5c3cd8833108e1e1c95a84d308c603b2a10c07507121a34a10945782561504203816d09a6211c3cb53fd81760f34092853d035d4d3609581f50ea60e2498c868f27fa218c42f88a110664d3423c545385f22b62a26c127035d512e03a8aa6a88b4bc404d5441954e2ab4a14c07522f1502e3db86d0a7e302ec09293e2a5e318e42494c6398c622d27d9d2f1079a04940e481cb1f654f8e310854727a706bc45d870e9633049458c53738ea60f3c310868d0a761c3a9a6c067086e1b5c9a0c37904fd4bc60f980b3024a4bc298cc7530ac527ee05a89faa61b48f407652f78032004c07052a3a54603b291ad2350ab925a609281f307a225a4977c0e91909455e09283890ea6455c9ef52e783e6049405a8b18a57b026c31d9287a50e4af44b782f712f94af64b29287a50e0c0c17e8a84a50f290c17c8a509e4b05741bb4c85824a0f4498e853f10c621843cc91ad02d2071c6424d198a7a0f3409280bb250e06c258cc3d112d1175e97085d694571df467484370381283658c8a2b14192c660928127163128ae0958a2a9527053c07249fd952627f44fb4a93824a049c5494ce783ea158c43091ad024a4f7c82581c701d2069a550c22b04f129fe3a98a7e8efb339c7928aa11ef101f63be807c8383070468c52718e0e1c9c368524d8bb64b0a904c653256e1b5a550c33b069e3caa54fca9f0a022a828eac79d114e4d6285ec74f0a6e48ea470cb650a022d6a082c52b088a4312057c99b018a153c0f98931125a2c9485e83eb029a23843ca879b0fee20cc3ba878706b211dc23c8105013203b420d80cb015e1f228dec41722be45e442981c5107211e28dbc125209545ee0fc8caaa2f3053c8af917b02dd3b360b88ec508663b32601c1f5180545865fa93728fb70e4413c447588ea1f6a8afc14f2125455e0e388c0a27305341ac477980fa1de43b1511b83e20f1c92650e787122952870c753100142f64cd8b252632279a849c4170d6213ba840c877113d20060fa8800a0f71d542b1506b8eaa156a792cce71cd133a66748f249f6707b497b816a9f631d4495e4f4d963e2c9c57c8b210bb61a3c20390da9bbb101c2a181271d7d361e13d822b1ae30e4413f4d298bb65142693cbf526e62aca617d34727a62aca5dec3cd143d1f2e21c84371e9911d617d8c7b1b0e2baa116c125035d05462ed8c0281371f2c4ed815101360ae415d8571045a349c322917708ea0adc70f87cb289216a45de89cc88eb15c411684751a4e19148bb82d500ce1f2c0a8809b05720a9c15d82430b1e189439f85d10b4e09d41398fb113ba27a44ed87510ca6222c413843f082e2784a2a8e1728b251348928c2e9a4f1f2c04d882593ce1f6e17d89ca845b054423a809b05760a9c3e5906b045a0ae415b91790e7e35c43ed47f98ece07a2116c64504fe09dc2d285a7043208b41748fc7288235fc7d987f926fa01247de47cb8ae241ec322815108ea45e404d82bb0572349c694882522ee09bc13a8ddd1ca21f2c71a507b88ea34a483582750ae6349c0a8809b05720aec15b94331c3e379c14e83a31c0e512c2d48e5506722c32835c15101360ae415d84750ae241ac13d94332826510a835c5730ae2191c0a8809b05720aec2d3943319c238ac24094529a53349c0a8809b05720a9c15d84751a523ec46b882789f6315c43228fb122ee0b54121858f0b4a169c1398ddd1c2e3954a2c94569f6309fc13b85a705d21fe45a14d2982a234a404d4e1582ba141a694c2b9057636f470b47f98ae21fe2693cfb11a52026c17d815105720aec15b847522f241ac83d8e150722035413d808305720aec15b85790aee1d143a18e511c3e489c07c8767177a4fc40f4930d0d3a055469383dc9c2b026c17d8e1522f141ee04d82fb22f211d48738e14a0d709d470a82710e7e1f6e3ed8e1e9f63054404d85590576361ca148c7a9b0f07d43128c029a53026c17d815105720a9c15d917908ea361c69482791ae20bec70a4d298b4e34a41398fb123b6385a7dbc6b307061b527d8c0830af21cfc1ba81db22723852694c0e30486163c13b82191c2a191411682e9045651046bf8fb31a523eec8928fbd042a012421a918a9c2b15cc2b8864709162baa6c3c2bb0c4a07d460185d104f231ec6b8c2e91bcd31ee17d94330bb62bba601c75524e2158a563c5410e1d1e7e977816a81372acc04d8aa68c03455c0b7409b8136180423a837922f2019c071824302a2163c4dd8ab50bb62b1c5588c0305aa0c2c3f287bd042600e401a84410f3e05b2563c5db0ea20de40fa85632096218c450945a95834f8c8494601954e))))) (q (q (q (ReplayFast.packedGroup 6 0x7b491d886310c21e648d6932b02d54c3e29f868d1bcf379c91d527f82e61482926c42d187548ce5558ab501361a94547868f24662ad4324809b228a2a9c2ed840718de436a919cab50d1e04ac324809b154e176c649cee518df16f42f64acd8eaa1a2c29b89c30da61c9c3278704958b052c2ed802b23162e6a561c649280d2a7e3208c92940307cca1449c38e961a2c36846e18dc218ec55949bfa46605a24b9c15d28f230ea0a1c7450e86050a47cc6450c76125246ac3d113f11b8631d8643013649fca3b89730bda27f432288f9156a1b844de85db11aa26fc47b89c90a021864214946f138523d62568e748dc318ec25d86430bda27f43228751154e176c9ad850111ea19143a885db0c4a2a7c561864504564a9c8a38c6f0dc123e69268abd158a026c321863f11f218ec2f6873b081a101c7d8864f0a0a43542a1852b14022b342578e74a49b026c206863b0c8617b455385db15563ec620390d921a611b471448f7a70e322a47acc8b270e23d461088f6953f176c3a88a9f15871ac46108fb10c322b0a54fca9f18de4932952c12d016a36e24b9c9bb156a1d4495285db0c8a2aa4a3b935b261e2aac610850128fa25ca610cc2122bd51f60f99440a61f2a3c9ad87510bb64c3c4e0547b82561a3ca0554798d020ddaa3bc6450c7612429f2c22b276605748bb837711f630ea9d9c22b04f54ba620183ff09fd2e965d28ab491f7083420186810b19220e1158882900320049a192e926b123e647c88fb0b1949fe31d927f156510f6203843ca4ff2a9c3228a431552026c31d89bb00f2177c93f86430be2189455a93e5237a2ab42808aab072e10342039070a4ff26ec55386450c4a290c2ef807915622aa40fa875520f6300c431885f104e20cc220927f251e072c9d94f5f9ebe10d47aa4c218d62213c6105475895214224e0c12b138127f61058209254d27063478170935327f44dc89c1025a26a236bc6750d491b4e36b87230da53bf635886d484cb3bf4132936295b72b6c578547395c20be44c7547193320be4575546f882e43a2a2fc74f0a76156c310873b0c4a217c430883310ee4ad493d8ee90886105ca2f8b6e8ab71d3c2ad5373879e51ba10ec7530d1e14d410e52e18ea607dc578853b25c24dca2adc53b0ab529e6347868d14f151be29d92398ea61a342ad8de790c6218445088770da2106e39391e481371cec399841b2472026a0d6c1f10359026e04d8de71c5f123c284441b9c5e106c4f541ad8aba218405d91ad035951b604e829ea8d72ac45548aaf269b07d498c93091dd138be04d8de7091e38bc39d87330a1248e634e87149c5f026c6f3863b08362b3c2f5848f0c7238bc5bb81f516aa033c5a3862516fa4c64431885f10a220cc8af8ee924f62da45b8841516220e248da934d165248e45af4e2f813618ec5784ac9957e2b242844acf956e2bc417b8a7282ff05fc42cc8591dd12b2639d86250e7e2b5c5688ac30ea607d42b1886310be2144419915f1dd249ec95a8ac9159e105422184a70a42076c27f4af7829a38ba20dc09b1bce123c20d47098dba05ec38488bb03552b6e56d8af728d31a445874adb8d1a1a2c56d483590ee20d2a33caeb05ee29b2a2fd46916cd215610c8278883721544f2885508361d3c4f4853b0ab6218443b93731399212e2a0840702561a44a2f84d3109622e2a2fc5410d221c3a938c4430a3d2156a2f8b7528be2c2c04d945f0836519c5a086210c722d3c3a5873b079e1a349f88a1d0a12215445a88b910a220ec8af8ee916c639dc5b548558d1a0e243a592710e0e229c36e885516d6457c73b8b62a8cf517c04d863b15d5517e04d841b0c721cec312874f03ea188429d923b10be2184419887728ce517c5a28b53019e4ad47748ec708862dbc20b8b67161e51a61e7870f271a1a4459a946b16b9517e04d841b28ce1d3c0fa853b2476218443b883110be20cc43188510c721cec9b994690c422c0c8af92b51dd22c1c2218b0928da0af41e9945f140a39dc582546d958e4e345828aff28d7129c9a55469a6e62c02a33c41b013618ec577874f03ea14ec91d886110ee026c31d937315b108b605d822ca4e31a34938546593660bdc4e55463972a11e2a23ca7105ee2bbaa22c68d24a5508653182f715c1500e28392390a11106e20d8ab4a4ff0e145474d2384ba091469147ef8e9e4a3a287c74f03ea3b1a20dcde70136123c20d42218db608843f7441ba6b649fc04d863b1bce2a9c287824301c618e4324858f0c4a106a9f6c10318bd4af6a09917704f5106e3a589bb15522a1447688f106222ac495e80cf0fc607d42b1853b06ae3b1c3e3841f10be218420d84190e4e1ab43ee887704521ed438285ff05c94da626a84fea57b1d2c4dd8aa9150a2ac495e8a9a843b08742ad52bd83ea14ec06793430d663b1c21b93688a1f379c04d848f013618e43a58a4313762ac4554838b03ea4fb455391790bc22ab42b19343266e4da4431885f1536071c39388271142215c21f9447082a2aac61d849d094e2abc293850ea4a71d2c29d81f5260a1c9c20f5239894e30ea2ebc74b0a7607d42eb4ef784d2093c12d8ef69bcf50846f3899f28b2263c04d92bd0bd6494c31c857128060aec91c808f22ee4b7ca1b5239813617ac2b8806704f6504c7e28437247150866f39253131e1884a01c09b257a) (ReplayFast.packedGroup 6 0x1b6c18787e70f712b1e31d8b4316b61034310948492470e24586491f829e1ac448dc38928f50d56182935b0c762dca182c64506aa2b1c4fe8b4d060a23dc49b891b1232241c3a885db0a020e246108922860b026c31d82210c7e190c322873f18de103418287cd16ba2d14203861d0a0a4f948ed839120e50c1604d863b06aa2b1c5a68c6f03fa27f406a86430c8a1cfc48f91dd060a322c2828675096203ec77791771b1613fa182c2210c8a18ec04d840d060a03540a18b69192618741104c93992651d450a4c93824e150c76f4b699676176c30e8c971dc5247e31d83fd123e31bca3a8918969b2b1c4fe835526b624ac47b8508958f0d54110863b24fa4c2447b8221060e2cac31d809b261249f48ee864513220d5431f8993158e256464586751f1e265c228861d169314ac1cd4ac784420c1c4c9809b0c764c2493e91dd0ea20afc39f81ed024e322c56386850cee1b4440b898b132a08ac79247b78d62053c3db86d4958f0e244c24355844218ec32186450136324c1aa89fd28ee2d242808c6f08522b1c5be8b55168e2da430e9056958f190c3228501085218ec637873b0c362b1c49b8b53168a2d9c8ee841711ea43942978b6e958f191439d8ac71672246c2ed91dd221223d42978b4c958f1914280864308521cec56385db21d2442420b852f12462d8447a91dc958f18fc322873b1232477447a8b3f0a5e2b1a5a4c09b0c762d245be8b5f18de1034a3a8b469693026c110861b081a2d245ae948516892d2604d8c9306aa0884322863b0c36103463783051e9a2ce4a3a8b489e9b18ec4fe8c6f081a3d348ee891928ea247a7a6c63b18de10343a6863f0c86191439d86250e7e49542ed86530a0a222c9f288a10d463d348ed9358a4ab2cec3458541158e39d433a910c958f11441cd8b3e860b0c14533947528610d5604d863b04420c1c9ad86430c8a2cac4c88999133e186c1aa850118de50fc4ca842920ad0d561108307133e0d541e7898486ab0884183899f0c362cac4c98ac7116a1fcc34589850d460e24095949306a9324e110935b0c76191404d949913fa324c9f18c6f27e224dc5a98b7d1442477430d874d03da0f4c05d854724aa49a45b7948f16694fc611086430c8a4fc45aa8b470bb618742808b6928df10a4a3753f18442190c322861b0a0210a49f88a1b142a415c50b53f187a6186c3a883e5216e176c9f88b00a7c728745bb83d30c3628745bb8b7516160f94092868d1d6a455485d4c93a932035431d822126b619149f18c930f9a2df45108b5d0c36050ca4d4c93813608849ad830529324f8c06a863b0c8a324c5398a2316be2d1c0a1840d1bb9526e09385451dbd324e110861b01360f9464b813f0d463ad464983cf0d162c129f1cb75143a2ddc9f18b58a9330884183935b165626644cf89590ea24f8c783895903da267c4c28389024a1a3440b850113294f8e3a8868b27c5525e2ed90c6a92b01540af5437a86e0ae4a2454938442524615d82b91ca93ece2828c3b0cea322a059c07501663ecaa47c4ad26f548ce0f69232a917176c092868d02e151d62ed8fb0a8d71a34904527983da49e29f8c68d27e15106a3a84fea8271a6c284535b8ab251da9a8d35326a1230629e88c090030e0c400483fa6321ac441f5309925e0c1c468527d92660c1c46951bf8e7e05648b5815d1afe23ec27f509b882e158c984927a8dc345349ac4523841209da110c9bb156a148c370850126b6088431c848f12de07cca208aa895931cfc0ae8c3b28260dda561c57d0b06191a479c72710ee4792436caa9088a2aba370c5230442123c1108aab0c721b845428aa9151e25bc3cd8aa684432b0c55941758d6605341f6874b03da1fdc3ba886d26ae0d640ba8220917706ac45d91e48da30534359940a8a4726ec55a8ab121362b249ad8ac30dc2026c5428ab311de23cc5478639242a2aa42918aab237e3e3ca3545238ea607d4347812b102e2ab4a458aaf0a4648ec431885f0f32228442b816b0da2071c393927ca91712bc7c751bf8c7212b4a35509ba6b6426c9ad875315861b8404d873b156623bc4798a8f13f218d490a812528520efc1e183b715492b26558935b1592426e54791b515352b2656186e1156618e484d8ac91515426e561909b15661b8404d8a8f291646fca22548ba9160efca22509b956e07d4a4743b7863a0edc84d83b8a91f1d4c547930f13f152360c7829ea48b1d3c09292448f3f053c3cf5233824a1eda909c73b0e7e0c749198376900307d498c92131001522e31a873b030e4ccc1dc820b053e0c74a4548018ea62002a45c01d2429521e3a5948695872b0c4dd50ad8ea21a3430c90ad0d9d52260ed8144a90f07c49875485880e150486a414383fa050c04194168b0b16143235483890235faa40c1790786471aa3cc3cb154948ce0ed83bc95872b0c32486e1246615f42c1864709162ad455881f524661894284947f156e1864a3c547f8e761ccc34d8714a3ab47540b5538189b23b7a649c6491dce193c64952458a7e4caa919cac30dc248cc55a93810a022ab4553848b150a2aa4067915f172a49129c0cab103ea2ad49ad938103ea51fc6455381951e2ad455b868d27010dc6104820d06e151fe34293818ea22a9c2ed9380a8fb484c369547982a22a9aa14c53d2655501e39d87330e2d4c3e1e8930ea657)) (q (ReplayFast.packedGroup 6 0xaec7e18fbd086e34b2344c0a103d1185617b8ae6895b47ec120427d8b7a171c13e430585763ed2059c52715d102be11080af0166209405980af044212b4a3242bd880e277a0bac9cd13d6521c4d540b382ea02bc61780b3015e18549f9830f076d08b620b946327ad02ce0ba8221060a02bc0598b79161a36f450f86db16e502ce116817504420c1405980af091614045bc8b0d1b7a287ca198b5116ca07b4092814f22fa457a116c30502ea283411082bd015e18945bc8b0d1b7a287c5ad83cd0d1e02ec2a1822d24d61ea43d281cb0f321fcc45087dd02da509c3698067054e174413d866384320b9230ac17504420c1405980af16f62de45868dbd247e1d2c1e786150cc6494c5b946638a0250cc5b2848b029e1ac49a28b5118ae4f5a30acb0d16f60f3c5bc874b16b618844259432876f10c4110417582ea026c30a8937126a4854a3f83b68c2b05d458780b30c72088415e8b5316fa2d14247945f16e9175ea3085068bab4d742834175857a05d41db84ad04420bdc04d88cf11d61516a3f9214895b02cc247865d0c6e18e405980af01364af428384ad04f609fc1c883631876100c2a244ad8c6a18dc31c873f010245dc2568279237e0902256c39104de30ec0ae88fb06ed05d631c82bd0166026c39d8175076e12b449d893916aa288c90a848f11ea2ddc9a68b708a8b197431b863901361cfc95e827b0a0e0824a209214895b02cc1db809b044205d425681f90c6a02bc218820b053a0a7c0c391e9003a06e41d184e509b236b2256c48f143a28141e7838928890ede71780b282eb02cc24781748737049430a417583da065c31a86390442026c39d850902ea2ddc494892b0e96151c90a80bb0c4249a4598839b095a064c290914707ca0eea1cdcb4f16d611441cd4175844207b40ba80bb0a7a455c58841758ea6152404d8221015e0af42a281ed032e18d431c873b0c4a23dc29f923b10be218443b85d5117623e490a86630bae491448283e512022c0c57f9253019e0edc344817515f1175e39d88bb11f2485431a83890bad23e62018401124e4d2c48848bb841608344929415121d175e1f291db076e2bfa2a2c3cd08df0f4c58842bd857a0c140578aec86ab049c2a2874f26550af60578aef057a02cc05788bb013623fc47e921506aa51fc572435583ea4c6443188a110921e6429a8ad9071204ac347816d0da6134c21c8ae0857b02bc57780af15e202cc05788bb06aa02bc11085d703ea18e4110809b0e7623f447f8ae31406485429d862111ea4c645748861088a3fd441882bd08dd175e56d8621244a175a1aac0b3015e0d5445dc48f15d50d560578af10ea607b4110809b0e760f4c29f923b10c220c443b85d515d223f447f92150c4202ec23788bb06aa110c256927e816702bc11080b30f9923de29f936d11ee202416087ad22351f364a482f9139502ce05780b30f9923de1e9936d0fc744a49c647cd8442026c5fa87cd05f223444699215133e18e431a873b0c42263c3f1895911ee264c206948491ef264447a899708a24a723f1c6210176151c72647cd92fa08845fa863927761f343f18aea91772bc456d8ae5024e15149e947e395c6031457881f30c4202dca2d47cd84424eec9708ad8816702bc110809b17ea4eec3e687e315b223f447f92150e7e1d143a182c90c7202cc5018c8b15c251fc33a807515ca10347c7840715d214ac86240b3871202cc57047e38f9a02bc4be47cd844202bc9dd8bf501360be44c288d111a6485431b83890f9a2564645898f28fe4fcc33b86750a0a264c206898d061e2b24203828307223eba3e6d47f024a065c09f899301761ee62a18db28db71d4c1e6812528511b4629c92348c8704940f6874b0d1a1b4231fc549234e328a30ac6dd0a6605ec45d45d98d1a1d4c6f345d58a7e1d4c61f82c1263511d629e924a86ab14fc9248f9c860b02bc11086491b7a0884057830505f6187457787510c9218946458c7b0d0a4822182c0af04422e7c11082fb015e050c1828af10c361d44324862506aa4f6463d86530a02122c4458ae70f722b8a1aac22105f602bc578861b0c92026c57293d918de103463d840721b10c3e302829c860b1924057822105f62bc430d8474828719248b0410590c2071c8d681a8815f18ec05789e7015e4d6c31d86430c8a088404d88d911ae27a44f28c6f13b6176c0a188f70209050e4ee89db0bb627ac30d81050a0251bc4f0410593b6277c2068fb0815f18ec18286db015e27f4082893311ed041604d863b015e1b6c1aa89fd060a18fc3228221081a0c3c49b87cd17122dfc8ee84070286322c33a8f8f170a2e4422881048287191431d8b7f1712035451c81431bb90c3e31d8305013631bc05786db06aa088420689fd01aa038c31d863f0c8a0b54498892d12662d6c5a191dd0cc63ec42f085d50bb229bc18787e30f6a185447c81431bba287a057c3050c762de431d8221287e1cfc15f809b261249f48ee8923243e190c32282d50c4a2d444cd8075140202bc5b2822b02ba25cc1bb842d063a004406d928c91f32d4464586751f1e2db42288b488db7026c110830506aa1b6c47c47b990a2457a36dc9fd01c618ec321864505aa18945bc893116a224b44998b7b0a9e47743a5866318de2d0c563850116ca10a431086b122be105c42890e9192221bc2f085d50bb2) (q (ReplayFast.packedGroup 6 0x23820bac403015e059c0fc855b0bae05d22adc40302a2495c033814716f24cdc5b94151815e059c0fc89250806020c39d87330c4a156c8ed837916924b2c47f81e3225e057431f848b08fa054405389e5139a27a44ed89e1052215243a985db13b213b439689ea89db1ac43469391113a4e0a0a8d1db02ba051c0cb80670afe1d441c4922716022c2c5838c0303ea13b42b188630f32209c450816908824e0c0a88617006e1e4a47fc745195605d22bfcb750eaa07d42b188630f32051c0b4811f1b15156e05784030ab6122c47f939b0afe27a44ed85db16cd15fe20180af02ce156c245891111fe4e6c2bf8c21164e2b0456186a1059e451c86385db0c9e47b45a34ac1a44e2d4c0ae8391158115fe20180af0afe156a593c4030ab6122c47f939b010235fc0578b4512222df430c9449158623fc3508b0f059e18fca0e914707220d7c8c38339115a41222adc49102ce2c9c4f289cd13d2276c2ed8ca313d61a34a3e855a964f02bc20181670bae051c0338625164e4cdc6518b688baf035c0fc87450e86175a5b4cb411616176c5b44ca3815e30861ed91fe96d31d445bb8d2d28d52c9e057816701ae07e420180670e8a1d0c5ba8755251e051c2ebccab266a45c20b3c5d724ae175c0b389e68aff122c0fe817581060b3c169857f1f85059e0ba848b158623fc2eb8b270806020c0408d7f02ce2de4488806701c6090c05782a50e7e2c345a18311143e2d443f281ed024a45e43de816d16ca1e5c27f87f10a0244d43528b5b0d1e509c6dc8ba31dc92c9e1df91ff1925059e5bc848b11fe07f4033814703c6328c9cd89e711fe2b0c0578b2723fe0f5c5998b0d15da287c5a883e902f207b4092854f02cd2c9e3508b0d1686287c5bd923f024a1d2c76645d782ea122c05790c5015e05d424588ff08064e6c59385d712220b3c8a38b688baf02bc2eb817523fe0f5c0fe8c21059e3f0e3a287431922458490d4c21880605d40a380af0bae122c47f91ff07ae4e6c593891100ce0b3c31f914707220574a4b8a1516022cf45968ae1167207b40bc81250a9a0fa40b3c0cf02cd2d9e48882cf228e431a5a9c751244e2c045818c21160d25fe0c7897e964f05d424588ff080602046bf808300ce02bc4f48a211f86175c9cd91ff07ae43140f68b4515de2d4c59a83ed0a9e033c0bc8167029a053c5938b671876140489a8ddd16b943161bc863f859e181486245d7880605d42458083015e0b4c1f0857f8afe249439f82cf0c0a0a441d190c504de0e448978376873b4194327906282eb100c03390e902ea495c4f38f05161a2dcc8db8a1e82eb43a4057875102ea18fc4f289cd13b626ac6d685db0ac6218c42f88a11006175c16983bf07ae27640bc926307420e74393832f0d99175e6d689ab13d6175c346853f0d9a1c9c982463f82ea43a43a880af07122c045858dad0ac6217c401911b05a60efc1eb82cf140a2bfc0bc873b0c4a0a045ff916107421c9c28f863ea23736b43128151162105d68748751223627944ed8dad0bb6158c43188a10da61a146458174a237100c87480af223647fc1eb9128a2fb0dcc1378376a253019c3a2874301ee03e489481e922e30b3c8b0c0a1192144a63a88147266e2d0450e85db03da456c0b78b630f3a057445393591645446e20190e900ce02bc07b80f90ea21d143a182cf05a60f841d481e9028e4cdc5a08b0b16ee522c50e50e996ea3f0c6d68b79080627a45ba8067015e189439f875521d20de48ed8aef0ac6218c42f87990fba05a40e5814706ea086493182e4a1d31d5482550c59222191c2e38278887f4a5c21f41518c32054282bc26f0fb118fe57f8b09140a0fa431f4ff588be3b0a7e1cb0f13d204945104fb58c323fd27d8c61923ad3ebe735833b1e593e7629e8b849e9b19dc1914c9399262c32782c75316e53bbe19c8e9a9c5f0f5444c404d8b6601326f3c05f095936f61c49486945f14f42928a2e9b5b07c40fa89aa9a5b18645bb4ca38e8a1d0c8a44c9396f60f4450f4c918c0a0a8a63dd02d04f52e7e2d28c6e9723169c6374b89801249925c2c75526552dfe2e284289257074c9c248ff8ae223fa491c12513b5100e4958403091602bc4918605059d2da64ed949713cd175e4e689ab07a227aa2eacb7516160e244f244038a12141c49580af0e7e249416782d30c0a248c06b848108fa100c07d857703a607e42ea84ff0bae322c26a84ab008216ac5b48b6b85220f825b4c925004601941388231169b476c63544038e7e035c24080fb03a613fca208403153d0e6e5858b77143a27941cd8b6a9693241c49b838911b124ee48389370d1a24ea564c73f09fe5104201921482eb05d44f44ac7859e0b4c1ea82a2947327940f68a1c925702bc492865d091e1cfc283892b01f6074c97480af124a197431b8639257a249a506ca0324f6285a499cb0324f62b62493c5090a0e1cfca2085d5124e13fa495c5090a0e18dc31c873f03c60174a2085d509fe100c493c4d50b564852492c20b059d248e32389110b8e09ea488c7450e761d0c3998ed518de23fe2b9864691f328545a39487168116165858b09187e28122bfc57f0b0912b63a2873b0e861ccc25648f78c0611523fcc0d709210bae3a2874305d20bac3fc48eb8e8a1d0c187946d22e1017602e842c919f178453748bb8c0a0a7a36dcf05054e) (ReplayFast.packedGroup 6 0x6c60d880b30c722df4587812507a22bd40f680b50a8e49220d8c151133906aea0c927a82530e24358814f0251064e8a78c3a820b04144f28151016618e439d81ab020a2dd42bf8b0b16ee1a340f98389143a049440b8b6303fe1d143a18643164605741cd80b5036223dc051809f03d1041639d8151016618e40d58625043a1d4c08289eb13ba26ac4e680c50d1a158498e917513b2217c4f18833032649c423b4229809e08a2082c62502a202cc31c81ab043a1d4c224810511b623745018a17140a030c9b783890d1a46d4431885f1422228441993450da611e450d85d1082a13460ae8926820b02cc31c873b02a206ac312821d08921d4c6d68797020a0e2458192092616110c2228cff161104163128151016618e439d81ab043a36b4224879710ca1e1c43091ad10be14fc3a991ed261e0fb40618b032616110c08280b5271216140b9851e83372c0405a8bd0820b152405a80ed020a066c0b0877488931d4c90d8b11144604949bc88f8843b36b458789e914422df49778b18835726648748959133e2674a4389848167054405781ab122223fc32880b307b61fcc1ed81f304861d4c98c886310be2124450885719460e242768687126224b45ad868f0256087429a86d326f24f7c82587270d5e134c26881c70292052c0378595093a17947c7887b16da1d7c22485108d0f0e243a986870256252a276c73b0e661c6427281bc816719440a881ab11fe24440598ca311e613b47e1868d0e960e244a88b5b0fb601d4a2b4a9380ea05b24a8c1f30a021f6c59380750c03053c3009344929f11249ed44ed994624441808fc315be13b4343812b19463f0c346875107121f6c03a85db02e113b63a886250a021f6c59385db09d923ce03580ae816705440d588ff0ca2244447080b31f86328c92b868d11e646f4929494ba6f21f6a479c0af00d606aa059c75303e61cec1808fc32632218c43088a110ee328c1c4868d28462b349a286d30e4e1a1c560864f0e0a39dc05947f391c207ec2fb81bb22c20b2a328c0af0356308491a41ab82a223fc0d58ca311e6194409f8b5b218e04943dc4651835605443f988ff218e23cc48886511946054447f812512220e2405791ff0a020efc1eb8b2712962cca328cca3218e0e244708f050ca2339a479c15111fe06ac3f98ca30602431c09288f3129e04fc34387b9816a1ee24a7cca302a223fc0928911071202bc8ff83bf07ae140456f8b271297153454948f3824a24443a8838911c2412c0748ecc8fe7054447f81ab03e6244465183890fe63f0c649874b0d1a431c092894b102e23845608501027e1a8c9528b5a8fe723fc4888ca3071207cc3a88fc3218e1a341e88125102e252c56088e10a0204fc35192a50d0d1e5e3a5916e835705444cd8151015e06ac4c290e911fe489c48882a50486256409286510f2e26340bc894f13261fcc3d48543238d1fce34787990fe622840b5816d11e6509a4a7c15111fe06ac8748959130a0494328894f122214048ef8b52929f3e7447048f3958a1b4a3cbc0af07ae47fa328c3bf23fd06ae0a888ff1222267c874898513361a34913842712b204941e8923f0ca206ac0e3816b281623cc3cb494b871249123f1c7e32535251e1e183c51445250e4a889431296253c4a3852f02fd2dc65818b0114022c1a5aac1f316aa2d1c5b880c500ea4c325b8cb7115e12bce06280c315e549ae0f98b03160203149355179942e280c0f98a1500ea1e6c8bc8a190a02286a1cdc54716ed06c65bb8b0b07a204941cd81b10f5a22e428f91e503261b7c598527d8a8e2d1a935c075251605b40b78c97024a053c932c501160d49565808b47024a1d2c34683d10362205c3d48b3d109230ec280849d09a22cea924c1b10f561e1c99480eca48709fc1b1827a8a8b51642a2523f8a8e256220dc41b284548d60a890e9133624444cf8985084e18948ef868d0da6229443c86190ca546de1c891b6a4671a1c5ad522783da2562912c89d2845487e0fb9318a43727ac1c48b10a413281493a8afe96e32d547748b70a3ef2bc456c83c515bd47b63a98a0315e24c3c56c51e982a2124a8efc5db131d46f61e28b32a36f09fc13c80570959469e43b8704a2e304ac34884d0820b07d42ae8105246944ce899923aa26b477c076483f8ea620fa2adcb450ab6276a894c11b096d446e6b1843520e9426e5858b0115b22c1c581875303ee426a874c985133a0e244a450c7943e43161808a029f872dec1808af09dcb16f42f586350c7246fa766cbd10fb534b60fb93e8884f1d444cd4065884e0192651cb0d06022b62276c54d09d9300e0f68125278d2f463a980752522072ca1247db8fb62d0a5b4c7ad035d2d9e30c8af096a72654358814f13361d444ac898524661b52593cac113292386470899895832b9c1808b6491c323845b94911933a47dc5bc48ff93ce2f444a448e186022baa3edc30115c1156e1c48b0088071d143a182cf04fe09ec1c883630ab607a20a8c151091e100a396c3e105a518fe921816c845b033c358822c8ab70ea48b04403880603e407b855b015e0b3c1698e150e8a1d0c0f483a91f85175e2198ce88aff1d2c5bb455b8806054404084ad0cba1f6a0bac4331d41059e1e18b2c82a305444f3840302a202bc0b3925700ce05d46108b79091618945868b4316a22dec91f91bd28ae)))) (q (q (ReplayFast.packedGroup 6 0x1cb666682b119911c6667088431a2d1c26015918b0429121624291a88d7300dc26791908d0f371c21a8dc88cc71a048944651806a33ca321c59d042918fe2cd91b88c6f3f5c7ec84351a6516267fe9007086a350a156c2ad1f490ace78c8fa705624072156c2b31f520ab478d4585974a26ea2bbc7550d71158628493690a0d0b863aa82e08a7f36b451c42e18c3a4902141c28305c1144683d85db0d7113b62ed865889a33b5c2618ebe895f10d471944ab8eaa490223bc8b30ab911d60f692d688934864a4691f488070a3416743ff8a1212ac283439f8516061c1ea83ba85cb0a2c1eb82cc857b4c74405929a83630f6c8d241ab8d660df40a8c7531b3504163a992ff190502ce301847d08a101ae3a287430c0a0a8c8b0809d03d100861ac81c7073d00760fb8020802f1a2c29b9304801f02bc00e800f11b202cc31c89dd13d2041461089eb03f618dc31a8925139a272c03589d908060f1436f858d0362278c2978ee9106a4792007c1ab003a02cc0578c2102a20af41ff800f07fa15dc00b85891276246404386a100ea19740c042bd816618e400e80af020a24940fd86370c6a01ac5c48403226e16340d8822d88a204667128119115a11b423490c8835705440d588c9016618e446580af003a041461081fb0c6e18d40358943080606c42c641ab815e00740a8899d01660414610899f0e9623444698639132225f40fd86370c6a189439f90e9130a263c035868d03562e242018995226e163428084b113261a8c0a0812b080e3b120d8c73b11ea39d425785048337474c8f24105816618e48f4406b815e01ac00e4021816a11d200ec0af020a02cc4928635045a007401089ab11b2151409f819b05ca2e2489d89db192e0af405a8daa833702bc16983d70891008600e822d015e041405989250c7218d41728b89036211dc0cd802111ba15145018a17142a1e6c50c402181660414057822d003a18d41728b89036211dc0cd892502a20494010813f09a21a9464544d1824a13443dc8b3a89a302cc09283890c7218dc39d873315261e7445387150d0a1b4c2e891b7257a3eca010c54508020ff400b80211232021c09e807519ee33f422e8cf2833702bc4928639120e151409f913b0336156c5828ddd140911de172801d0ace100a0d8c0af01660414172822d124a24dc5108545015e02cc31a8b89059e2ffc20780b51c49066e29f8a04803b02bc08280b3124a18dc31a815103fe007446c82e50806163439d873328261c5200ec15103fe08b405986390c6e18d4312847705ca100c00e83790712476c8df909a803b0b9405780b302a207fc2018477045a07cc49286390c4a007450e8a17142a4c643a98a0110be4a4450d8833028e1344506401d816602bc492822d08ee05440ff82e50806066c00e83bf0c72189409281b116622bcc5a78b410a9e280454980e516c61e540a3883308f2134620a8ac883631d4c673401d815e02cc08289250c6e18d439d920705a2324400e81b0833728140cd8b0a880702bc20182d288ef08b405780b3124a18e439f893716ea2884172847706f2476c0ac8d7f0a0e3b942684477961e04945a28b3500ea4de41e1817902da1c843ca880324c60e82116c15112920b940a880af020a02cc11689590c6a2e24492898f11a6151409f913b1bba264a116c22d015e0b9416984498ace100a116c151016602bc08282e503fe249431b86350e761ccc2b08403045a1c52201c0b302a202bc2f582cf192202748e0840285cb02bc08283d705a508b646981b1a8261632082c0af0e5a0b940d888d9016618dc31a80af124a163431c89dd13d2189439f8449063a04141bc855b237e0dcc4e589e1028e08b2082c0b30cba06c44f489eb0e9618e44ee81050c6e189439f89cb13b6273434681ab13c205742808377027e1a8c8b592bd04de28aa0d5c41703564d12224c1b108ee26ac4f5839123b602d42a38e1285cb11dc0d889ab03de02cc31c89dd018a02bc31285eb05a60b3c14083a908920de413f82791396019c1724449816618e405782cf228e0b4c1df81b113d227ac3a589ab0e7613b44e6868d0a8e112463191e50dba147c4f14449836211dc4d589eb0166151c4e680af05a60efc31c89dd018a27a439386b123ca278445787dd089113b60d889ca88ef05440d88948843b021c13d41b1836205440828959144228141c480b30c7245e20d8c511036202cc31c86370c6a02bc31289250ac20f8410e837916920e248ed855b0b1a2c0c18e916b160e457c20b8853107224ca10ec0b30362087423b874b020a18dc2888561077e18e429f868d024a16142e891b7257a13b22c2c1710da601d407488a724fa2da229fcb710a7e1404206456185a602ba29fcb0116e2140409f8ddd1609144623b821d036207b408280b30c7218dc05786250bd60b3c16991b7257a0a041df8511018613b41bc855b04f201d4172c219016a03b494082e489db14fc09281ed016a151c27692548a7f02d4935451195b22b841c48125016a151c276c0750c7e06ba23bc0af0166087439d863905a60b3c8a383e1016a0ea428f8b54843b06c423b874b02a208740f680b30c7202bc39d82d3059e0f841d49147130a48fc34681250e12147c4cb447782a2267a224c0b3015e189439f85eb236e0b4c167815d07c20a041d1866306ed08764cf83d11309) (ReplayFast.packedGroup 6 0x1284207487ba3e613c443d8ff7a3c2414243dc87b086e40fa43dc59123e613ac794903f04c621ec9d746238c461f0a7f9c76108413f6623692df1a993a4619c834b069e3a4274ece9d066e0d248194e9d9d6e0cc474e4fb384560bca0c9c19322d53ea65398309133d3df616b8286942728144a38a128aab155495c4cb78a76475a63ec48d228d0c9e33d8326838b0574361916b06ee03d6115839681df03bc0e280f498ef0fac0a687a2974308e45d0824f1821211e91d84d3108e2182353c33b1e390f162b8857d0d4d00861e2802098e31d549664689853602743444247848e092469948dd91ba3df2622c39706e930ce2c085790bd9304e701903d066e3b125f4c57b0ae617b25e9c3f30eb618ec3a349e38b4e47e23e4d2150cc11cd64f18fbb1eae0abc71542278f92089a155c735059e0aaa5b1c47b26911cd663e83f307de2ffc39a42ab98fa0fbc15591e70e6b2d8c63842ab98fa3114619873505560fcc5424bb98032002409e4b6388ca2f4a39ac23905ae30ca102cb631b46068c6f741e7840a024c3af41d983b22ee40f38c77277e1cd20f3cbe908d632da0ecc06703ce15440ec855701f6124a5f5c5a117d620e22f3c103098e199c252437d8b2e098c5cd92af0bcd0c56609821280430df418a86b30dbe48943fb880300413e9e0fc81ba9f3b07c492541918b8210a20c6c19103193e6e2d285ec9f2f4e2c01a810123a13e162e093cc9f0315d4206418d831a008a7b7c38322b13d7e7db914d1631190e3e286428dd71bac377858c9ea300fc89d4f238b7e1aec2c64f07807a4ab2782c4e3180d2f1e1308bc69e030d3c5794efb8a961534333849e8fbf1f7c8b14c5584c2315243dc8230ec21f1443d8b9b0c3a2f72415c1f300e620aa205c0a50815345624680d522a2018e0318d149d9b444c1204e039d9a0d3c19c8e9293ef45140dc495793ee25ac05d895693ef02d405b89f693f702dc4fd4d0f9b9e0ce470147cb9a1e1f2c7af4ef792c601d44d84987939e01cc4c34d158b9a10b2687cd151a1a10cc687494580f201dc4a24ee5957e2a443468abc9daf0eac9904ecd9cbe0cec7914e658c7645446c8cd9105dd38962bd85730be5378e2d0939e9bc31a2ca344d9ba28e366c22a4ddda03240342328df88cf319f433c87469b831aec3a3867d09fd366e06c882e9b23036415046738b8608fa338c6730ce21d1a69cc271242d349620685a72459348e37483bc9a3704e409d92229a0f033c9004d0383e64c8a673cd9f067637025c1c4fd00c210ba58bcce714dd28e651c8b0f0d222e0a51cc68f0d162c5a50bd2331325095650b8a3904c209547754b7f88522dfc2e4874699273b542f64a79992617d253bca7914ed33fe9c78b468fb71f6c4c74cf7a23641f2651cca31309339e528830112c90f9e7c786e707ce1c5266bc2db05e619145bf4a81897a1324882467f8cfe008c911805705e529de5878a770d222a0252ec5db14b9333612282591f0902260068015011113b63a884ec842b4204383412f806a08548ae812e9997434c26090ce992709dc2e185ec990717042f64c79a87e25c46838aba98c72aac7838b5a96572ad45958b7898432a9c58083cf168d30162be805c9803132c7fb4a179fc2285c7854bf99ff2404c2628e86974b00fc2074b878c0e11425b8c73b0e5e198247ac73b0e5e04dc33045118ea2144209bc5e90bd646aa098c5a3098a040c9d6407b81d20ae447a807a800304dc0008130841f4f6c1074b6984e217d23b7c75503e21dba5b1c1a1034a39f25aac7550e9e2dea3dcc7b914d92d4e2ef8654969f194c95b86cc9693168463c4951886225422e3c6050b8d16562d185948aff1d4c2bf4b3583e6489a598c7511e092c661c1913892e71b0c4b94af58c6249ea258c6bb09612bce0158c00959b16745fc4ac98d865152562c5cd285d107e3a5841e95833f847eb84331fb12a4e02c943a8aef15dc83d4a399f02091c78c4a1784963df24dfc1f5137d283600580130115254677d89511bc20abc6fe49e393c60b1c15a8f0093c7378c1588dc693c3003400a808a93bb298c5a182ff15c1234e02b88d293b313fc0ed851c926314c429e8b86915b24c44568e6c9263130c2678e6491671d54459906a920f035407d48f99262241c13182491f2d11de3aa8476908723e442145c78b8e478a384c597086e012438449519df60ac46f046d183e2049c368494b9a86098c78d472d8e5a0ad41638d0291e723cc7cd8f7704923662479c8f31a2e092c69248f384c623ca4a1c5c50902191a49dccd70866337a49bc439086a43aa499c4c9097a3642498cd211a26092c6c9492d9b7e395c0d08f16924f37441248dda9233332c1258cde84af374412b8dba920f3dc412b8ef4859b082c16648f99dee348ca1548f5a312083a447c88f0b4600e496948f39df2095c7bb48dd84be346a2cdc597221d16562cd85951eed23662cb859d0b464362469c5c70479232e1258c049193232426784c52115232683a84c720d922b62628f6e90af19a434b484390ae35044218d0490af215c8e18eea90af098c1248f8090a735041308d049087098c1258d1a9073199c34b48359ea2397c2638f58901714f43f9c1f125111fb617f89ca8f732dcc17f8aea8f3730ec2834797808e1fb23a1c7431a8234e42198d368e87401421b84391fe5)) (q (ReplayFast.packedGroup 6 0x32160f88c849e5b07d48ab49c18712270220fc1f5083d23ae30288ea926315f492640518cea0142497c54312611c261318708921f0e248da42538e5a3bac78582531a090c16182892511dd0b363a79292854f3cb416682a6879323f44688301125d0f060de81bb223a0464273871c859b0f2416688ef0782240a1e4c20d04160f2490c890e843b0054104800d043943ae47e82ff125d24e6298817e91b71d648d243d39d2e141a1e4c3c9054e3cb21e4c9391e5a0a94106820b07a60f2487588da9f4b24a40fa88d69e5b0b344774eff9cd60cb47964d238412082c8a949fd9a460f7200ec1790039246674b8504879323bc49c83c9121d095e12b8919199123f647e884f93fa082497e820b22a61252182c20b12a10a9e105884f054e37141548efe854f0a9c182484f84163e92390c12500e605b2387c1fb03711c3638787210e1911e620b8833109e11e439593d6a267003400a8086a19740f495350a186360ef283cc5c304e647f2392c4f105b503ae0f9872501d5315e77e8c57260540de19c8de2840b081491043cb87962c4258bc1f10a7a02d4899489b91362c5a4c9cb5b206e264a835d06b13cd359683c8d65086e428283cc435086635aa204c59f081141a621b90688baf304c2eb877c9ab335642198d5e91bb10d421c90788e5b091c46e47198e5a1c6264dd187241a432c2328e2c987b326c61e511b8ea2446a8b0c7590e3545663ab8660a29b07d49ef4fa39f5a1982751cfa31e160ac47f1417582ea3a8a89cc38507162c3a89ac0d51f6544a63c080eca237176c7b74c71a34e2182448cc711121444e248849b220b035c2434885882e2bd2222c445110907860f08746a1d7061c1da50c9835e07bc89a50c7840200c404a92a8a13707dc9514e9d8b46084a114c5b90451095613382549d2318b417d82e0924f3a4474e47b3829a0fac3d9931e84af095c1318926a0ab3dd419b90549e533dd4794832f1e75343e6878e4e9f9b3f3480d83391e2d422e31584aaa00b49d498e4d979c9e365c074901a9fa743f42628edc8803434c6ba8437217d0ff61fe840102311c7e06f871e9f3b1ff48a7811702893d2664586609e5f3b7c829833b221935fe30c8476896f1d6c916425184a201646bf84b69b773d6483a83431d890cd675a8f49069e42ea199c33306963a72199c3331cda0cd472c433386660d347974d7f80b2022c01e883798b204623f1d2fd1afe0bca289c7470a2610fa287c3cb0fc512de97e8d7f05e60354046425184a2023221fc679096d0b161ea922a84a320dc6dd825100ce1054287848d13ba26cc538875303ea0b1421f450f80b2022c1698559082a10b42bd8b8907ae143a6ddc83700b24ce46dd8ac5082a02bc1289081211607d4330848d0e9210b42b1857b10be0a7c419843114762bd45234ef38b921b0c9e6483780ce105477982511f3a29b42478a7113ba299441b8a6e9f3b122c24687b8906f176c41b4ef394a209466dd8250878f05e429e83c701763e7241bc83715e9289e292853d0a6a289a6ddc5f5091a4d22666c5a70231117e30483ab05450946562825108be3bca133cccd04ce3f4a22fc05908f610b42bd933908a909465628dbb1bb6117c1284ddb80b24cfa6ddcdbb048a40126ddcddb04ba36ea287ca5114ca29cc4d98a6d019e18c429d850e9c07144c2744c139c06304a840d081185d422ea3289ae9d8f033c3188ec6a09b168c8265081857e41f60578f80a0a34144586506b93660c244a45051930a0c2452a4f55a5fa23dc7aa45ad8ae616b27aad14705dd236633a84b68b2b23642ca8f570b223d52826c039250a102281fca7116f20c244ce503da5fa451a81bc30914cd2cde1e88b36a0671cec1774f938c120ee27c4cae505fe2d6a7b4cae505fa264a778ce6906663caa128cf691de209447aa4f6984ba09147c44ef39de609741228f929de73da41288ef2a00b09446e8489b91362bb417e899a9fef035c06884549fa7333477682511e79333612e8ccc9f5b18ec00748c78b46231a7c0c0d505e51dc63b8840e919f1d5c91642c58bb6233a15bc3bf058a0adc8b442c5858a3c6c1618dfc844308843304f259e4a3e044b0807912813e0603b8075135d3c96522897100e626f274bc6c31e4935367e983371d19304e6098f5893f727ec4b847e588f636823eac7d50fca0c3262cc47b00c52ece04f847f08a52ea62be85750bd921ee11f91ef00b620ba002c46b000a11b481b400588da00148a28e96896730e423d9137000e0024958842c800b11b4232887b001200145d49136800b001423684b309c24152259c46d10f6119482380a51f5a0fdc00284b31a9a169c7949051021216cc3dd8bb30cce3162259c46d000a12ec0248f290966316243dc00509aa21ec236904c90f73e0443d8049000a12ec23684e120aa12cc794487b88da40fc43d8573226e001c23684650af610b423d90469fb311ec2164f8190f615cc2368d4da736353243dc46d10f6001462cc4d5209921ee00284bb093a040c270887a9753411c61c903e8967040c1fd802f04020d3c08484b317521eea43dc46508da411c7949055209a115c33381090a163162250c83d09490016002800b081d00162508f811fb2047c235846d00ce3fdc43d85d1081a4f2c2078005209912867c08fd900ce047c236887b209a3fdc2e8840d2796) (q (ReplayFast.packedGroup 6 0x49261c189e4a48b027407052419592141a91fc1db12fe1a228c6c42b22ee13e48c681e8a1831aa48cc80a69b031cdc3a2866087770a9c4bf83ba9acf50b48608d79086636025e5cbcb13b5256e05d80b712b535966b28d67213148d68c981b6a467061c14d52318eae48ae0578660a4134824a29522792920c1c4f3522596e6287c0d68b6ca4470e249075221843208e40f4912f1d9919fe009867e847f07146b8823e8fc7016403187e2a14f298c181898e9acf429c21c8d66a437419c1a78e9ea4334ce4150521584ba096c6b54ae395c62992906c571048145a61ae93d495fb2bf48b44f4b868e3d2a904c3892775481e5f98240a403043c0114d4d8dfa1c0c7f846a79a9a1a9a8fdd1fb1ba616446e851fb8b2e167472851f983f2061c0dc51efa3121c528f6c343068e3c72890cf1d224240825e1cbc32715403e80c900f08c637f28f4cdcf26763c5a8f2c0a303d1478e0c6851ca3bf077c0eb81b898cf0ff428c478d98ce1e328e3c379238d477617e8ad8a3af0b3c1d482d29a9b0d3c6a64fbda6a23ef28e9d08703423842317c5a1006a18ba7ded3531fc53d9637e8bea9d9f4dec5ff4ae385ee2b8a6f2c2ff15e10ac6767834f1ec90abe33d83228317062c1588e35055e3ef2158c2b1058e379228ac51503c147461fe851ea39f0bf457351bf8be6389474783ef0545466e1a4834b1d193d860ce83e49e07370c79d81a11cb5062e6e48f61056a3c0a0aac18f0316008a08ec1550239462e0fc8c9e924f1704a0842a9924e0aa472e51578746453a17ad15705e9459e02f805b03d1318608d868118c14526333821ca26700bc0d09162a2530eb40f450a18b3e48c218bc33b062d3b6e267880f239e102275ec03b17ad134626890a11db6132475e50a1897a12fc76244d189a23b827e5c0a103d12e065c0934f15752e0630e8b809f5f115422986070a393eae1748c909f4b07a48da8bd69f43197c3a341d983b2462a777c1d9237d144e0ec8512887f076421f4ed583b24b92344c1d90d110c9e0ec83269b8307646e04cad83b232b2649c1d9192519e60ec86788ce307643384b7f83b22dfa766c1d91d9934460ec8d109d1f076476a419d83b2067233dc1d90cf534ae0ec9330993f076499a411583b20452640c1d92565014e0ec8052859307641644bf383b247ea461c1d911852f7e0ec919a97af07648a4474783b21d1a0f4c1d903d1214e1bc8d2b04ca214a4cac2fd132910b60ec867926d501860ec80610859196e3ea865a8adf19dc2b749e180ae09cc92e49298afa24a249ac7bd0eca2f72494c5750bdd19ae2cf866a924315f4352490391fe04ac50b4553800e4be20ecc55303b119ae19d866a91af0b4c167829307c1233601d813c90af168419c88569197006425c483f8dfa2d222abc0351195154e2ab8553107e1144466483f907e23364668bf308c6327a466c46d08c22f7a41fc5730aa6155c2299167107e32042368bd6907f119c2348bf28b1707cc89444c584c2097c44343c99f5e0d3c777421d82061314251408989aa478200ac903002a022410e820b12a2249479288cd0b15006e2368ffc802b006c1c88015001a474200dc209041a3a5c46b8015001a021c13d85d10792006c244893512423e9441f892891af0054006837923a123461a78e8e87930f2446848599d2e0e422f8cdbf1bd60ce46ff43c98792087400a800d010e162c2f888d7041a007c2bc820b001a2164486cdbf1e2e239e2368f1a90b301d442c8fab1a9a050425d8dff055e41342718ffe90b301d419c834f1f4239e40a084bb1bd60abc82691371f9517c603988d68b17083442c45819fca3c2c19c8fc8843b006c10e8581091224a22c0c01b043a18e4153858b0b0215e435087130cc21744104913304ee0de446881f7126a20fc106820912424fa474b86b31219160647390a113c1087610e88e7043a15e42c085f113c147460438522843b15e42c085ed043934c60fb80f090b3341498b8d308b0f3a3473c83391cad111642c84448037161c00d84550af200346bed137023101860308d7ca317462c0dc4f21a36a06e23eac0a50c160a7a154cf4b06763c8200bc1f7002d0a1e15487d5050d129608184a4a38f28444d58a1d100228828e1c19300c62b228dfc58d059217b2107c201041d44a6062814f00ea11e48944d7f8a7635fa8dec1f300ea224e44984eca36f0f6c0de44dd807e044426e81408dd718242c643fd87fa1baa791c3fd1e451f261fe87c8831b0ff40c6467f87fa19fa47ac3fd11e9346e1fe8d1aa36b0ff4964413787fa04da2a2c3fd0a8946ae1fe92ce92ff0ff44bf51a987fa4b2a54fc3fd153d469e1fe9386a3330ff49bb505987fa41628c8c3fd23b9462e1fe92e2918b0ff4462518987fa46aa897c3fd225d44c61fe91308d530ff4354402387fa008a2c6c3fd0b19461e2ed86530e561b32891d4912245339e6738dd4a2f30ba416783b6a2eb0ae415d8e2a8d4f1a9c78449e18412210c12189e0a06f19a481b50eb828a0f820f0c1df03c142862bc85810be511162978444978f43ac4734333877e0cca123c245048d24c62cb8bc685d70bac47544a9895224c274ec18b2141330601c8e9c974333045d0516f8c763eca62ac59718a92f4e27093ca8aa315445e948cd919a23f28abc3fd05aa23f4911511d87d646620d6c5250359) (ReplayFast.packedGroup 6 0xef437686f0904b169433886a0846b08d4047468799d2304c0e093ff0c1b33a46098435038107662e18ecc835b01740d681d904e64efc865811883b306b406a80fb03fa447c152805d03b202bc7c0827104564d448e389d1164602ec30e853d1c9904c60b18130835b017415284310faa06b417cd3bf023106b60ec9193054a10c43ea8afd104201740578be928da447c07d94171b9207f424380bb0a0e13c429081ac85770ba413b42b987de1d1c5ef8bc085371ce430641d980ba076406a921d22de09c45b741d980ba076432f82a5015e075c57e843110421d1c24785070d860e445b74235a2ea10d415c9175086a1a1c15d8e3483b3123c02e827304ea4d442838ac923b50176152805d05364ce40ec8431053e15cc1289421273608d214dcc45104a01740ec82a508623d3c330875b03b23114a3893bb00ba019c57e82a523821f34283829f05364d0c2bd83a3173a09bc74b82f8973b09e48b58b9c9e9f470445d4c45854a0764218820b00ba20946c080f9247e123c28380f703d205741c8805d104a03dc07c8d81054a10c410581d9247e07a40ae8b6e9277015c9034825854a0764693893b03b2209492a92231f7924ee62281fd15fa0764152805d0862208410580af07220fc491f80f70aca24ea622c50700ba0a94218820b03b20e441f8815d01f203dc91f81e890431824410460d8c1a1af217dc6f3282906b617d8c4480bb0a940d6923100b930fe87492090f9901760d6805d03b22bf41df82a5015e1984397875b250e51cc13f8379011e0f943e685070a1201d473b9248927707a4475c3670e8d20861d5829c8b9719e48f943b7968e026e580868d1689017604d911f125606b424781f9091a076457e82a5086251b4475857b0cc2017439882c1a32624ac283850909fe1364680409b835a076457e82a50b961b6c04d8635076e0a7c0048011226e520c160942083af075c0f280fa8b972bf415283dd035a0a9457e86db0c6a076421890ab0b951b6e330875707c9172e0d681d915fa0a9413d827f0b960d941f280af0339172e12084ad0b963d820d6c8211e9e0fc40ec8bf528664d1c57e82a504f609fc1ae836524aa02bc0d686db241e24ec1ee86e90e8e1d643898c3f0a11483e15280af15fa0f7c1d587470aca49fa0d6c2a503b24d1c13d882117ea464ca198afd077e12cc03180d70916447c1f283dd0dd23f1428f81ac9043076441094329e9f07646b8934685730ae47a74d0183f206e261fc4e314552ba62b9913685f72bf41df82fb1a02483c5758c3f15d149fe057875d0e8d3ebe5f98ecc9c473ebc08c4bad975a0c8a6e4ca1f1a030bec5014c4595fa0efc680920e927724ac88f81f907b2079434441d983b210c2097c597025d19fe35e8746895f1ce41d3837286db004433f43079e823c7c19d8e5a85834a2c11fc307127610e42574235a86e0b0415d8e2283b30db491687310c760764946823f03b208d404682e703b208d41b6922d251a1d5c3ad83f315fa0a9407c850702ba4a9c0f44235a5460db491687310c76076411a823f85e6078c6224235a54608dc0ec836d245a1d5c94e92a90c4218ec11a875b15fa3f140478269214e372493f82db074608fa954ca730606267a953c3a907bd37267e28dc9011d4a761b6922d0eae2bf415280d5223e0f92840ce1503d10db60ec82a5057e03541f98afd210207e488f92a7054a2bf41f981d9057e035484081f9223e015c99f929d25464ce476b836ca53b327c94e52a78ece432c952c053267e0462951c1d9251940ae79f902b1d51420684082a503b20afc07c80d507e62bf4057928d046a4cfc99c8ed706da07a41d4929da3ce0462840c2a503b20afc06a80fb03fa2bf494683dd072e0e8c926436d82ba02bc840850706da4a6e2b28746a52f451c08c5293a5121d1a6e4d28b086e510c15d8dc8a51b0e541c09350a5170ae41608fc527d6023a944c6c30a0d32de0fa8cb6a4ff29cc57e83bf14da2594530853b03ee4d82711d27f1b8d0c1e7118e29086e33520ecc307245a07643ad92292406124a79acf3522194a1626584d0a44b1344267910097831bb42c641d9860e233c0ec467f800e19fa2aac5550d7e16320eccafd054a0f7c1d4829707ca48946c3830705aa23f41f98bc122a2075406d8087001607625e0cbc11b0d4a062c182a0a4ff37242198dd08447142427484f30a0d005e0fb80170e4e088a924c99f133226144ce89970a4e48e2591cb2324922dd293ec1f5129113ee282856709f607a2378c6f10b19383e70b8e0f08c2384a93dc40b023149d633c9271822a47ca7facff51da549ae6d58db708ba36ba764cec90996133483a4ec9a0de133c8484cf589923a92360c6c11d8233ec21a8ec88d831b0421c843319e91b0667984371d711af636086bd0b19498e0c6851e860f4894183827926a208ac4c146078c0e1d1a183d225060e09bc993430784f608ac10c9225054a0c1c63c522784562dba4dfc9bf27e945d68ba943ca0570cdc81552259b0e0a940578f81178308bc1158bc116df476c9a841ada44a176c5108b6f035a2dd2410cfc5011e10e48ba943510413cd626784cd21a91ffe7998f3d08663cd2183c2a51656489c4c183071a524d5c0a6899b0ffe1e74681430793160c1c5925255961a0bec56c524da2d6141a17ccadd05f2262a925c1370e35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c35584710a7e4fa45584471817a197420c8757072e09d490e81f907b223ac8c9911f0cba0fc43ab85eb026e1d1c361829b17660f9c0dc4419891e1062223c071151d10661cb80bd0bd617a42e883790582197c32e8ab513762ac40fa8099077e0a9c9f486ab0572472207fc11f0d4d02f6396827b0e4502663ca8fec80e3235455b406d9476237c47189af147e293c5258a47148a0fb40a6874f0a9207d49fa80cf0c6214ec3f7914d10be2184763806d00e220cc3ba8831086a106477492b502e603fc52484430132111c3b6875f0ed21dfc05e81790a3e1bcc52040bd8ee602f49c884710d6a187c3d3472d81f20de41608391091e03dc39189bb15620fc403382c1156a1d4c99b904b028e07a44778a8f23524f9a391c21b0582290a229c2471e1634241278eec84b31f2c36083491ac9091e396824704b6096468e43c78146114a10dc7230436197457b421b84863724712848f091a1c8c10d892b1a420f1c5ce4d218486278c8214b9d891e3724121848d0436288c712925d00221fda122cb9d1a4209146894dc98e462bde160941b048637223cac53b156d1c8e121848d26721c8c485803d0f2a49842bd87f788aa04623cac7230486242c01e848d252e48a2391c243091e288c10d437f874e32b21adc3e523160f7a10dc48f04860b044dd8a9b154e2ac41bf814d1f422bdc94787950e461fdc1ad82190436487454250a78ce24ed26b5cd55214e3d1c12f8d6aa14f09841358d0a9aab418c79882631aa9427626784c7213927f64fe83e4a087141c3618560a0773864236909097e708e45f94fed956a2a3c91c8ab69f43507c4dd4f61a3f20f7a7a7d1b302312f065e089da9e6b063428d4ef5879a28124fac53b13e93b361f8912f004607a408b83769d4712d442e4d519aa2405a429c85326c537261cb93628d3f19c434f49f58a8e27d26a8cd3f086e400a69ac0371b3d314689c8c51070e27a2628cc51161d1aee35d82b898a30e2c4e648d38c76234a622c3ef03d130fe2658f3497eb13843514bdfa26244bc1c74bc187162d125b7c60905392bf62d4913695c72ba414f4acf80ba2f3c62882c71821288e1cb924093df0bec5c348eb87e20a74344860911d5265e1f8815d225245aa3b3c4391a851b6e7868fed04c634d21c7c5bf0d890b063b382c1054a075c8c9892b056e254410589970af615cc2c186051c4a1f2436d937f0eae447c68883df01aa08f41d1837710860e3c4f78fbc932f1d9c24782c10a0e0a944a882b7072e265c7de83a322d6476a4cbc3dd225a0a723b3c0f901ee123c16082b712a21d9c1f783a903d20e5c5118fbc8ecf254415b82c1054a265c9bf8d8107be233c3b34a239c2a0e024cbce252431260e73e834f1fe11fce6828f11086a3c3a1e6c3cd079e288a156c05d05590b0616082b6858701747ea8ded05863c2a15bc05d056e3c346f782c71fdd1f366538c8a8eef017475143e3a332447a160c951058203548b78391058203548b791db1f790c0e921839085830f8c247937f1b020c0c152848d1042141c284839102ba1d9c1d18e9722fa018c1608ca70f991d9e14e82c907bd0e6e1cd8a1c8863216428343e3860609d4152882103ae197424787f286070c0c2478d81054a082c13f8fbd01ee03e491f81e90a0e05748ed4303854a20847de91db07e21974247865f25250a6635e8372846b05349e49356835b078c8a582f2811f02849f7405d811e01741cb408f80ba08d40d6808d011e4d44853807521d108d611a8303136508d60d6894880bb2bf415284310ece02bc02e877704e20bcc06c80db25fa47c40f1827507c606b400a8be918f20a8414c82348eef10c415280af0ece0f8c0d6805d15fa4d444c1822b04ee0bcc8e081e317d21ddc1b742998b4e0e4414c83a310071af41bb476787c606b45fa43e380ba0f8c3b38273277e4bf494b91528ecf0f8c1f982a500ba02bc401875b15fa265c138915322a2036476b874703aa1d9c2f581ad002a2b3c36186bd05320f740dc8d1b0a092b3e1c8899787c6489c13b480387c601740d6880304e24bf4249480387c60a94057850716de1b0c97647f39f42141c30ac6c307210f8e02e861504ea0f8a3e6d18107c91856152805d0bd617a430a8431011e1f543e681fb023244f489b81b9001248ca3e6c50715fa0a9421888210a1239dc14080af035a005402e85d1077e51cc9dd87cd28e201d43a993fb0cbe265c431885f1142200c7db92671316263436182b88c2b017421883e304e20a943ea8afd10420f9430a918102321384282461587ba0e441d18e9687c706b461f935085ef076413b41ad80ba0bdc0d685f485ef0bdc02e921d0b8606b42f985a71c4a18ec24683c79b36046217bc2a505ee06b402e8e2508620a7ca369339223d0bde24781ad00ba123432f82a5015e01742e88afd077e5194a2394671b5a508457193fb0ea6218c42888a122be3edc30a83e3078e0bdc1c5807914064cdc05d853d0fe50f1e4f98a5f078e1b0c0ce8a6087c74fec431885122be185402e85d10ea622847db8afd077e0a9456783e307de2f0417b838b00f2280c99b853b01761fce0e387f29783297c92f86c30db21d1a5cec25b049e3bd2591d21726e1185630a8a6893a3136434146d58ea21b52378cd51208610d481d463f8b3e168c31f8f7a8ddb16943888c92877b) (ReplayFast.packedGroup 6 0xd3478e46f5815e0db461742c583f20b12178d1fd05e2230c14586f48b0f161c78c4c5198a226cc8738a7093070a2c1f047b393063c320bdc17b0f653bb63bf83249db71dfc3fe4e89870a277a2c3ce89069e407a07fc0ff0b0d3b1e6ee900f1d6711b42308df49a3b00e468e4de78bc231c45bc4dc998e229ba6e0d403072935f623d92b122ed19fe1f8867e9a6b216c3a34bf397e6287a691d20323ce1c7a676ca6f19da2de215ec2bd168134867c48a66806700cc69a4d1d806200d46d542bd857a2d1a1d9c2a307de1d1c1d98220857b285415e8b2c9a2b0164a414d0b8faa2542659c75d232d329e2be84b8992346441794c7da0be418c219905c97832f045314c718bbe176c5384bf393e60bfc50142f1a72a015c9c980d505e12fbe6f68fdb08c63f7a042c00b01092f9639f8376973b01b40464b8997120d241988e98971340c419b8eb2966f3a2478c83371f9d2c8e891912080f7096c03d42e180ba0b82159c05d05652a6630e8a98879b09d41cb4071879a01c257fc0371db52bde69188f48caf017432b4a9d909e4162462c84f11890c2e02e830a86230174188430d80ba0c324eac75313a9292610c8bf28f6707b43d942278406089a523c3f9218d29063a8935e80f700ac03d4a3f80da124251dc06d282d1dbe29e876e8aaf16d42ab4a33871626724fac34906963aaa4f0c0e103d1251e7878ffd058e37c249dc05d1cae3a2c1638da291d73da453348e39ffe3c3c1a78e7e891f263c17e8ae080db123c03648df82f24c7a46ac9e516160e14536485f870a27aa254c8f70231056690a8d0b04d23d1a036c06d095205641cb924c85330a64104836e90630b4c8eb83e08fdf2c8c2f9476d93b6049450a46eb859e1dfc151448d89824a14868406d891a056403686eb0eda1dfe16783a305a51bae25483968a471a04a2e914e8953056429183f100da2494375937f095209bc040808301f203dc1678ecd01424202254c6eb0a4631ec49586eb091a4dfc0ac837700c612a428385092086329c2d544a98dd61234036815926fe24ac1bb823104662494254806d02b22494375937f091a24ac1bb82330462018c16982cf0efe464c1f882c905260f84284813b1a011dfe3bf84a98b1a141c25485088eff0a5401183ff8a0e0ffc61d46eb80da24940ac852307e217a42f582710cba0b3c32f83d306c219ec37587468edb470c28345238a46020c04081590a0e01b4492916b059e12348d591c28ed30e245ae452382b212342838ac90d8608cc0368925238609fc32e85eb0cbe0ae2238cb03256a2b620cac01323e105660ac81950a0e11c432f848d1256075c32e83910a4617ac2f4806d04ee0b3c03191471b8216343f78241000e35f2238c195072201b4167848d277e451c5a6419582b20e4413f937f1b0205641c8839900da03e407b847124520a3468a819488e3476c1c8815901021da49cd920d04f10656238850682b30e040ac81951c4a24ac03689250a0e1db42d389e31e461582391c3d7054506563bf81598e461d5c036922d0cc22dc49bf8195125605641eb88312906004464882ce9063141c28484ff09ae46020cac7230eae01b4330863526fe360491680f905a60f5c1ed8b8903291f3608b81e88e471c8c03687cd03ae197c41885a7226e0b4c16792170be6002490e845f1d1d20c61c0876c817b034405e47ef80da0a3c91442ab85561fbc233846917dd1fbe659846b17c91f362468723277e01b43d3d297059d1dfe9df876d87221da603682cf18fa31aa391c06d05a61da403683d50eda0e04391477397a604621cdca3307351db6036876907de123416791d701f2451c95247698ed20e44429872c8ed30e44036848d07020b3c8a3872d04aa47f42b8939b18d51cb65388a5f14c229cc0108a548e4712341c8806d059e214c8a38e0f14e627d484786cf88ca41fa0cad339141a022c28380531526206c0ca46b5881e0462258c31f09620c8220cc97f0831187e3a5868d0d9d15fe648801109590f2e1e58afe8aab251c59b447181061aa4898811509fd0b3629d82cc883302841514245848a34fc7bf82491e2d0dc68809225219a134210dc115087d02f622f82ce81331d3c638923a80db02f4036875701321c8c10d83f1091e19749448371058304dc3a3421b8e460264160848f0c3d05663ab871a817b01b43ab8099017a1c8c247937f0cc20564a4185070f9a142205ec06d0eae48b403682c10436026424785550eae02f410c93d504722dc449d841880db01b490e821b05821ad4036921d0432123c04c821b058226ec238857e8d6b08ac521457f935e293452590e1147d155652289bd0aaa2ae2036c48f05822ac4246806d137607d455a8ab7150a2aa42bf93fb0a76217c7638833082a4ad4a01886c8d4f27845648f8480db026410d82c101c616144dd848d08e201b230fc4711375155655e8801153911c65588a9b10022ad2110c0f901ee07a205ec09904f21c8a04cc0990eae02f4391827104de1234031848f058208841c8836308e22a9a223c5550e8d026605e872304e209bc2468063091e0de4160839106c60d745538ab101320efc2388221088e445c8e44471a0861d0a20cd37f0cc208846f385610e8502f624780bd072e10643ab84710a930a9c9254471817a0de41cb8419072219741f887570ba20b0455a88ef026e)) (q (ReplayFast.packedGroup 6 0x3002016c02d006e33920dbd19307c606da513c1110a250d8e1b182408a570d745d74333944e14ac1994f2786ca0e42762c0ff160130160748dd494270c245a148c5a406018c4628c0505d90f8e09c813b07c50ec61af8361076207840f445558e9620aa1e5c3cb0aaa284a1e5c3cb1425191e3238746804f009c5f54d739862168410b939d10ad2a061a4834b1d8929d600493b68c8f292432343158b6a0c521d8c1e9076220d2516ca81219e12fc86d49eda216434c26190fc926724cc6b984bf1af50cce5138332934327b453a8073134114ae295854314591d0605a80ee888f1ce439f8741088d045e08b83229e473d1472e81a11b893c4656c8aef0712272a54ad1cb1af211b466a4937961e2a545468801137106060c08937218610dc86d4f09880e23aa640c9f3016a259234ccc8114461a62291c523249d3b367fc8d3f086a400a764c05d154d3aae3ab85489acf02747e5469999021a626acc5bf0339327e0878cac874b17241c0436f874a0dba200cd67047e11b42358400986f0fbc9bd8e80885310a4215857b186d237664f88dd1ab127ee4ad89fa945328a44b24e739ce6476a750c01b00ba1612739cac90a09383609b91808a2713cc2894e0584ee379a701c0e91ae9379e6288a529b9301749b24da180ba26ea69ec06d25e219820adcff11fde1bf47f5406582b6019206ec05d01b90ad62358d7481bb3a2c73982b51b45019606e80649a470f445804cf59d923a8467a8eaa9a3701d44dd4a11942226ac1c18a20813314ec04c4c9fa0e241a46ab4c7d83aa346c0dc4c2fa1223a941a78f3a94a7294c617846908d6423a617ce1708ce384a60ac6e907b92e764fc80b512dd2d568f585b7078d1aee036801517fe1aec9024a5f8d361a742c64a53a0e641bc2368e0c891f123c5314a3380ea26ca514ca331291288e149858c81c311fc0704a0d800e10ba4cbc5a71ea1254e9de8212925f333c0258d3c8b93018c2e4490ba09a4172229c5c1090d094e03684928437086c0f4424784a6114c1238c148b932b242148da10b920dd243dc0bb016e254a34cd2ab0b191a4e2e1887a84a309447eb45698d3215a434948918c3a3f8a32ac8910ca91dbe316876e918f18b425548c3865e3c22456d21b1e6120d6089832490631cfc99243d1968e0f4450a45dd968a17745a14527968e2d042938b3e8fdb36d419b8e04831f063c76647cd915a20d235ec28f0d790cce4978a28831f00640c781e885530ccc15446f597123d1a290c125059506360c685208a471c4474744d180da41f4617448d87fa14721d9c3f102264c4214dc73f05350dc62b8922e85ff3c8c72b425593661fb44f3411382261f32128c8c71e1505d610483631f49022e0ba808b141a1f5a045cb9d0bea02340ba803b14a62e74128848b01161e9c37a425182ea00ec1288a0d028109460ba8a0d119a023407b80f90076022c02a8c9f12160e5c12a84e509b2141c5118a9314aa4c1c3a08329036608820bac175011a4cfc02a8a0d267200f44858a53173a1bd4167825125be4e6c2b885730aea3bb41cb836f0aca140436282ff28b23e041d942ff82ea00f44858a53277e02349cd8575072e09545ce933f0dea0b4c50680f900aa3bb41b782ff058a1cb217fc83107c20fbc029425182ea2e7499f8a5300aa283401e890b04a24efc1cb82550ac2410c6288a550e621cfc3a08a63055e099c76342bd86e21344266848c82eb05d41c68523011a122c5298b9d057905d6529808d04a205d41cb82fe8d7f122c3d342ff85fe1412291c1750a110bfe8b583f102ba148c61d42f1a5fa1242165c2ff14a905d60468a53173a0e5c0ba848b057b31443d380af185e49448a38c6a84cf379c6e4417594a6094404683970a0e348c1658c51173a17d424882bd0ffe0bc435f939304ce26cc52a81750692049463e83db17e505d60ba8ea68d7f480c97e871f23fa102c35f881b291213fa178c397173a17d4529825118a2023469184910a0e0b2c033875d05e24e4c3dc826716aa26cc9638a5e85e34bf438f82f123fa230c2b8857d0d42380a165c0f901ee0fc48b5815d1876265c34082211c7e0b2a15ecb9d0922141c07c80f714a609444ee920325fa1c7c140828b132e102c8fe881b0d7e13fc0ed8d01028a0af2691cd230119265e4cb81929a472e745298c2f015e494407b82510922121c691840b10364dea763cea71e7a0cdc8144ebba4d63fd4232846b1d75260e167898305a5398e7318f6d06763c9a742c05d04ba4132529d33914a5063e1bb818f0ff93a06301845094a7294c50687d70035376e73f84bd1d09086e28a821a8a47148c1104c459d023c448044a5394a64e8400d4a5d9e9a19dc08bc117022631141904a53973a17d400d803d1216376c1c98f8904aa2c3c52e89b114a60e0c7f04ddb80364cfc02a8ddb011a410c9cd848b0ae611547634f899f123c2c73d834f1fc929765878a5d14ae177458a4a5d8bc229727e4c60308ad006e7e48df100363fe27e4cfc908ce11a46fe4fc9a03211ac6fc4f0d92a20e8c15b4d0b9e1a41347f342ff961a0bfc56c4b1386860cb47844a2593da2c4c0928a248c0f3c2c73d83371f91180e3018606854b0a946854d3591ee34d27e7c0af24a230ba0b6c12502d93e8622f82d29f1347b472b83451d193c461a78f109f0b3c4c1a78e829e47) (q (ReplayFast.packedGroup 6 0x17162b8857517590bae41082eb0e8d12162e284848c0b18745bd443b8c5a10ea2eec1f51399171e1ae8116869b10540368a85156a2acc3168a8f147e11ec1a6840508762a9a276ca85156618b455b86190b8e177221dc5db09da203421d446f9d2e057423781e88bbb22cc55845c78f2a2ac217dc65b05f514a603689f086673dc421b8f5c85630ac415b82d304f640b41548a8e856309ec81682b104f601b419990a9161e2a3c7e2877b16010cce02e8e6d0bba1df432783c885630b3c13d806d07224ecc1b285c70c0a09ec1c8836527660ccc864837900da0ac48548b0f16021dec38c42b184f608cc11893b3059e464c007806d128619fc21784eb09760efc03684d5159614a41588b0f14121bbc3bdc5db16190ac603681c10efa0ac430985db146228da309c77b145e2e2a158d0c320aa343c23282b11cc6184c823467f80da19fa4a1cbff08160f5c659460584f60e441b293b3059e01b430285c783fa122c07d85c7017a4a6a302c27b07224ecc19982cf00da403c302800f12862c6a807c391046608c4807842f09e213a2807c06d09224414a01840a8cff441424843338cfe0b3c495827b00da0e449d983650666171c302894309161582199c27b07220d949d990c9059e01b419983d70756403a199c2cf23260f845ff9247066607f43ac80fb017a1d1a199c333192e36cc76884651dbd43268c98d008cff0b3c13d806d07224ecc33f85c7001e11f42af467f84f60e449d982cf218e16ac10483d705260eac33f50c797fe04624ffc53d13fd3f3e02e8a8f00e23eec8f583c315493eee02e89f89a9b13d493847018e0235348104f93a0321bfc80d467f80da0e44804867e970b51e455b477987ee01243bc452980da2c045a0876d13b62cfc50a8b430a522e12778c00f0abd3b1616b8fba9ae707e43fc4c9b8c063fda2eec06d1565099e2ee826714c50d3664d8c3d069a3aea60ad46d1f261a220b3c16716012e262be8e3f26e1145e5d493b4814711f4051851703c127d62ed86d2924301b47e742f785ee09fa1e4c3c920b63dec19b8ee68c7f18fc8dc48ab814611523b7c715182a1c7228bc51708ad1cd62b8892088df02841d692811069059e0b38a1480e301c4237471981fe1dba237c46f151d060646e87cb068a060237acb891de21bd2159c3391ae5062e39a82b30e32062c4fa88aa8ed7167c3b54e299d8a38a472884671c953b1676290d908d24422762c46d08d6434a3fcc06d0ff12c6e3a18ec495974dec8754a0ba11a357421b90768b23165c2c985911ef527fe4ff8aca9413282450546ef9636392a28cd37b23ce0a8437785189637442423290f28edf2c2c56c8a050ede2c322eec2430bb91fe63fc80fa8bbb099c2ee4a0b941614c458d418f87e2063a5c5c5311715430e7b98edf066e414a82cd05903e62662860c2b9193d0a5614a82931d3e0f824d2c9a5130942d621692f7097141666b789e49f67017455a4ef5815e3ecc6934d4584564bf2675cceb20b23512544ca8912f111be2378ef4a15702bc69383f30e8d42a681680fe951301745448ad29adf07dc93e48cb9196115a157cd6f055d420602e8aaaa0ff06cc09e4a4985fa2bba4afd1d907c125764ae853b12bd268e52482408e0b1d2c38248c1962e07244604981932a2602292c525134614bc4d34f4b8e8e173c1fe49a5a3ba2952292c53b0a4a26920a0c14127463d2a516c2e7248927b651689ec946b040c2608c5e8ef728bc51a407f90ba165c9ee40038ef6000c03f494780ba251a5c7c53d171d2d568a38b549923213c648437f8e5e0dfa83ec20d240124fe00a806d127d41ce02c918c89f713ec284507181064302376c7130dd918a6104922086ff1cec1bf46278c4e18a43da4329915a449c194503d80ba2a2c4bd830115a93fce70581a50346369a508c585142201741024e039c06389a7f8d1b503753a7e09d81390045382e74f90610342382a5decbbd15653d2e08584fe9e63445483a49ff8a6227fa75bc0af05de349a736c05d151d397681e87d49cb708ac5644b8d860226324facff3102122b64568eb713ea3d2c72e49f586820cfc73648ad915a27d47a0834d1cb5111e3988446946f28dc2988b8c9cfb214c90882469217242c7984a318a7a14945184e7b9cfa39ea75bc343067a0d1475b493392664732746c7510ca539f673e8e8d067e3fc273ec341068e39f2834c911071223fa73dcfd51fca0d3473d4b8f8a8e2e3a831c4110379417e7588f45069e42d2504c5250a7a282282cc34f1a09331e6648cc7069e338a82ad0551dc140c671f81b898b70a2c1e544ef8d62053c62d84eea0533ea45bd437d86fa405a29bc537108d0df669f8f1706fa400a48cc91907211e6e26c879aa03f06d40d98052a01f1d1c804c5650eb93fd603584869fdb002ca27421b89ea13cc10d4feb816a4322113c095044d3f0e1b083a70e8d3ab6756834f214935be1f7831e9a973b0419b903899af09ec1cb48c58866352a215d0a5215210d46b7424d9f86267a06fd2030499036e66b80db01be10aa126c8c500c615c41264fe79af60ce46a44fdb942a14c459f4fcb8a024c025c7c531171d3e9681e8bfe9edb35ec0748e2c9ea307c42b14cf99d0e33e40748db29e8f0d5c1c84f3d83fa241a600d2fd1f021252509ca631426263a5d7d20308161c7a1f1cbf90982) (ReplayFast.packedGroup 6 0x232047c5670272057c03685f702ea1c741ed87590e2a1b8c0c5920b1b160dcc0478b6f002a476c5b881370eee4a1c1e0cf251a6505d60af856702722f4c244817483bf16744a9408f82be023c31d83f30272159c3ac81bd03721c440ee81df0aa218ec1f9867122de198438c8501071d077e2918660831740c40de408f8e3a057c1f9920b0592023c09c863b0ace20bc0ee81b8830b169c90b415f8272159c3ac818b091606f40dc85f7236e07740ef81850312057c2028bd31916482c38a8cbd1f923b5c24384152406349c1e08951161e2a4454b843b15050f0669380fe8363103420785711419057e09c91b70316122c08c815f240629ea0c5c18b0272159c0dc849523264e6c2bc8a08811f04e42b383db011d062e09c856702eb3d3c0dc408f811e06e209cd1450271057e3ac840b234a06c41ec91e68273159c3ac81390e361b941e0413987b6006c05782ab02720b143ac815f1f1e289c1f3415f836604e4162875902be482c96c845108fe13ea0afc747170e159c23f8fc900123b5209cc139058a139426c8f8f0bee1d6464587150e7a1b94905871d07b6479c0d984e3027614042b384bb170e2ecc7e484730912122c23d81e9002247040af88bf02ea062c53e85f48317062c4064a7d9dea006a45fc8bf14f7349c00d4a4184f2022a50dc2a714363e9a51fc27f14ad28de121808b10a525ae4b58a9100ee28f2518c2ad040a27e2517cb0f13722a5c5488a83128625aa50ecab10176287250dd193141346a404543b18762045a4f8c5a50e8e04dc34f4491a32a4dec98a425384a612424e8c14f1a05250e061862d060246f2442d093172a221223cc0c5230a11e43c049398ea61d3c56b487190e21d5453f487194f61d4453e485b89b204fa019cd1d0065168e2d085a320e91d9e1678b6b05a51a9e5cf940685f31a9c045827300da0be424892fd01f203dc3b38c3317520204041827505a60b3c42d887108fa02942058c090046321c5ef894290e344140078bee90b7022c35393bf04ea2d8c63546a7811609cc03682f909224bf407c80f70ece4efc6198081010609d4167885b10e21a9c8ed4871a5fa3bc4882485b814a102c604802323b644bc6434767a77e006c17c805d011609cc9df827514a649042c242f9811609d49df82f90ece208602e880da6ca294a3fbcfdb02fd1dee5a58ae7165e2d8449c8a1a85f30b3c245914705f11d9e9df801a8e33197485346bf80da2592357c5c11fb11ab6345947d2179183e018821286330cec18c46059e12123a2eec3eb163d140e6c6804b19b913b66df8ccf04c637ea227c1ef016a06a21e9c6210c090d3649580fb01aa1a22178ccdd1c9610dc71841418282140a14acf871efa3ee20dbc4e3027d029e3a980a6817b177458540ad8ece3ff2020c14d03da1d448ea4025808202f489e892b232600940fc911f195603440368be90fed00961c88041017a44f41388379177206dc14a82f1177244f48c985d100da2ea45f4829f12a20d341e98bab113200948f580ad089d0d364fe8bab004a02b400d42f19f023d54057855e852b24ac8c9806d03fa07a45f48ff7023106de0208bb9072202f4138834d036e01b45f486eb07a506de03682f0817b01040db80bd1ae604fa05ec041036e04fc14a81b7017a122c13d8041027e447c5d285ab072240b41b282330232451c64d885b0eb23d6a227c06d09d906de22782a700820adc0db827b228a183a30bc609053d183e22780bd154e1c740388d6518b230f2227c92b2326010413d8209089e02f4020860f228a0e449d987d50231183e05e827b23260e441ae89fc817b02f4169429583f2464c0dd40bd808201b414a813f14ea08ec1ed911f225a0f541a6875d04f60b3c05e8fab05610a56492892b2326010414a844f9a22447c0688e9e852b0b3c13d834d008201b45dc829507ae0e447d593b306ca250c15185730822046214ac041059e24948a285ab0082154c13d8391205a0a541f0836504660eac4e8858c869b010424582cf228e0b168a2811885631d1c1b2920685370a6c1bb41d59f7604946d04041856224ac0209235222209c42e88379056e0b4c0ea8391015a2a3c1548361056e0b4c036849125fa0d342b0801a815b01b429f8e6d00ca36847dd853d024a2acc47688f1156a1d548e28f2d10e2453452080ad0d5a1abc0a581490c2e183c8d141d585620104169892b232648d403681fd03d2241c5f480d11fee0a7c0ea871d00e237bc7f784651fd107561698e6d1b423eec7e78125066a36a42328eae814f1d54569406580ba2ac2020c6bf058a0ac413887190ff207e41ee839100820e8c1e94041872201b461987f903f20f74374892b23260efc1bc895113fa3a741b0877b0082141c03684910ff207e40ea919300ca008c053847d089e1d1c00d87491f76368473689ff024a4cac558477b80da169c2f685c120851c668c981fd0eb206e41ee86e90e291afe16283d7056224ac138806d059e3e9435f849125fa0b3c0368ba917d20e44151801100323bb474b837727521cfc88246bf859e0f5c03681fd1e7a1d6407d80d1017a0a8c2b98c92858b24ac8c982c506b60f940ea81b8858b0ac403682cf0d7e447c89682c501a22fa415146bf856201b4495827107c21dfc1c893710bda169c35f83d28ddf122c94b467f8e564fa232dcead1e85)))) (q (q (ReplayFast.packedGroup 6 0x1a6670f81a1216519be0178029006e33522bfd09d215d15ae63b88a91f6d15265788a7305fa267a294c59f020219a461244098ed6102223ac1c710c246b423a452390ce3d4228fca95110235d42358cdc86ef3bcc1bb43f18c5a0b8a164c3f10d860b2228dc4130ae24f3a289d1890e351276222846d083612cc8714445891e374210bc59d108a20f43e28895088a085a247c48f083612cc719849d25be337c0248bd30ee2103c2068e531c8a002400585730aea0d3c22a91f31c9611cc27585131b1a18ba289c7bb0f821d8443a84250ad622f224ed35509c2394c434849d09aa391224ec7c110ea0d3c33388bd1c95123e8a28db4800700d431793ad00061f0a222c6211071106e20d846508c2392a20dce3d08da43ca20cc34f0b32199c2638c650bcd0f46294806d26790e0e1fd870086ff076c5c441e583ca326a174c75922fd0ae639f8a8280671014019423b85d215fa11acd6f20b1078602d8a2c835f1cf41bf41a7848639f20bfc5130b9505ce389852282d30a9c7f84137870a1c82091c3830469033e105841881731db4580409b80ba2a9c169805d013601b455380b907b62d1c1ea8b2d0dbe2d0c3a68b0113ba245409b83bf15c218b44ed86191a02033c2458b390a9e048c2a08b3b168a0edc38388af0a024e443588b3c82471b7c385817f116a22e459f884910764ad4221851b093a13648b88b3a819f026c0368b4300ba2a9c05c83db168e18641ea8b2d0dbe0efc4ed8cb7168102e61df809b13b601b45a1805d154e28540f680b9168e0f5c5808b2d02f2048c98f87a5235a21848e28b410eb220cc50a81790136276c0f68ae107da01b44ee848b1672153c067841b256a1dd43738443029e147c3378b3d09e6003c0f04123942a017455380b9168e0f5c5968179024614f45a0412381362c043b689db142a07b457083ed0916150c59c8b3b0a9e033c280855b0f3e2cf205cca150a8e026c0368b430dee28541df861916021db405c83b70e1902e6580809b13b607b40368b4315c2244c4ee824301c622d445c879910ce1eb441d91c526ea4c7c09181af1682071c05c848b16722bd43bc8168826f46a48c9409b968a1f6c2478fad15c20fb400a809b16821d6c5d984890ba217ac2f48b390a9e18c409b8a15011e2d1c1db874b04762cfc36e852f10fe05fc35582b9165904de58087db01362d043ad848f1f5a2ecc2f485eb0ba22d144c78ec9002a065c0f780b507a22d1c09b91810a9205cc1df84450eda069a222c6850f5222842ad86d288371fdc59f43d18fb6026c5a0848916722b8411d8445167d026e5a2898f1d9215640fb83d1142a174c5a3809b163e06ac58043d19602263c05a853d168a3cb44ed417382e605e459683d70d3108ee57083ed131e245c4898b010dee1f6c5a283b707a206240fd8489167218c44ed855b02522cf428086a3167615040958cb9212230241c88a75047605744f043d1931e285405a85470dee2c041e88b450ab61db40d787a90f5a228445c841a8bb30f5c46d409b8dee026c70583bf0bb2382467f4e0b9d92382c36f8b2d07aa38242ec4e0b9682263c0fb853b2609382688b831b063a3bb476445d98dee2d143ed848f1f5a0054580898f16820edc0fb855b0bb233fc0828b3d0d8619842f585e9057117664c78b4103ee1bdc5a280171676382429385d89c13263c5a081f7168a1d2c0c48105167a129ca01851b02a2110c23d872b26162ce269ec7571a7937be16980708f932dc403680150eae1c5434d87c89b730a7415081ad1acd21ee43d89f9016a25826c6ccdf09da096c6e84d7383da07bc4a44d65872235369d98396963300941c646e18dc22c62698c2671fc1347e7f98e0b1c26067c7524d1d84164dec5ff8f349a3703546484d1181aa2a7265ecbb920f932ae68d896e98af2d143a98b40887707dc941843a98774e5c6984c23869e436a391c2d30e460b3a604cdb91dce11b47704be98486022a5efc32b12a52f762788e4297671d6c7d1407f8b6a01fa4ffc9ff13f12eb674f8508974b01d46d040279f9a404c6fc901b1a7e009c78b4b95837a27e25c5c4e5170f142409f808f0d452dbe33a8d4c910343546ca843521c91c06103888088a731bc22985ec82b7056c3808f9296d72dac798909096d72dac84384c320dd2dae88a84bf20d92d8e50f90c512b12d8602e91e91bf20b1c80c4b4b89c64b7a086c10d20fd2cbe01283969637009413f43b18cf60ec2211c1e708452b4e0f689ba86d30824089836923ca008a541c73106c20aba451d26d11452a063338c2285eb04cc8a442978032002414b82f4848f28dc2e182468f1f133c850413184be0d0c09846958fce0c42099c66702061e3c43a883902661a543a5816318ad29fe90b8e0494fb00a41a7826317d524d62cb8263173610dc49a4a27886e2f72506c2f90119254e82d80051c1123d68ae8000917f09bc04544d189a24a1a3d9c757057d12c68a78c3b09610bfe3d9919b05fd20be8b386728ed306fc3a3473595922b140c9471993be1da458245f7811e142227dd47d27f510ee0788d3120b10f9e047849a809f1094024804f1a3d062e79b845d1e7d05d6540865a82bf169439a85f2827301b490b808d1c09023e047839702be05d43ac871500da005447a408f82be05d43ac871516e2023c0af806d02ea1d6438a8015026e) (ReplayFast.packedGroup 6 0xfde38f83f693271d6c33040419a4201044c9416f80ea07cc43188650f321e1c0b781cb0b6d277608980228f6b0a2c167476b8df21b9c3da461b8ed600ec07d44cf80da0be401285f488072b94020c403143204fc64b806d16b62d743a8871913be2cec26785db0d0a145c02081711d4e2c840338d4c899f27744ef81ed0c362aac0368b5b16ba1d4438c8b3b0bb61edc0208b57164207144f08a67072e022c26749e181aa0b946a28e5b09621f8c01249dd96ba2c143518b5f0d1a3022201c61b15562d7438c80d500da2d6c582911f01160be459d84030ba6176c3518b5f0d1a425230dcb5d0e3201b45ad89df00ba186c5ac81f509b62cea30dc9dd00ba2d740368b5b160a023c3518b5f0d1a186c81049dd80ba01b45ad813f192e1874745438580f20e140b648df8786237a23bc05d0c3611da03ec421009201f22e7c757100d0ac619b8f96840f081c8724231846608c48c482b08a274b042e7851291a3423c70b846321050c1e18388d11812271619b895291a30ce446841cf99fa073c67049b793f207bc4b7491d887e13fa311caf30056188a063c0c7163124560638db8812f031c04b48b9818e2dba457c0c722f50da606383689153031c58d48a3818e2cba43fc0c7203d21ce0638d668ed3031c3b44869818e27c2417c0c7105d0096063802485d7031c17543b1818e0ec2237c0c708dd0d36063834c8563031c1584849818e305217bc0c705ed210e0638fc2907f031c8604835818e42d2412c0c71e95086e063821a8c8f031c323417f818e05fa409c0c7193d201e06390a682e7031c0b945cb818e172a402c0c710691fde0638fc88227031c08947db818e34d2301c0c70c051ed60638e808443031c110469f818e1a7a376c0c70dd91eb6063882483b3031c0ec47a5818e3eba3cfc0c722cd1de606390728eeb031c75e442d818e10b2030c0c700c11db60638eee887f031c21f476b818e3b52344c0c70d110c9e06383268e8f031c6564745818e324a33cc0c70cf119c606386708e7b031c5bf4737818e321a390c0c71d1d19ee063867a8e03031c6954115818e0452029c0c700a51bee0638bd68df3031c3a341e9818e07a2370c0c724e91b7606387570dce3a3a36bc07313b51ae65c7883e8d6f031c56186788d331a3c604467f86560d0c74c8e9308663a52336c32b06863a62335c345181118ce02e8075136e27122ffc05d150e25c41808aba8bf7031c6b382a28b6f07cc94a45af9b223242042c0c704e602141928cad11a624a22b5c5b711b63e545c289f88a53464492845119bca29ca26dc5110bb619fa18ac5970629100e063884f01aa447c04191a907220884201912e82f7152c0bd44d186e23e6a1d9cd4504a50aee06a884f25d608ac1d9828d1f021aa415d44cf80f233ba252c5db09f50b069bf80c70eae0b04330448f856e08145ca442988f610a2028c0c709e20142204d0171e3210247fd901d08da123a204d01d08ce405a1fbcbff1fe90fce121808b10850fbe75a8da908da3ac21f5ceb508ce3ac21dac08f04a50e0e2638c7286df0e246c142ab83b60dba142ce6b1cae193c734423985160ed40ee88a2843f365c230846d1c81075e2ce8597203905f662a87c110ea0d0c36584cd0dfa15a2099c5a100070d3c00140c7855608e410c80c7276209dc9df8278819735cc59a89aa818f075c063823904320fcc44d84d105561d1439b866105a644f409982ab0e7a0fbc39b84e1019504ce06383f302fa04cc44d81d78116075a099c133055608e410c92df04f505f66c08133a3c20aaa065d1df0e2a0f82063c0c718a60aac9d080cb274a310c11c821919ad032e1f58bfd1822031c6298c0b18820cdc15583f309c22e5c0048acf17ea4b643918a8e818f0fac5fe80c7099a3132063c3eb17fa08e460880c7189e092c1a7803510ba1eec3f580cb18964f0c6208317063219a408082ab09aa1f0443a87c50b6a168410183f310ae1bdc48e8adb0f62087c1428c2c819708e460880c7189e092c1f58bfd069e00d442e87c30f221eec41e8667098e2fac25291630a663132063cc1107d62ff41a785a1006a4e9462182390ba21024607862f174e1eec3e087c7107a21d40638c412786312c3338103098e2fac54084a3275a1d2c09986e10451031e60883eb17fa102431787c110ea1f0c3c887bb107a1fac3e38239274a310c6078ba7008e17441a785a1006a2e4c0808669062e0fdc62584c717d60e0c25293a722c62a049d6874b02fa04cc0f6856b018e032a1fbc239274a310c6078ba7008e30441f58bfd081218bc3dd82ab0b4e0d3c2d0803507de0fcc26a913b179e2b3c0038a47275631246238bff07ee079c616440985564efc5d043eba28a0aaa1d0c19f13f10b762788bba849f0be404342079d96068471a41a589b61b5a0cfc19f1d6a36dc0d28ede839f06846ca40c9a7a2046204bc65f0cba209201bc4cf0b3e19b2014c5990cd200a4204878f0d721bec37c8811006e204a022c0490b72093c35b403795fe19ac0f687eb063205e418b86690202081c267803707ea03241d085ff0f6a01142b585af2239011602280970ebd032635983eb029a0404103803707ea201c40488050ff622840e7887317f63edc06485af0c9617ec16e86328a1f05e49c692690a1e22e40f38045039d068e2678528833f1a640d1819f1c99)) (q (ReplayFast.packedGroup 6 0x1612187c67701660c3c52e880506be1ba40f483ad07620eec04543b1816647fc1878a5d0cee171c03683b10eb216161cb86a504f627c4a1c430f861e02cc169430f83ba0c3c059858523d6453c06b80d103ba388a2c2c0d103c60c3c33b871101661a2430b91610b091c4668d80d50b8d0c3e33b830e8b0b19dc3528391016604645aa847b287114a600c831b05451246410801a88ff0d841b5827687cf3afc761846d1b5502ce05983d71f3a10ec93d82ce87b31fdc08c40b38876007c1ee80b31e1a2032059c01f07ba10ec059871307ce210a059d3b90746254405984e10d3a19dc19193b907ae00641d191951c7e1c4c388858508fe0c8c0099183041a08841c885292362268c13b8920816719dc191800b27720f5c00c83d909221f3c38987111e1a26a494c80b31d7511fe711843b003e11fc52e856703fd11fe23f81188167115c05985730ed11dde231846d21e1152e7458da308da3a1a21dc677078316a4187c4e10d4905ce5568ab1020a2ad2070c0c30875007e0a085d301c2007c1cb83c107b2152c0b9830f18a234c2187c08b10a6233c8ac830f18a21ddc521417381c205040b983c08a970afc0b99230878303840a083970ba6007c1e080af057e1ecc91888070b4a138409c43c182820e5c04585d3003e314416183c085933f4478d83371d15050616481408053152c014450f8a96143a3d0c54b272103962a580e48e03152c43746418a961e8231ec54b0f4517de38987110df10f8e55a84db154d0b2600f801501c217dc1f191590d361a742f4876d0d5617442e9808f05924d944b78ab51a5a2ac2164c3e30eae03848ac85e9003e005454c808f0c7a0b241c8463d803e005407083e322b217a43ab8a991f7a023c8ed82c98592141a273ce8b0996406224bc27f1e4e09ea1f1c3e3003e023c273865d092d139e07083e30b4a18e463743e7815e006a1f1c0e1003e00541f186410c7a297c2fb43e381c2007c1f1869d0f9212521f1c5d3015e006c9e580e087b72ed475d8349187906e613c8bd904fd03860a081b9003e005470687571e91027e04f879f04f5027e6c3924303d2027c07041b9872e06e21dacfe3069b3f7c2368dec83730d348cf92dd0372023c52984e30a1106e60dc8397069b31447de41b9a33e007c38e83d9077e023c558896f154a06e4189914f1f1e2abc8ce880910ce487c55a41b9a33e2a3c96e8397060d050600f83e681a70f8c6ed8bf8803f286c1ec83b50ba607e404783db223e464c1a680d501a603440dc801f1d3e139c4a88997007e482c4548a4307e62b140a0401f87b607e48c981b9076a007c3eb43db8ba62b6c07b808b0102020c1da8a1b03f23c8438087d6876b07e41da82a7223206ec504911e876b006c57f811f03f2023c1ed81b3076a22bc3fc814700ce017403680651b42029c4df4aff9a0246dc8c98a0915b7082c4a888ee95a301744774acfa1223cec19c9026824708640914ac389ae2eea551c4890a0d1ae60c886b902324efc89e8bd322864784888800709764ea4275846108ca36cc5ee8dcf1c9e0d3c08189e38cce085c25146b98322170432e865f00da005408c85a7227a2f4c9cd914323c2278c04491ef2222001c25d824318ce47c49d4848909d61ae402e8aa31ece11b46e54aa380da005463391ef0b3a084c3dd883d15462aec29286fd043d2aee87b90ef191e3b42551c59d04261f0443a806d002a319c8f7864903be17e42c6867b154643dc42b904695472e3c292846d043e38e45a48dae8d734034741900b20221ae47894a998b4a19c42c64a838dfa24e655f897b00ea27222a6caa3157e2b444bd8ad7139224e47b741918cbe1abc23d8011032213dc2a649f789ee10a216ec4d705b913061a18163020613049d649f18b4a320a124c02b0492084a028c4f10bfa120c028454f811e04fa2a6c60308a9152e2a5854d08d62a622a5c54b17a6153c2a6481f8b4a197c39085f28fbf0624387454f98ea11b463f454d8a962f9c5f8846717a62f522a5c54f0a9627c42a6881f13ee2f143ef91e125be2f245f68b991e021eec3b0883d08422f6c207840d000e15c421785e709e22f823efc54d103e2a0c2a689f7178a27c45f8854b0fbd27de8a2881f903e15345f8846717cd207e2a68bd48fbf10645e4454d8fbe11ac2a68b190fbe137440f846d180d207e4f887df1632153455d8c1f069e1354567454d95fe1f7c2a6846d1931153658c8adb0fbe27c42a584b3103e15342368ca1183e1064782454d8a9a478496f8771194a2b0c5d8484183f627da40fc81f10823bec2368ca096331f7c2368c7495ff11943ef4adb95b62aec3ef846b18e92b3e2a78c1f159e45ca56dc4bb157627c43ef854f228a307c6038109159f11943dd8c990ec212cc8f092df191a32bc2108bb695874ebc6444abb88da1f7e4f88a9918fe1f7c65a84cd228a30323efca9918fe1f7c64a84b3193a118c65a47df957632fc54c8c7f13e2153c65a9145181a309c01781a1069e1f7c65484d525be2efc2108c2b15e52aee54c8c7f227a30340178cb5034244f460689f10112309c654834f0fbf1f7c77d4a9988d232d2543c2c717352a0e26a8be0948f13c42144a2d94da0bf457549f193e2331250cc05d04b6084a4f8cbf708da32ea4f0ca99163a2a5a4efc2f9120e0762498d4011eb112d636584b51261) (q (ReplayFast.packedGroup 6 0x13a466087c30f2201b400a8e0d0b8e000403d850109e2129c5c7888080f7090c0278cc10f861e4425d8001209a011403680151c1a171c2f4807b110202a4283407b8a8e274a027c045003606fc02785c7008a19bc124811f0bd617a4121806d002a19247d681190cbe0a1c706863f00f62a54236821f1b8e38b4a0284cd069e05dc37e87c1056621d41f3407b808a0a1c31f806d002a383432f811903223eb40df8249009e171c2f585e9048619247a98d751c4e435c70190bf280a0d3c30b80490f761efc03d909f0fa61f9c0b1830d14a60b541388295014a4814205845f0cf2041a143c0450cbe04647d681bf009e171c33782490bd2090c03680150c921744342815f15320b3c2fc86030d560abc7a98e271c063ee40ef8acd12f20a1c3dd874b0d9a0b643e9889d0f420a22157c5e91f5a01b400a80450cbe2a642fc81bf009e171c3378249048619242368dc703be1bdc04b41bf8492013c08f80450b8e17ac2f4806d002a3ff486a8d791c563eb408c80e90342197c10f801f1c1a06fc4fc421f80da0abc9028679043d12863ad8068887f01b400a86490dee297c2fc81de87cf077c2b685f90d2e23ec4a94249808a251a027c0450492251c0274249808a3d4c7ab846d1b8d013e02285c7048601b400a8649009e12241f381411716383431f843f1ffa35e47c582490f7e1f9c715811901d2451c762830c887f18fc1218c3104261eec3e9929700da0b3c14a846d152a2a0c71642959ff20a5471344238dfa1c0c85243e7808a0f9a027c0450036171c0228c310bd617a4121806d002a17447d6811907ce197c129819102820aac23992fd0a0e1424706863f09d61aec3cd8213059e1eec2a687611986013c2dc8f871f161bf47c642f580561942107c039069e0bd2054c4892811024e01a80a880d305fc2e5843f23a213cc28a404b9ba636dc72a91110152391a022d13d0b8e17ac2f4824300da00548a191e101122f4c88884bb1c1a01a40258045041e0abc10f877700da0abc10f809308c611b419dcf6b01523b4a157c2cf12a225ec29d85470a5e25dc4fc87df12e9024e1fd8c091646040c0d0846d08c643ec25990ed0092087c7e380930845087e0368015228e102c24483fd0d05083e12185c7227a450c0448bd323c212ec034804b008a197432f806d002a383400591110bd617a432480c1041e395435c82ae841f083c10f8dd2818336c46e680c11c910abe03680151c1a478425d9143001617ac2f48243043e30245918dd51c6e1674260940520761eec13887c71bbe3d1c114421f80da1bf42cc8461041e367c6df8dcb183201746e2897b055e0b3c3c99147091219aa107c0a91276083a025d1110096331c6708cdb19c63d94664404b809611b46c7404580d2197432f91e1097644f42e3911117a617ac2f48243008a302449d821f1cae03a46cf421f841e03a42368e8a841f168410987c110ea01b400a86491b6e1bf40ef88570bf216146d2404580d2197432f8bd323c212ec8a1800b227a171c8888089048619241078b230676128472a8dff1c921ae42ce84c11c6e501410f903b0f7609c43e38ddf008a37a4205937b1f491286074846d20410cee6028f1c841f090c0bb820f0206199c19d8dd30dfa166460c8dc5055e1e4c45e853109422252157c34719ce370c15788430e8d0cee07488e6841f3c540748dcc82ef02a406080e908da4052060c62f0f8221d41a78df71c8e1bf445e856d00ba077a054c62f0f861e443dd883d069e2fac2f3853322c501a68f084bb227a171c8888bd30112450c12185d116c2140c19d8d9719f219ec34485a1069e18bc1fd81030cce225c5f58c5f1bc61eec0f9816300d205843a5883d041e128c0bb80a901823bf45f188a10c811a2680980e91c8519ee6e780e91e2d0cee5b0865d0cbe01b45e99143001644f44b78985067619ec797433b96c225bc33d8d0f20aa001419d83391ccd19ee33d8eec8d07149473a895d0cd714f42a389a68c2f0efc37f82d312f5182e3ea92050c161bac34145cf80764c4c43f813c8b8f171c9df82750921171e1398275277e0b3c2e385071592197432f85eb0bd2094c97e86bb1699171e2449296864f1dfc19345858cf616321d8c3430cd50aae32e84e5061d05060a083b1227a09cc03682ab0a1212240318585227a006a155c141076244f42f58d3904e601b415582db0036161602e896f174a147a155c01b14a6046402e850118b21e6c9f0893682830aac89e8141077712243d341418bd634e42f4806d002a14242728e0d0a0e005416982cf0282476c8b5877f07c10ec62ad82aba27a17ac69c8a52828306cc0da81410f3e21cc1468e15048105060d981b50f3e2eb209cc13902823aac04b4141828204e49d081bf859e057e2f485a5003604647d6865f0ce248120a0d3a1079a057c09c806d037e005469785e90a0212248e0809709ae16940a0869b0eda0f741c782ab1c4506fe69783cd248206fc9d08ea086c3017400d41bf879a4e845294139a7420f342d2813882bf057c28485a5037e1d6c03680150cba21a2187c5cf0d4508365248a70831f29544f983c314c1035e106830f0ae2169434e8391205a0e5c1d6836106be020404180d7031e07f428440d78106083406b919922ee0c6c2588504875b40b466b430f861e07440e9822103fa01b433b8391205a) (ReplayFast.packedGroup 6 0xfec8888cdd1b66393c6e78dd909663c0408182010832011c4a78e3a80c7105424e846108da095c21f80630966372a031c063012510fe2598e4084af12cc6d7406384ae098c031847b19b108465e984150742127427184bb0422119422a843f0966361221fc4bb08ca138c26a8a870f7620f4a06843e88b711541a784b31da111562598f66887f12cc55d4211a22236cc7278dcf0206199c1a78217042110766e78db31c9e040c01a834f13c50ff60fc8f2087cf4e6c2b893cc8743169c1c7c5c106310e2e6c78cfd1b3a024c6ca4369868a2f7a18cc5f3006617b218bc06d1252484468d42e3a3020464373840a85bf0c1c5878a5714b626c452c8a0112c50b660ee8c7c822f030c079923d2569024604893a1057d024634292df09aa0b8c9cd85750b1e12ec9df803d057e0acc5208a3700ae021c07c80f701220c3c16f834f060e0b641b48116861f423c0498f3e85bf28dc1878f3b006a040c10b82de861f024c186c46d1b850b8e708908908da421a16fcc5f23a6199c108d40d0945024601e93bf1482015c04380f701f228dc04592df09aa4e6c2bc85730b1e15c425d82bf05663174245809101fa0064089845511a20c1c16c8c5f1c1e068436740919482015c790808700da28dc7de82b30d52024410882cf014a0b641a78bef11a22c34327841a84230acc4fc8f03040200d41a782110f761f0441e887523a60fec04981030cce20e484790770ebe128c37b841d17010b6679d8dc308c63cda15fd0911c3211b484b42a1875e0a82159cda71d4a11b475442b18e2619c2157cf9b0066493a155c6a314ee04fc604429581321c9c20f428780ba2aca116c22d00da17d41cb805d146e290a116c295050e0afc94380af1c4a08b40c285a71cca35642f9422d815e2b4494382bf050e1ecc14a8e25055e08b415542af9532207c2e186e91cc90aae14387b3250e1c543738253023211ec5d7422d89120ba41164295850e1ecc91582be850f01744dd805d156a0a1c55b868b14860e2c14a8ab109f61784764429583ca1a2c25d82bf250e1d6c6928ec9080e150435190d6850f420402e92dd050e27e44db8ab713760174521896f00e62ad43a58ec90bc2456c5568501156225a4547428780ba290c02e8f251d92065c96e90811f6617840f2874b11e223b44b789bb10562ab42808ab1251e412c27d8bd10292052c346802f015604d20f2c05d156d077e0ef81e513590a061bc828718a209fc14382ab050231441bc806d1fda0a5413c805705a64c4c04383d523b600f40c9916b09e2142476d84e8852b0a1c5b8937f050201b44c985510c6a0a52155c28118a20a1c03685070eb6264c916863526820a568e08ac6851307cc4dd428186f2476c1448c51050e09e413f8aa104323c4403690e90186019c9b2805d132608d407987810fba0b7c1408950851318ec1bc8f1100da43a49b28c511f5a189414380c304f209fc10c806705c61f843c480b701dd0a1e0198c5082d307e40de813b02d109260a781f300ea11e2111c03322b251643e4421f8cae0f3c4448fbe840f28b44cc41e5824e04b44e741df824e04ac50341cf811635020dfc05d01d21e5a0d1c03304f506465d4889882bf45e400740fb81f6094c23e815f0231062e09f81f90c3505de1d88e67068e3dd20afc06d172103ee0368b9103fa1ccc39f82f901f6079408c41418aee2ac2088c03304fd041e3a98c3a820333ec6798e8519c902a616982cf07aa431a04bc3e10efe0f92034c18b1e65013e02e82d3037a0e82022c6fd03bd00ce022836100d201140198101003500ce03480a9009e01142e385e9048601b400a801b02be04647d6865f059e2a6430189f7012e12ec019806d003e27e40838207039e10d482689fb1ba5041e233846b087e373a080cfad061d02a6155806980d201141b04069809e01a4054846708d2374a054c04f00d23dcc2358dce80d301a40278467009e01a4054846b1c9d02a6121804f00d2117403680151c1a11ac0548a39209902a62e38045009e02a471884350a3d02a62f585e91c76197c0544069808a013c2e385eb0bd2090c034810120323b7c8868fad020e43fc261904d1102197c08c80a98d5e10a423d8011015104060348243009e33043e088750f7620f402285c7020211a46db81410222381408782b90bd617a403680150cbe197441f4111809e13242f585e90222391c32e81068223381c60d852f10ad041e036801509b2044425085088203013c03dc4691ca901a6121804f19821f0443a87c30f2201142e38c3f209a01a403d84691caa116c04981012092413c52386f08203203c2a3885680f7047c66087c110ea1f0c3c887bb0fd600e41fa8d951962443486190530346203c81b8857062e0c6408082b103da1d2c0a6850e80d3090c0278cc10f7620f42f585e900f614243ad8069020e44341c190fe80d301b400a811b11f618d40344107809e090c0228c3f08d2047c2e3804a815313dc3ed407b823e013c02285eb0bd2090c25d84e9209a046c47d86810c6a041c054807b07620d3c1a4914f064642ec84b865f108502a602780450b8e141c278888108b602a2083c5eb0bd2011427488fb0c6a1a0408d85c700da00543ad85011f960ff437c847f071d02a603680151c1a01142e3881b0446149403a865f0c06362203dc04f048612ec8268045023e))))) (q (q (q (ReplayFast.packedGroup 6 0x80c1ee86e90116020c3ac871515fa0462101c08b0106236c107927b0116020c101820fa26e16a438e4203855a20320e9cbd305d1046e3518de11811044e1bc83691e5101a61a0833f181100de07b80f9022640bc0d08e008053074c0059143002641e4339820300660acc2e8866f041e3d046848f3307ea167c03493f90f1e204440a8875043a046c1838f1f12122c5457d8669273200dc01486272585087679982b31e821e3c408883d1e7213a41c1406998b201a2107c5c3002641e433982430406083c02e82b30b46087483a904d19ee3164842845d212d087602e80130ce6090ca0287c110ea1eec41e90790cde170c12082d501fa08642e8834f1786091c10e8245209a409408d906d012641ba10ec0fd069e317c0f68d571a8e046c6ad866717d60874540874b22b5091e81b8c1d278a215a122c05d01fa0d3c5e194050f7e1f9c03a830a841f0acc00985d11e163f94699862f0b421eec3e0883d048e09147eb8637086a083c9d58fdc848f169c18c42459f120942101c1d30976004c33980330b86090415982190ba209142d388c902360c1c587820305ce045428481fb192d080e7de82cf040509160e984bb001644ec67a4217992e0aca108c5c30631080e4dc8a9728a22a32100d14b227a294a0e9c5c3055d07060d981b503d100b601c802c835f15ec2b98318820f220c15d408983ea1d4c2b1886310a24c0c3cc86b124b610dc9f440278b4e10449cd9137081a00240058027020e01b4019865f17a602240e081af045a123c7c4892f1dae25444b541af8cba197c019806d05a60b3c0d781c10e720c6490b824725fa0bcc12981e30a020dd41c0832705bd07063908318835f117c8df417b9ec206f2083c201004f169c89b8009063234e42de80bf18022f4c267849b020e009c167845f0aca1d12013c5a7063216f469c80bf18022f4c2678d270b4e104489b8027063215f42de80bf0af634e46008bd3099e126c0838009053e05ec4a880ff145d05ee71f870f07c9041e05f85a7004e0c642de8d3918022f4c267841105a6418c0388d271fde0bfc4f040bf80660e5a03fc9451ded009e2d3838f17a6169c89b800919160c642678d390af616fc10181070eb21be403f857d004d01fe391839715ee3002013cc8b0b4e103489b8009001a0c642df84cf1a72080c08387590df21ba4005871d035e0efc2bd8457003e1bdc9cd84111dae16bc4a889f903a600cc24a8453017e078c280829b0972009c2ff8a2f038218cc4ba894112da14c40bd40278486169c20684bb2736104403f82110342009a0e9c5a7226e002464583190b7e133c69c8203020e1d6437c871d1dae25442bd86e90b5e002c0d7939b0bea0e4c1168f2509121fbc74b892f03a620d2083c5a7226e002418c857b08ae007c9cd849b04a6068c38f84870e460a7c05f822d12a227fc1228a4d10f625840838a4a84233a2c74184651b45080e36e82e9093508062d3939b14f1054e1a783b1057d01fe03f84e123c101fe6ff91e1048644f426a8da31bee37e40498dbe808b022c6f993bf1bf636fc6fe824304de375c9d08dff1bf201146f585f10cd201fc5a58da280ff30a431740459bfa1bf46df83790626079c6d1862f069e1eec3e087c710ea08a41ab807f099a01142ed8568808b36fc31787c110ea0d3c01a8dfd099a22f4049856d1bee011478693c080ff18bc3dd87c704521f0443a8761069e00d45e6807f0aae193432586c7231e054c1ac87fb0e0237e433288bc83cf043c3eb41b19c26384470c80931b850376a01838080b301648444095942e244465189030d31018e37c83a70e8d0166754830f212d012e1a4834b181100c60d8806303ce00c472384b308c643c2018c1e70362018c5e987710976138c1d0803105b60f9c4799111009603747358d171ef63be43338203008e016408183fb012a21f460b40dd8ee2138c25d806317a6079c01883e703620e8416d88f3009644441c587710742138c25d806317a60842018c7710742138c25d81e70362018c5e9803101ba08047288ce104c6012a100cbd300c6079c3b884bb09c60e84275803101ba444410082118966118c87c90fb04c60cea100ccfd1b3a0d3c08186670f1a44ca06ecdd308c601662598f6a80631dc428084eb0742138c25d81e700c62f4c9cd803d00b2022c783857904860ff406e80311ba639ac017846309660cea06ece5508c612cc87d40318486024c3338ee31b6e00c410087bb107a128c24f80fd0a161434011833b014a037416789fe84032e8c74541e78362018c5e98e4d1ee6443487f87710cce12ec27183a11dbe44241a7810303ce13ac25188450f8a2bcc3178be91b29079e08183fb1ee600c410082db07ce3e6447c8d95008e18bc3dd883d03ce1d7c2f38fc1012a142c20590f4836313c426a81b080c72f4c20a806327364b7c5a5803d00b24efc28d83e71e0e15e425d84eb0a0201b410883fd09663cd412b849d0c9e184c20e846508aa43dc22d8abb1da200d410b425789663acc6ee421180c6146c108406380c61dc42068571081e001c21784f10421018e26a806304230844230846d096638e2108ce4308ca12cc877406397a610541d0849d0b22138c25d80630422140416d88f904ae119422a8acd0f8a10642da84b304020fec7688d8521ee29f433386110f6110662598f9084af) (ReplayFast.packedGroup 6 0x7a2123c2cf024508068ed8200842f00ec6b8417f94260e0441788dc8277476c5294123845a091c019817f0542368469385d100ba04ec4fc8ad30076047c9b28b2b042a048c115827702e61edc10b412380ba08b4123803305422cac0bf8da1027627e4569803b023e0e4410e812304ed0a861168247007624ac02e803f053e203210bc501042d0a7e1388025055e0e441b880d726e1091e116803b04fe091c5c58024848f00ec116827f015e35946939159048d0a6e0b98d2682ff00ec0bf813f003e0a6c00f8247845a01746d08e6d156e0304123429b845a00cc6d08e6d03ca030463c417f82fe08b401d8b87004905fe01d80af007e002c00485090536464c2458565023205fc711429b845a00ec13f803304ee349c115821d0432174402e8b2b042a22c46d042978e7212bc409837284af017454441ed877e37ba0b7c76f07c901c603883e5009d044e0898ace81331d3c060809926ca05ba04cc1f50182026496e837b153625bc0f686191afe231c3129135150902660fa80c103da41ec432896f10f218646bf8b53118e1ca43128a43150a026489a8685006e031c7f141ed956601b44b7416f82de4dba060cfb30d1a0e24060925300ba3ecc0608dbd13f207b41c4874b077e25bc9bc811f0379030602e80c1156107b6036805d15663ecc1c4868d00ba03042528ab0818308b402e86f726ca3ecc3a5868d04ae0a6c55685010d4607b41df8aab156604ac2ed80c1181205c445388a500ce01d441d887912de09142458025150a2aa484a862d15ea265c7469091086a108a0f6c6f700ba3ecc12b829b155a14049b2874b0d1a07b40fd829707be061c37b86a31f661a343a5805d26ca08b45558ab30256176c0608171113e019c03a87f112de0d4c1228025062645ac17b429b9f661a343a5805d26ca0dbc27788a7082e1e7455489d1091625ba14bc05d26ca3ecc3a5868d04ae0a7c280829b155a07cc14b84ee853f3ecc346874b00ba1bdc351936520ce2aac55985db138242e403a84cf12dd0a6e02e93651f661d2c3468501155a18042778075052f105c4b7848b155107b602e89f907ca01c40f68125102e0fbc8d7821684af083c1164251845a083c02e89bd04a20a047728abd00ba2ae455f8c2124a5094602e89f9157a2afc548822d137a36f41078ab8848f361c04d41c5845a0e446a28245092505ce1228b2b048a01941bc805d042a39b40b981e5003e27e463c8da1024a4de44b741738dee1d74122837902e60366122822d015e0e4477a822b038a1b0c06c82ef0df21824150417380ca0174346896f03ee05ca122cda1015e09147c082191d9201b402e8ab31a522ad2122c0af045a44d410ec05d1535085e02e8aac842b1d44559420f80662eca101c6190e9a1a3410790ad0ca61c9c101420f8d1a1cac39482150c3d080e444870681831a344fa40b7811a39c402b8278809f0adc101808b04864e6c2d4858f25be451416984bb07de06f424789f909aa013c3278f23006a02dc70d80c10126388205bd4050f7e1f9c32780b70621080e9df81dfa16e42c42368e1c83770b4c057848e834b0b4c247419f8b4a29e20c5c5a9034902de05a80b713f105ee44c829720f905a609f82b303be289209ecbaf0135042e09f8216814f04fc1594037821601740538037011601b409e80bd16162c3430e908b118e3f8c5818ad902ab35148ed413d8216017401b80a7027a022c0418fe302aa40841a28f1a82ab017457e801a827b01b41e9801f0c3a14fc0368a1f13ce34645b9410b814e042c4dd8a8f03ea022c17c83990102020c033806d15661d5483d8861235a04f400f89f90a7a049446f89bf154a051c0aa8220827b07d40368ab320f6218443b8755154e02040418067156e1e5430c8c8513f246a409e81691f6a1c34425870b155e0d1c55586d92702478a0b4c067067e26fc0a38220821700dc55840a7806e042c036837901162a3c4778ab11376029c09ec067251e412c0a38125044246a44fc410b917e00dc07b80f912a20e44237850681ab0174152855e806f042c01b88bf01aa04f43ac876f01ae246209ec0d5006e22fc04582f90106122c08587590a021dbc2fe8afd01ae135c34e813d07ba4dec0b489fd078e04620b4c8bf1cba046209ec2a723fe144a085c0d503fa03dc3ba8037117e022c041806d00e20f941f782b713f206ec0cf8e5d043a278206ac01f01ee03540c5817a81ab03dc00f808b010205a41ad803707220d9c1ef808302f6122c2b29145257e30dc08c4037806e122c8a3808b05f20e6406a91a91082046206ac20307ca01c4045808303fa00dc06a83ef041e091206acbab0df604f408581dd01aa2122122c2b713f1083e08f80370916451c10183e500e2022c041820f043b049461e83d1226e16a419a420f823e01b44f0819e83770f9403883ef055a27e4036820e806f06ec10183e5055a27e40368071006e23341f7820f9462067c0ea89e0806f06ec10183e5055a27e403881fd00da03dc3ba83ef033e347c01b832d13c106ee04582f90732020404180f70376062c1fe41bb840607f404582f9073246a40dd83df09160204041870f030641c410783a7043a478c26e8490843b022c041845115d21242107c3df13de3d6a101c759003e080c045808305f20e6404083dd02aa083c4fe80b30edd083e2459147003e)) (q (ReplayFast.packedGroup 6 0x4b7c0d084bb09aa441c9f6815304de39c4865803702f60b3a15ad0fb1caa118c886424b9caa4374234910c80f72fa472a82b5181201ec86e910d0342092c84b83b1056a3024003914325be0ab425d84d527da441a125c2b51812395403d90dd221a00d402b8f9f00860f3488790211646092c16a82d71f8e4b7c23184d502f643ea03dc07b22190ad6886807b16964372156c59d0b350a9e176883105dd095603682550a422fca150c06d0bea28dc04581891e7a01b42fa803118a20a820e0c1c10aa50a86505809b1fbd0a7e2228e50842f4bec99b4201860e08041a28216851f0b5447e91a70bed0626147801f03121504539418994ce29cc29d8a6d14e60624628850114e226cc534896503e61d2c52a868d0c0201d4531429d83960a04948418994e60a3c036852f04ce29ac0c4829d00da29bc5388c510406295214ec3bf1f4d0a3e4f982690a8e29ca134c26914da27cc2988543051e299c045848b072e298c535806d0bea14043ac86e703a61cf462888dc851f27cc2a18a67136627cc2a1828f14c61404534896500ea29bc0658a7104ce1d44628915a851f299c4b28a63190214044d98a690b16122453242698a7a27ca10ec2af06e216fc2de85f6842b228438041ad929609a412e8d1682f73b3c2054173952a337415a8d9482df01d42db92c5088105060b980bf035a133c5b485d102de007c0bd8141037f15943b74141803e126497e89b71566349c14f814082f705bc4a88173017e06b464584cf035e126c2b38565122a0eac38a416f82de0d840bd416f82e602fc0d68b69186606bc0b7417b82e602fc0d68b69186606bc547817b02df169c89e8b9120120f7c0b783911b16210c401417b837e05ec0b980bf035a133c1e6900907be05bc1c88495043a0854553421d830e05cc05f81ad124e1204241884303d206d407f42159d9a119c2c441bf82e602fc73681ad099e079463c80c11b4105ee0b980bf035a18fc2678ba916d20f3410a80af1cda087400681bf1af634341478fe7207a41140bd41bf92720a3c7ac8f8d1eda38b40df80c112e10a3e772868d0182271a10ecc130fd23ada10acfff1ff23ff45418d36835b1bb42684173817e050e0a18173056e0a3c24741738542133c5b4932682870a745d49237015e01740a185f5035e0f342e884cf1a4e05cc2b38565122a3ecc10a81ad06260ebc855847f043a3d7c6d041ad815e050c0d784cf1a4e05cc2b3891516d20bcc0ee81ad07721ce43ec429d8e3a0a9c0a18ba916d206bc2d282ad053a349c06b8448855b02bc0b992bb0b5d0a9e38e82a19716123a0a1cb69054e050c15086a705dd050e15682a716d217d41e680af05de050c01280d717160abc2df8431015e1594245876b17a60f6c73642ad855a2aca153cb690bea0f3415380af20123adc3d68024854f0ab480482a7173e1eb2153c15b156d0a8615683790ba22acc55a82a10d0a1c72150c6d30ea2229443c8659053f18b4542428f9716133c38e815b13922a2c4bd8abf15ae250c56a4093897e024a0fdc2f90935013621b804c830707ec0c1402b8056286201cc03905e9093e01e824e83c7135c0f14283816a2302125c24b0629028e30180a2848f473c4c0421b84361b820f1c1e31171085e19783471cb108066048953065a0c1a0ecc1d91dba3b0425e8ed883b3332c2658fd2838f39442228e28835314ec7d8416b90c621843cc91ad02d6071c0d441b38a721b4423a855c8347154c01f8cbc80ff01fc4c38a5683230f7c00f83dc83030174141412385660d2483240f586860cf41f540df868e0d14735406183e6279a01fc00d007e006a020cf0f1a0a10e478c403b8b020da44618f1c801b00340208061024600fc00482d3059e00ec1b280f50152117c06f8033030103d602080f50077003401d81a301bf0e5c020400d8082048c01d82d3001a037c4c1819125fa06cc2fa86ed004a12520d9c041007635920c8c04101be03d607a806081bf01041cb804100c2047c004803b0246003400582d302fe037c1b282cf08be09c40c0c233007e00245c5885b0b56182c08c40df9d2e037c4958397053e09ea0bfceed0b061baa06fc89b04f617440d7872301bd01060bf8c51008105fe01d827f00c209dc1158123001205fc0d786eb249905fe09180610076002401f82770456026c167827f0066170c15781af0e461bac8b582db0dde2444651824d0d1a059667b83691261037e4888ca311fe2c9c065824d20d21d2c3db40618722476c020c03f14a50036091803b007e003406d8060801b01040068009000e3a7c091803f0016037c16982cf07aa06cc054811904563514147845922ca246206fc123007600fc13b822b01510106091803b007e010406dd12d015101061cb800d0012001c74f8041003e40a482886911426048c06d86a3007600fc0c08cf7126224a419e83691c5e10aa06dc00d0012001c74f8041003e40a48288691142641ac44d8123007600fc005811f0b92037c06d8645051645ac3fe88130322226434089ed16d624cc3a48565087223540b2853680c3048c16981d9113600fc01d800d0012001c74f838d14260e04020801f20524144348820101b613c40d981b502fe4bf403083c516d5080646e851719ed05fe1c6912b02fd076609182d30012048c01f80a902323d540da81b3042e076412382e70402) (q (ReplayFast.packedGroup 6 0x1b45858b7316ea0f3c10185db1681063602e806d0362076c586818d1399076e9b981b18a7601b458789e916f20f3c0fa821f0e5206a20b5c1b102d62df20d8c10716ed06b6312913482d701b44f58b7b094a2d1a0adc10700da2acc0ad816b156e2ad455889bb031b14ec20f872b116505ae0838fb303ca01946d081f50529056e03692f48257017430e8654823b482c2b040c78a523bb202cc059020e008c5e9850905ee031a03ec1ad26cd016601191452222041c1298bd30062009c13f847301c6142417b84bb09aa0e0451b8059211a41dc505807d1ab9016615981b108da0162083c023020e122c51d81af1fee0472083c023025601b42fa8106823b009c08c4107823a0a840ad810700461004245811d0749056e08e82a114a5051e0138a52820f056c011848b020e026c0a381af14763fdc2af415b828e0474011827f1782294a0a3c027023a051c0abca3714c5051e0118027025709fc08ec10700460e5c0128bd3023a026c00d411d80460e5c0128bd302321594245810700da008c1cb8025023a14045e9813908020c5461c84850ed61a7a08ec023072e00945e98139023a10a4200411d80460e5c3b98024822b1f7c1f0410783fa008c48340fd8c06157a07cc2e304fd03de2d38210819f0ab45118324814303f416e409992ca28cc53140839cf608140ad8a0e806f3de47ac84331ec5008e01180368103017404d8da100ca02640f2402380460b3a038cab5154e136c55840238046122c8a38081058a01c2040c0f901ee022c0418023091604748a385650416041c04082f900da0454354887309ea525405084b90d6e0a3401b40a18416498c39c873b0c1219f410d84d50b561634119882480e3008c04580830916451c35a808b0106082c04083fd020e13a40508070819b3d9c7b984651b9d0286050820b0116020c01b8391063a0332038c08b010644dc2b98571014203dc07c82f900e209e44c18767019e18a2011c12b014a102c07b820b0116020c040802301f21cdc0ab85068257094c105808b01ee03e409581db12fe0fdc01881188257022c040825300da051c889871f0416020c095873b031a0284284800f02d60e6c6ee416b8416022c040808301f23c84271801a828f088427c85068257082c04580f701f20454354887309ea141a050c20b020e022c07b80f900da0bcc0b58bff028e045435480a110e613d46459247085a04ac3ac9112828f0bcc0b5808b0106051c20790c6828f03dc07c801f0eea041c27482f302d62ffc07b80f90116041c040808300da44dc0188c8b1a3a15cc2ba9113220a17ec4028501028e0d6c1838ad886b705ac17980f701f2007c3ba810705f201b407f8ce907921df404d864f0ef6105c5a84307961e2c0c5808885160d05ae07b80f9003e022c01b87750416041c040808300da0a340118115060e13a46458c01226a22fc0b5430781f203dc105808b0106020401b828d0046045416a801f0eea041c20782bd08050bce01b820b0116020404180f701f225fc179829113b904ae5c184fd194d04763f18778820f0c1c08e88bf025616b41b893a10116020c07b80f9006e294c8ed81070232033c0528628823b0c1c09586a30116020404180f9041604742728f20823b00dc07b80f90eea082c17c8a41072204ac2d6808b0102020c16987671306025c01180cf022a047218ec76712fe44bc1104307859e00da095c12b0d3a1a6c04580f7010644dc01b8a9d05a60b3c1eb90c682d7476c048412b806e1424245808b01064a643d340cd87c20c1a01fc4bb027e349c53a803f015203345634095825612ec44d8d2706ca093400f8b63019624440079069012a1a3c159839106ce0d6c18e816a86cf007c0658b6302560f0c1f785f70d862c9c0a7891f01ca109a0b5c8e1166214e44ea8edf108e11ac0b543658976046e095811a86b72b7c5c68b32844f0fe411343599dfe3cfa1a9c34306563a6a1a2c4370c450d065828e8914cd0b2e165806d13490cee50289ab07122882197c66f1cbd067e4f982fd12b104e610e8138828707ec13b41398272050c0fd819e828704e41698142827302fc15785c302710b8e2e18319033b06740e0c271072d016e02d81c0833b06742d38a52833b476c171822b059e06745ff8ccc85c702142fa419d87ae1c7209cc13917a63812042c085004e00cc04580bf1c09021619781410b860abc013833b05c600cc116801f0cba1d5c03689510d260dac0ce8813010a3e244ab896b199d0cee1978141006608b42e182af004e007c036803b12ae37f46f884671bf10cbe16785c3055e009c1714327804e381218ec3d725750c5627b85048623026c02e8da1061f026455b430b8066361a183c3cb009d0bde283803127ed0bd6365843719c5046e37b811a85e70f5c8fa42ed93420bb403c807712990bb64b380751369027604e80a5090d0b9e17388c51a9d0b9e21a843920810b7e01981fb941a0be424a81fb0aca09cc97e82f923820f349df82df055e06bc53d86eb05a60a1c1008ca300350b7e17c91c1277e1c8453d8fa1059d0b5e1678eb6857f292c4d78a3d149e026452242bb83964a3a15bc00d25b50ad697686bd25d50ab62c1831d05450a1e7f685ce84af3c1c2b0424f8c9e0a1a125c2570bb617fa03dcf7b00f6092c12782ad1caa01ec125808b0486443415a91451812) (ReplayFast.packedGroup 6 0xec02c8bc1011a017404b81850272142425d898f14c62d144ed80731ac634246ab868d111d025e01d805902ad020e04d803b00b22f0431d84b7035e06142448d9b18d5020631d9159242e04e40ce403b810200ec58f8b450d662d0c3a885dd131e31e4509809b13b607cc0a680971602246c59d80b90076276c5808bcb18f2026c00f80a70106285205cc9171226263c5a38021165a49dc59c862b0252140459e409790022d02040cb4500762c7c63c8a1301362c0404b8b4700421ed4596403b813631e4509822b0076036c59683e901ae276c00f8b47168a2d0c6a28b390c56245c489898f160204a459e8e970a022cec15b811a8077026c509822b131e28540718b2d13b600ec0b380b90ab603940a78b3d1d2e068c06880811b0d00ee5d48a1501c6284c04d822b13b6050c5968a1301363514115898f06f22c0401d814f167a3a5c25881950649038e63c809b142608ac14582ef054e484c18d8eec81b70a2c819839e81af284c04d8d450931029e61a83d70dd207440ee8239253e297438b4097803e016463c809b05ca0de450a89db0107263c596803b029a2c7a040c08304ea0202041c059010607ec13c4083803e2854580809b04562f2c49182b28103020402c809b0722351424a40818ab609fc13c80571ce2294a034d2df04fd016604d80330c7601648ac825080b3026c10783b3041e2d0404d863b006600541608b7100b20e7c6d68b4716022c7c0d58b4480b32d1c5968b01163e00845a2403b824a0f0c07240258afe0fba011c025007616fc2e8873f0e621aac053808100b2041c01180e30f5a228c03482430a0e0c6428486c309ee163c13b84bb23b6464c16989df03d607e44c180970482154c3438b0f27d22c2a01dc0250046125c0418023004a00ec06d8a3700da29bc08386850d5631445388871227e229c4f9852314d9020e0408023225a0b4c16783d517fe035a01dc1070a7e01642d580250e7e1aac0538081004601b41cb8c51034e020c5378a7124de29543bf803b0f7205442884083814e0f2c1f0802300da228c62880831fa9036e24b839681a30f841e583ee81772b644e581251405009602c8119017602040118025223e44b40688ac6804b009406d80a701020164083806d0b560b4c16780fb07c232cc20540db804a02ec0538081020e008c03685a505a60b3c4c1876707c2117c205806904f61d7407c919680d30e5c02c8de6804b036c0348024810735540b540698afa029c350402581fa102c05280db0afa02ec01180a70102041c03680691a220094151827d196501a607e80a501b6008c451805900d20e0452940698176008c49580a700da0a641ba81a3046e0a8c1d1808305962fcc12a8d1f00d20fba07ec2cf0101036e05d8081124a008c8c980a70b1a036c33a848d0816257c16840db81760204492858d0046464c053805901b6468420582d107c20ef447d81a309d1036e01180a7010204fc16980971146036a07cc47d0c8d036e011892b00b208041b98b0523b633d206bc059023102ee0408023014e016406d88d6814f035c04080a7072e03e409c80230175035e0838509014e03e41cb83910e7e04f411982090e66035c02c80fd14bd04f6053839701f204e4011827a81af03e405380d700460e441cb813d226a08ac4958be4827b03e4053839702720204011800f0177125c2fb82d2814f03e4040806d0ba6056c62880a702161a7405d85bf0bdd02ee0838507014e01b40ad816d178e03e404085d318a2042c34e84470e7e0164083802309ee094c46e9113089a04f2053c15b18a202ec04080a7109e056c62885d301f2008c036810b0d3a0a3c8d3831724de09940b5ca6f031e0e72053c15b18a202042e980f902da09540b580a682db056c62880ba82d7314412a84e50565056e07c8139004609fa07cc1070a0e056c011808118a20de40b580f9159105ae8ed815b80b2294c01188a282572ee41ec40bb80b246c2040c10701022ac40368b730c3a05b450e815b1bf9020609589bb00da279c30e8081003e26ec4d5853d01763932095c16b02da2814547806d161a07d40ad80590046187429e8ffd1a8604ac21c8b0082db007c040416b82d60204036816d24ae2de49fd886310c21e648d6801f177a287c05d8c0282db05ac0fa808120f621848d681d5031a06b40fa907b10c61e640ad808109b605b400f8a20831b07d483d8861235a06340b5808103aa3a4417081b115c2189489a8396835b07d483d8861235a06340b5815b010201e40ea84db14e23a4417081ad15dd075600f93fd067506360b5806d072244940c681b182b622420c6cb79121e2c920b5c06d156607d40ad936507c5056e0408059020e008c036805d045a39b455982451b42007c03281f51f7607543aa853d247621848d688df154a4d9499583bf232647ac8fa87d518d6035c012408181022c440408e6d00da27840838b0b0a764062040c10702b60914040415b831a05ac0ad806d07a63f8a0c6c16b031a217c083806d07a62ddc5398b7b13d607d41bd8b29095601b45bd86250c5a44d4578418d820e17540c6816b079e01b429d81f524be1ca423b9256831b05ac1e78621020e01b44f289e7031a1ca4166418d93ca14ec31088b282d7041c55389bb061e2ac20adc379004601b4451868502b60f4c1bc802311461a140b5818d020e)))) (q (q (ReplayFast.packedGroup 6 0x294447488e50e5a299439a8631025229a2057c397033a065c538822d025a081c04589b318a236f40928a73056606dc8aa80af1c0904b6538819d072e04b40bc8a730e961a340cb89b30196314409288170a0229a20bcc19522b231440a3412d833a065c538822d03861a3c09682ab07ae29840bc8269038607e426986bf109a1ebc227422385a608b2110c0f305fa272a10fc71f04a5026662883970116099c2fa80991abd03d61f680c30c7900e601c80f51e760cfc7a240f586920d0c83040399d7e399c07a82b2805b00b401c832e8333075ca02409b833214aa011c023013502de01180b6819f0c1406740998046026201fc023007d067e011819e812b008c04a407f804601fa10dc0230535086601182d6842f008c1434211860a0ad2105c02304ad082618282d88373008c0dc42078046081a04fc023013d081618282308407008c17640cb8046032a0ffc0230a9107f60118e7083f3008c30241f580463c1a0f7c30523dd07ae011823483c3008c0f041e38046091a0eec0231fd9076e011906883b3008c12641d5804632020e8c023173907160118a288387008c47541bd804626520d8c023207d06b60118d268357008c7b441a7804641420d1c0231f510676011889a8337008c50b4195860a15120c7c0231945063601190e8830f008c47f4185804624420c0c305153d05b601191c082d70c148974169804607fa0b3c0231311056e0118984810f008c0434157804625920a8c02312dd053e011898c829b008c4aa4145804625f20a1c023132104ee011898e822b008c4cd41058046262a079c0231291039e011899c81c3008c24a40d38046267a053c6c1066e029a046cf33069e41d2040cb6715d90146815835306b100569d08119002a02042d6873b00a2008c8e0902308fa22ac28e4081a74204642b281390cc219c400a80512742008c8e0808d01a603848b6808104de0bbc28c840a8103008c1b693130aca19845208aa1045e039c28086c50df21fdc37987df07be0202073cc6300350386011856502721984069836d2626005416982cf08160a2c08a40d380a204e49d08023054a05ec16780e0802b0054011808d04de01449d08fed2382034c08c85050aca039c30a87f681cf4dec3fe891881c3006c714824b1565034e34e8023011a088c34d801504de01449d0839100360b5c08c840b240a05141bf88da802b159409c93a10046023452081b901a6140434e82db0276008c52080e5003e023400a82331542462438d80b314a6008c065806724ae156c874833b1e220c0431680c3112624b433f8b0e81a7008c09c808d0372039402893a10a0a294c38c91db24ae156c06981d91cb6176c488405180463fb426b88d90aca04e4046805104f20384373871b01662462070c4d70d4501460118fed09ae23642b381e3158613cc028856502724e8445f8bd90fbe1a8c011808d0dce1c6c37c80b302be45f48ed8ac102d10206508808081af35b4669846d1ad102e600b8b42815f46041718b70814f0b9c81c9035086e352204dc2350135019605781c51cda01948ac831081372ad44b789bb1956029c558406d802e008c046803b14c6263c4ed807300da009c6a18d3708d6333a036c0230136005c2448b3914c6263c4ed8073018a00ec03680f30f0a1f443c087dd01720fcc1bc801714c600ec10c8d0704da2b842e884b68173008c4c7803b002e298c4ed8073011a2f04699409b8136005c5e0409b93b6026c011898f00da2d0400b8a63007601cc00f8b470e9e039c011898f002e298c03982ba814f4fec4328787042d026e0118a15131e005c531803b13b601cc3a089db142a008c4c7801714c61e143cc8137160101b60f989da802f026c00b86a316760edc5a3803b014d005e04d80170eb6034457083ed09122ce43188b01168a2d1c036898f122e244c28089db02522cf200bc09b002e00cc5b885090ab62d04036898f03ee0edc5a28105167a2c045a380b901ae0efc6108d2326660e7c1498291158d035e91c8b448173070c293401781360edc5808b47168a01b44c7855b00662cb467f86df01722d0400b81f716762dc48028105142a2cf473b852703364a8205cc09b0eb603445708489167218c44ed8b39168e2cb41f48b01168a01b44c78917122604a459e8b47076e00ec2808b3b0d46029e2a0901a813702e40198649127e01b401d8ae1131e038400f91591602285404d86391672050c2a28b3b01ae02d42a18783014e46b459f94810bb22cb20a1c0331a790386036898f01722b8401d8aa7029a2d0462b814301c10536036898f13b607cc05c8489154e01b4047895b1672263c570803b014e4b5459f878111b60ba43ee80b303020bec5964143803e256a09ec03b0035046e011849a820f061c38740fd8c3a4b4207dc2f70a1103e697e825281cb01b40468033016e294c00d8dc900da00cc16780b701c6094c9bf8b710232141c23d840b10362762071c06d011a00cc8e080e309121d6c254866081c701b401380b681b70b7c50640d7816a4b52068c033245902e601988ce814f2ce401d8ee9247a4b5204dc1ef1429025e05a833a81070d0c0d084cd11ea18ba040c1bd1a3e0b0c4fc40598b2e3a8a01dc023007601641cb803b00b2020404183f314c5020e01d80590102022c19340818076026c02c822d010602045a340838106) (q (ReplayFast.packedGroup 6 0x451c16740aba5ba503c05e406b80020e5a032c95100ca451c20593d11f7a12240008dc080cb451c205848927a2000406e40558002022a019c13b168e2d1459e855513b5008e3a1806c8003000418580010156039413780f8802f073466440018002192402a806501aa005c6a18031200e10dc05c40178066005c000802300ca015403580d9086e119480040d988ca34ea035c03101a900ce00b80d500ca01540008ccf086e00c46f9402381c60de4032805500d600cc00b82a501d2008a06ac05500ca03b406c803308f60352076c0650abd035632487430171019603580e300ca00cc035805501c60354074c2d3059e2ffc1ea83a9072205a404f40d581aa0462071c0550221035602a8111006201ac02a8033060600cc9bf856080ab03540fe805500d600cc9bf820a81ab038c03580e500ca03941bc801701c601ac06a802281c7039403581dd02da05fc137843081b3094c035c03326fe2dc44c9875b0912036407480e300d607f40b681dd00aa05fc82b406b859e0b4c13d81e10ace03b492181e923ae01aa076c23b07521e92074c3bb01b31d6c0a6801b01d225440a88033091203b4074895101c61d6c0a6801716e226ec554828900ea092408b8aad088621b40a792590a02036455540ed8eb6053400d80e912a22a12074c0330eb6264c9bf88bb01d200240b6840f04f6138c25685670376490c17540e9800e0044571406580660192000c03301ea000420d84b301da192405c8243088a3f142368d931aa23dc48a080e90b3a16ea07ac649017200cc0768001083609ec62c874300ba1f2c2ca8243047e11ac3078d770f7e03a434a40ed80664dfc07680330002264c244816d11ee106a000c033203a083c000803326fe03b6284850701da135471440ed952607f4714400180663664714803317a645147718033053e3ddc887864901724424121862f0f861e441a7809303421334881800109aa01d40b34097812e0632071c0e3022103ae0488a5281a34efc05b4091817a451404840c5869e0aca05ecd6119a211b46ae40bb87ca041c1ef40b188361b2414f40ab8eb60342044c00f011211cc070408981122c0a037c06f0842190c4114089801e2c345878b010bb6056c4e68943223601d456c8af91a8a069c2fa81ce801f2404482815b139a07cc0588b0b0176065c58080f5015601d49b780fd0a6a426c4318865104e22843c385b7001e0a045888b0f26f24a440448121029603aa05dc0b1161627340ad8b0f0ea62c0403a80ba81632c0405e80b105021d6c062820f00410316068922d072e051a058c4891606056c0588b05017a003c5888541139a01d40628a05192e07b47f540bd89122c0c0ad80b1160a101c4e680c50eb616dc0b787810ba220cc5b8922d15b211c4774844316124964502813f192e02d46d140b189122c0c0ad89cd0162092493240b189122c0c107815b139a31445878a0124c902ae58580f5017a2404482815b139a01d49b7886310ca1e643c380bb032e03f407680ab01620a04681814b029204d482540fd81ea056c4e68075053a02ee0ad8a05162e02ec141400f82e218ec00740f58ea62c3a075c02f0ab202ac12981350ec611cc4e186ad087a20742d88424817703ac0ad8a050196072406280c3160602ec31c80b50a7a202c2ae88650f0e1d0402e81712406316c54740eb940a032c58680fd024e072407a80ea824f14f48e240fd961a1d5458b815a81eb072c4328787161a1d544e6928f01ea1d040ad40f582b603145818155034d03ae586875502b6273405d818f01864cb40b0856301ea21aa06cc37901b22acc07e8757029a27e4093854302a20744a2687a90f561e643c380ea81fb036455989f9024e150c1bc81d1156e51341aa87a90f562ac43cc87870eb603f40a6c22d006648aa07ec15101d7512c07540d993f2150c07e864913f2049c2a180cb06f205440e8814d289a2ac43d487ab0eb21e643c391bb155a49e40e580f101b206b207ec1d101fa393204ac18f012a061a0a1c261028504a6397812880f701ec6ce400f801e00820a7c3bf0ad505360f881b28287164c25a413784560812096c1590db504a639d8296823f047c0a9410584be1302073c263068902be0ef843901ad02160c781d90d1a0612039c3b11b760d1c72f402184460b2c11680af010a007c1ea807305fa07fc0a780e70042041409680af00e60674116808505fa039c00f81ff07aa053c36f83ed037a088409486311546050a039c22d010a02bc1ea8072825b0e5c39a4073803e05141cb8f11041a07fc56f82210d1a1d2c010807303e62b74300873503c502160ce80af025a0bf409b8a03041a02d401d80770bc202140b883f311a6337a09bc0af025a0bf450180af025a0bf457780af025a0efc0ff839702f2078c358814d026e229a0bcc2fd02f22b74346838722d604dc18987f5114e1b4c12e835082f30e1c3598137114e508a09bc79d05fa04dc4e5414d870e508a096c22d029a04b41eb80d2825b03cc09680e682e302148ac412d807602bc2f09139025a0e143ce88a70da61a3c0ce83e1072e05e40d5414d81ce02bc110812d024a1d2c34680af070e00ec2f0807902e104b60cf814c82531d2c358821506dd02be0ce80af045a27cc00f83d514e229cc3468c5113660e5c1df812924a6081a094ca7314c20fa4538848902ae) (ReplayFast.packedGroup 6 0x1412004c04906e602cc3ac871502520054174866300be022c034840d00a6103c2b88007001208f43fb80310e3d01a61b980b3057a080c1a080bc80bf01241b980b300d21d6411981ef0b56017c00d4069802a478403440498d86012204ac5e101290126282801580fe014c00a809d009204e407e80f70d3a1a6c0c091db04223c440c680e30602030c04780cb012e03c43c087dd01f503de00a8a53013b2f4c0244091823203e423d84010075005602481390d361a7402981810eb200541cb8391026e09ea042c01504f501fe04780f900ba27e411680531cda36840689365024a35141c880848093020c3ac80530a0203dc8a2809d18a20e5c04882b300fe047c024830d1e7d027601887150dca322c8bf888d059e027439140fd98a20e5c52940f78a02482c3ac917f011e04ac3ac87150dc61b948bf84e911960462005d3cb081e00c49058c8b00162472066ce69068e3de2063cc231d81000e1b0805d00050216159807d803e455403e405f84560334014c03b04e6170c15780f7035e0384138802904560344171805b22d60b6c042816480b7031c167402980ba0384138805b064200a43bf93e080b709c407085c3055e0ca410080fd0482017c02d40fd81ee09c49398a5280530c8c893802881f721541f840f98006006a04acc7101d900060008094810b000404240818002020207ac001168500fe000803e81e700045ad40ed800229ba074c0010431039e000824e81cb0004559406180020182071c00124ad03860008ba881bf000413340dd8002076a06cc00119d9035600081b081a300040d640cd8002063a060c00113ad02fe0008aec8173000408a40ad8002287a055c00116f1028e0008b6c814300044f3406f80022d92029c00101c101160008b7a800700440138bd30002014c6fc84611bea12cc6f991fb038e36fc05580ad008a333c2768437002e368c07080b1099a000c239806f0e11014e2368f17202e2f4c05580ad00a6005c743405388da04243dd80010f8e1d846ee84b32006046c07085650ace11cc2108d3f127a2fa40fe92df2736028411480530a0215c42ba83570d8a028a058c34f00d902b605b885304fe02b40c49016815b02b400880b10d960d32058c90d015a005c0588ded1bf205f46d140b1921a0b1c236803106f902b613f88530312406a055cdff08da406a050cdd708da3dfa04cc2d301070004041807d00ba0f4c0084083810601f4008809380024bd2041c07d006b00d401d407d8002046c00f81be80f7000410d406388d6368a00cc0ff0002018c03d88e31f1233ac21a8c450bea05045d481af1dda1dfc167801900260c841518d4523e101ee1e68f8880c703fc17f88e30b0e3e2421c843319d631140008d1503ba0ae40318565023501b66ff901b08da0042035c00101310196000811a80b300040cd405782be0ac202ac05500024efc7b98f71049e0b3c06888bf25be135407080cd25fa05ea02acd130076009c01883328093044c0f38177185d00d60f28da1018239b2011c0010be9008619889528023004400bd1450035004600d80111e363a2c1a782c908764082008ce8b002240646fe81a11e36009c03e81d7146a405426a8017099a062c8104017802201f478d81d7002e350c7458cf104063f44630827a802f3a2c0088d431fc6058c78d834304be005c80e81d701ce401c6fe9019020a020c0d090152042028409740178002004400b85a714f1005e00080171fc600446a18e8b1ffa1624056901d1e3604c480a872504ee17d200bce8b0022350c7f18f1b0686097c51f80111a86097c7458163027240849be8133098e010c02490152756401a008c00103f6022c1218e8b203a3c6c01a801710321f140cc885d0c5e0b2481086770021005e0b6901d1d16005c7fe84e70abe31a46be9006802f3c6c0eb81dd0116090c74581f503fa4e848038057204240646fe8f83069e18bc266809303421eec80a8cf10f8e104c7e882290aea137a008c1dd1e1a0c92007c3b101be3dea000c06b001e0044635802700024dfc5b88bef004215440078031043d00460078119004e003c0588011001e00041358189019a0004008826b03122f4c2c88055228a44440188649076221743de8765002e289c872401780622f4c02a9145222200441358591000206241d88017001e19241638465126a437a00bc055002e16cc718401790ba1ef43b28649028601642f282f51c6d004600780550896009c00884c5002e345a008c00f00aa112c0008027110e2f4c53886cb19c631b403d400f80aa02fc0118327017211ec0368023004e02fc0078a5300020e02007c023004e02fc02a80650002003c11692dd0c6d003e05c8489001e500c5d7400f8046009c09c80bf00aa0004010925d0c6e004453f85730dd61fcc1b4800e804702fc011805500ca000416980aa804702e424480bf00aa000406a80e300462ebc42980d901ba2372011c0d500aa038c00080210045038e23d80b881b3000453140d581721224032800101b2038c23d914517a6362c08e82bf017e02e402a80d90002038c23d818907aa298c50580d503260e02071c0bf00aa214a06cc0bf00aa214c00080b9031211ec531805503aa0bc206acaa3017102fe05c80bf0912000407d839480f3055c03c80f2817f02e405f847b00aa100403640b980d6015403280010156))) (q (ReplayFast.packedGroup 6 0x16ac02f877f000e011c01b802500e6178c008400782da17340ee8747063e014401640018002001c00a8bd300810056029826f000e021403240078002022407f805318f60224029824304de102400a85b5003200f42a582ff01fe0b3c8ab800702060084017806d02da0774043804f008600e411391471f09014e0448f89076a09fc02a81dd1db50126006827b205a28ac1e4804518b21194024404d8072014a008c433002100ae026864f065a00aa02acb130a95000e0018054806f000c01b405185aa033a020c0030081013e16a817e809b000c142401d95420072025c2d501b901260018e62808f000c3ff40458006339a01fc2d501a100e697e801c8063000ca0e402da5e60072015c0031e5500860018dbe802b000c775401180063982007c28b00390026115801c800f3c54001c00300450016029847b0231000e0448003001200140038139001a0aa2003c0030dea077c5c58006800b003400a80890006003c09c8004801f022400480031a960044235800e802b00340448009004e000c3be8b370062002c13d40118006354a007c0030fd9002e5fa8057078100262e8800b01f200c413d800d0112046462c80090075002e006808917a6000c0024009800600c4053400780060d2c01040038046000c013803118f609fa001c0090056000c007800d005a0222001c00f0112000c006803100960bfc09681df066a193c07640038006001c007803104864ecc0068089002a0224022904d02e9001e0118009001e00c4008800704f604e404c400789760224630835d0b8a4cbc005810f25b6001c04d4011801a02240078011005b04e40258048802300c4016800304860224004800f04f616548b4821304b21ef4826876500220d2473f81011d723b0c0268ec0802b00c402580af0cb50046001803101ae077c68590a3009a4262004c00f000600340088139001100460188089002a02f4159834920ba077c21c8d6b1216132c01c400f801a003c008802b827200c41d64011801e04e4018827f0045000601d80f500ca0044000803e801f00ac007813d01120064009c0e1035e07041cb80e907460644190832500b6351400991f109620ffc28280010306260a015c02b0112011c01d80110162018a023c02b008e10e47144047806205ca015c00f0112238c31f804f00561eec3e3825b00ce07040d780e100a2011c07483a303220c841ab805b05aa0892033c08911c6031c01d803118f6025406a40519f1a0d3c737404f806233cc1a78d7a801f02241d8800f05660d3c046846b1c3100c6006804f0062014416981a500c301ec000803480a300c41698089002a0acc09183491faa039c09c81de809f003401880890096013c024c175066a119c82f4031801a00c49d08089009200161e4805118120ce46d2808906720012028c34f13890126018939b010615d43bf81dd064900c602888bf00620e4474b80490046016645f83cd010a141a028c2170062019c04480510092087402c864f01c60182033c0890c0e0cac1a18e78809300c410b808901fe017c01d83cd0bae22fc1c88e9706ee1f9408c4031842e0774033803106f222fc2b780b300063b6c07480bb03d60122018c1dd00ce3d342b780b31db6008c97580310006024a033c21700ce077415c88bf02da0e44034835f0746455c192857d055a4bf48bb84ff00d713a42824069811203a400880b100c6238a033c0890762018603380ea802b0cf400a40598cda3b1a024c07101c90076577804915ca02fc00e800115e21d343458ae10bb6020402c85410e0a1c9c3948b4e80932bbc0a289cb03e602fc00e800115e21d342808ae115ce176c03a8f1122b5007600e8af115d60514024806900c20f54501808925ce272a00ecaeb028a02fc3aa804900d20efc2e983d71406007456f406985a60122030caf1028a02fc0fb8adf0dbe47dc0d44059916e21e445a88a1230d01260018a8480130034004404581120aa48ca800a80670034159401785aa2ffa006c00d002e01f401a400d804600340dc804504ee005c0148088801b0114006801709c644f46b28032801b0b4c1c882cf00920f540da8017001a04340228023023202a404f80a5045603840b5889903d2082448c4049802e003408692bf036e2b2c93d4045842e0b4a01fc619168d00ce01f805880630344008402380ca008c03580310dae04ea018c06b00ee01e2011c023080a022c0b940238116008c03580310066177c220882d1052209c3c588a511160114011800100d6034c0d180ef08da2d4a022c5df0e9a18645a9865301aa0c2439581c50da900ce000806b168e150459d850101be00ca018c023000201ac6ba80271b2a364c30c85df168d008e000806b0172011407a80770046028c01880f3080e150404580b91aea45143ef8cdd016a02b2011c02301e600c605080b900c201ac07a80770002011405580d901be1d2c8ad850100dd008e05c806b01ea01dc00080450a5a022c01180df1b2500961d880cc802b0d0c1f7400f801e3cfc062909680171f340258024801322b4044400180fe0b4c0048001002a141402480150eb21034207803103a6002c0298571000e2ebc1b140498012000445f81c10122014a000c0150a9e014c97e80f900020162004c04900120054739405f84020222004c00900930054047810a8013476c00a800902ba) (q (ReplayFast.packedGroup 3 0x4944fc801f0069000e9f080018046003400081390002000c0448007001600ec169802700260014306400b804e006a003c00104ee00a47c4400381b60006007808905a6001c000803b000609ec00580488007003c000800301124e8400883c908da0112008c00703ba05b4137804f0099003e000803b001e09ec41b8400801f001c13781dd001e016476d8858801f001c0ee8089059e09bc16980010076003c2eb877f1dda455c18f897300d5003e06482ce800f09fc05b8089059e09e4000803b000e046462c804700620044025800e802302241678001002e00749dc802b0181001e04482790002057c167827f0076) (ReplayFast.packedGroup 1 0x118001000604e40414003800203e4030800101f200fc6d0805d011209e400480030066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35539 : (runProg 6 (evenMask 217) (s35539,get4 s35539 0) p35539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h104 h108 h110 h118 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35539 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7531 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5086 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6130,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6960 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z173,Z3813,Z7664,Z173⟩,⟨Z1023,(R Z5312 u124 124),Z1023,Z1023⟩,⟨(R u104 Z2009 104),(R Z6564 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z7086 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4377 u32 32) u90 90) u96 96),(R Z7839 u110 110),(R u1 Z414 1)⟩,⟨Z1192,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1192,Z1192⟩,⟨(R u108 Z2269 108),(R Z6748 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3196,(R Z7192 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z643,Z4807,Z643,Z643⟩,⟨Z1403,(R Z5787 u100 100),Z1403,Z1403⟩,⟨(R u113 Z2533 113),(R Z6854 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R Z7317 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z7566 u88 88) u118 118),(R u65 Z32 65)⟩,⟨Z935,(R (R (R Z5146 u32 32) u96 96) u124 124),Z935,Z935⟩,⟨Z1788,(R Z6222 u82 82),Z1788,Z1788⟩,⟨(R u38 Z2773 38),(R Z6991 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7694,(R u65 Z237 65)⟩,⟨Z1074,Z5346,Z1074,Z1074⟩,⟨Z2105,(R Z6659 u110 110),Z2105,Z2105⟩,⟨(R (R Z3013 u90 90) u124 124),Z7108,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z463,(R (R Z4530 u32 32) u96 96),Z463,Z463⟩,⟨(R Z1283 u90 90),(R (R Z5601 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,(R Z6775 u110 110),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7216 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,(R Z4861 u100 100),Z689,Z689⟩,⟨Z1471,(R Z5962 u82 82),Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6886 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3445,(R Z7398 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3703,Z7602,(R (R Z87 u70 70) u82 82)⟩,⟨Z969,Z5196,Z969,Z969⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6350 u88 88),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z7015 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3882,(R Z7739 u118 118),(R u15 Z302 15)⟩,⟨Z1092,(R Z5395 u124 124),Z1092,Z1092⟩,⟨Z2143,Z6706,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z7134,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4735 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1301,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1301,Z1301⟩,⟨(R u38 Z2365 38),(R Z6803 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3259 127),(R Z7237 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4945 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1505,Z6026,Z1505,Z1505⟩,⟨(R u113 Z2623 113),(R (R Z6904 u70 70) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R (R Z7484 u110 110) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7639 u110 110),(R u65 Z129 65)⟩,⟨Z985,(R (R Z5247 u32 32) u96 96),Z985,Z985⟩,⟨(R u38 Z1932 38),(R Z6442 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7044 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z349,Z4190,(R Z7774 u118 118),Z349⟩,⟨Z1153,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1153,Z1153⟩,⟨(R u108 Z2176 108),(R (R Z6729 u70 70) u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3140 63),(R Z7169 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,Z4768,Z567,Z567⟩,⟨Z1371,(R (R Z5738 u32 32) u96 96),Z1371,Z1371⟩,⟨(R Z2478 u40 40),(R Z6827 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3318,(R (R Z7263 u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6079 u70 70),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2667,(R (R Z6932 u70 70) u88 88),Z2667,Z2667⟩,⟨Z3542,(R Z7509 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7538 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5110 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1736,Z6158,Z1736,Z1736⟩,⟨(R u113 Z2744 113),(R Z6970 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3827,(R Z7676 u118 118),(R Z190 u100 100)⟩,⟨Z1048,(R Z5325 u124 124),Z1048,Z1048⟩,⟨(R u104 Z2064 104),Z6579,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2976,(R Z7092 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4381 u90 90) u100 100),(R (R Z7849 u110 110) u118 118),(R u1 Z426 1)⟩,⟨Z1201,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1201,Z1201⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z6752 u82 82),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3200,(R (R Z7202 u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4819 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1410,(R Z5850 u124 124),Z1410,Z1410⟩,⟨(R u113 Z2537 113),(R Z6861 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z7359,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7575,(R u1 Z37 1)⟩,⟨Z941,Z5174,Z941,Z941⟩,⟨(R Z1812 u100 100),(R Z6230 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2811 63),(R Z6998 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3864,Z7704,Z249⟩,⟨Z1079,(R (R Z5365 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2112,(R Z6667 u118 118),Z2112,Z2112⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7116 u118 118),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z473,(R (R Z4538 u32 32) u96 96),Z473,Z473⟩,⟨Z1289,(R (R Z5607 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2352,Z6783,Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R (R Z7223 u82 82) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4905 u76 76),Z693,Z693⟩,⟨Z1481,Z5978,Z1481,Z1481⟩,⟨(R u113 Z2575 113),(R Z6890 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,(R (R Z7409 u88 88) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7610 u118 118),(R u1 Z92 1)⟩,⟨Z973,Z5203,Z973,Z973⟩,⟨(R u38 Z1880 38),(R Z6370 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2859,(R Z7026 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),(R Z3974 u76 76),(R Z7746 u118 118),(R u15 Z315 15)⟩,⟨Z1096,Z5407,Z1096,Z1096⟩,⟨Z2153,(R (R Z6714 u70 70) u82 82),Z2153,Z2153⟩,⟨Z3075,Z7142,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1305,(R (R Z5725 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6808,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R (R Z7246 u82 82) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R Z4951 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1509,(R (R Z6035 u70 70) u82 82),Z1509,Z1509⟩,⟨(R u113 Z2634 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7489 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3763,Z7643,Z146⟩,⟨Z989,(R (R Z5262 u32 32) u96 96),Z989,Z989⟩,⟨(R u38 Z1942 38),(R Z6486 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2921 49),(R Z7050 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z365,(R (R Z4211 u32 32) u96 96),(R Z7794 u118 118),Z365⟩,⟨Z1168,(R (R Z5459 u32 32) u96 96),Z1168,Z1168⟩,⟨(R Z2187 u110 110),Z6733,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3154 127),(R Z7173 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4781,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1381,(R (R Z5742 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u49 Z2511 49),(R Z6835 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R Z7269 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6088 u70 70) u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2680,(R Z6945 u70 70),Z2680,Z2680⟩,⟨Z3550,(R Z7514 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7545 u88 88),(R u65 Z24 65)⟩,⟨Z886,(R (R Z5116 u32 32) u96 96),Z886,Z886⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6178 u82 82) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u38 Z2761 38),(R Z6976 u70 70),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z194,Z3831,(R Z7684 u110 110),Z194⟩,⟨Z1057,(R (R Z5330 u90 90) u100 100),Z1057,Z1057⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6593 u118 118),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2984,Z7096,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4472 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2319,(R Z6756 u82 82),Z2319,Z2319⟩,⟨Z3210,(R (R Z7206 u82 82) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4851 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R Z5866 u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2542 49),Z6873,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z7373 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7585,(R u1 Z41 1)⟩,⟨Z951,(R Z5185 u124 124),Z951,Z951⟩,⟨Z1817,Z6302,Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R (R Z7005 u70 70) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z260 38),Z3874,(R Z7727 u110 110),(R u38 Z260 38)⟩,⟨Z1083,(R (R Z5369 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2125,(R (R Z6693 u110 110) u118 118),Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z7124 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z482,(R (R Z4543 u32 32) u96 96),Z482,Z482⟩,⟨Z1293,(R (R Z5659 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u38 Z2357 38),(R Z6793 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R Z7227 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,(R (R Z4923 u76 76) u90 90),Z697,Z697⟩,⟨Z1492,Z6007,Z1492,Z1492⟩,⟨(R u49 Z2596 49),(R Z6895 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7431,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z113,Z3719,(R Z7627 u110 110),Z113⟩,⟨Z977,(R (R Z5211 u32 32) u96 96),Z977,Z977⟩,⟨(R Z1918 u102 102),(R (R Z6394 u88 88) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2877,(R (R Z7034 u70 70) u118 118),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4006 u32 32) u96 96),Z7758,(R u79 Z328 79)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5414,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R Z2159 u44 44),(R Z6719 u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3094 u44 44),(R Z7148 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4750 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1310,(R (R Z5729 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6816 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7251 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4976 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1519,(R Z6050 u70 70),Z1519,Z1519⟩,⟨Z2647,(R (R Z6914 u70 70) u82 82),Z2647,Z2647⟩,⟨Z3510,(R (R Z7499 u88 88) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z156,Z3769,Z7649,Z156⟩,⟨Z1005,(R (R (R Z5266 u32 32) u96 96) u124 124),Z1005,Z1005⟩,⟨(R (R u38 Z1950 38) u40 40),Z6538,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2940 113),Z7065,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4271 u32 32) u96 96),(R Z7806 u118 118),(R Z377 u40 40)⟩,⟨(R Z1179 u88 88),(R (R Z5463 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),Z6737,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3165 127),(R Z7178 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4789 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1389,(R (R Z5746 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6840,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z7287 u82 82) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R Z5055 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6095 u70 70) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2696 u100 100),(R (R Z6949 u70 70) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3564,(R Z7521 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R (R (R Z7562 u88 88) u110 110) u118 118),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5141 u32 32) u96 96),Z917,Z917⟩,⟨Z1771,(R Z6202 u82 82),Z1771,Z1771⟩,⟨(R u38 Z2767 38),(R Z6981 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3848,Z7688,(R u1 Z212 1)⟩,⟨Z1064,(R Z5339 u90 90),Z1064,Z1064⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6615 u110 110),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2991,Z7104,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1260,(R Z5569 u90 90),Z1260,Z1260⟩,⟨(R Z2342 u110 110),(R Z6763 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z7212 u82 82) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z676,(R (R Z4855 u32 32) u96 96),Z676,Z676⟩,⟨Z1447,(R Z5955 u70 70),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z6881 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R (R Z7393 u110 110) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7594,(R u1 Z45 1)⟩,⟨Z964,(R Z5190 u124 124),Z964,Z964⟩,⟨Z1834,(R Z6334 u110 110),Z1834,Z1834⟩,⟨(R u127 Z2840 127),(R Z7010 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z265 38),Z3878,Z7731,(R u38 Z265 38)⟩,⟨Z1088,(R Z5378 u100 100),Z1088,Z1088⟩,⟨Z2135,(R Z6698 u110 110),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z7128,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,(R (R Z4550 u32 32) u96 96),Z492,Z492⟩,⟨Z1297,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1297,Z1297⟩,⟨Z2361,(R Z6797 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z7232 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4938 u76 76) u90 90),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1496,(R Z6016 u110 110),Z1496,Z1496⟩,⟨(R u49 Z2610 49),(R Z6900 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7449 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7631,(R u65 Z118 65)⟩,⟨Z981,(R Z5227 u90 90),Z981,Z981⟩,⟨Z1923,Z6418,Z1923,Z1923⟩,⟨(R Z2884 u40 40),(R Z7040 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7766 u118 118),(R u79 Z340 79)⟩,⟨Z1133,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1133,Z1133⟩,⟨(R u108 Z2166 108),(R Z6723 u70 70),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3124,Z7160,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4757 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1364,(R (R Z5734 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2454,Z6820,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7256 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1536,(R Z6066 u70 70),Z1536,Z1536⟩,⟨Z2661,(R (R Z6928 u70 70) u110 110),Z2661,Z2661⟩,⟨Z3524,(R Z7503 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z3787,Z7657,Z161⟩,⟨(R (R Z1018 u82 82) u88 88),Z5297,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2002 u40 40),Z6558,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7082 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4306 u124 124),(R Z7815 u118 118),(R u104 Z397 104)⟩,⟨Z1185,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1185,Z1185⟩,⟨(R u108 Z2224 108),(R Z6744 u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3182,(R (R Z7186 u82 82) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R Z4797 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,(R (R (R Z5750 u32 32) u96 96) u124 124),Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z6846 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z7291 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5077 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R (R (R Z6955 u70 70) u88 88) u110 110),Z2700,Z2700⟩,⟨Z3574,(R (R Z7527 u88 88) u110 110),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R (R Z7535 u88 88) u110 110),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5091 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6134,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6967 u70 70) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z179,Z3820,(R Z7665 u118 118),Z179⟩,⟨Z1025,(R Z5313 u90 90),Z1025,Z1025⟩,⟨(R u104 Z2010 104),Z6566,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2961,(R Z7087 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7840 u118 118),(R u1 Z415 1)⟩,⟨Z1194,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1194,Z1194⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6749 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3197,(R Z7193 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4813 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1404,(R (R Z5788 u100 100) u124 124),Z1404,Z1404⟩,⟨(R u113 Z2534 113),Z6855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R (R Z7318 u88 88) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7567,(R u65 Z34 65)⟩,⟨Z936,(R (R Z5147 u32 32) u96 96),Z936,Z936⟩,⟨Z1789,(R (R Z6225 u82 82) u118 118),Z1789,Z1789⟩,⟨Z2775,(R Z6992 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R Z7695 u118 118),(R u65 Z238 65)⟩,⟨Z1075,Z5351,Z1075,Z1075⟩,⟨Z2107,Z6662,Z2107,Z2107⟩,⟨(R (R Z3014 u90 90) u124 124),Z7109,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z465,(R (R Z4532 u32 32) u96 96),Z465,Z465⟩,⟨(R Z1285 u90 90),(R (R Z5604 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2349,Z6776,Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R Z7217 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,Z4894,Z690,Z690⟩,⟨Z1478,(R Z5964 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R (R Z6887 u70 70) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3446,(R Z7399 u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R Z7603 u118 118),Z88⟩,⟨Z970,(R (R Z5197 u32 32) u96 96),Z970,Z970⟩,⟨Z1871,(R Z6354 u88 88),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R Z7023 u70 70) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z7740,(R u15 Z308 15)⟩,⟨Z1093,Z5396,Z1093,Z1093⟩,⟨Z2144,(R Z6710 u118 118),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z7135 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4736 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1302,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1302,Z1302⟩,⟨(R u38 Z2366 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),(R Z7238 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4946 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1506,(R Z6030 u70 70),Z1506,Z1506⟩,⟨(R u113 Z2624 113),(R (R Z6905 u70 70) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R Z7486 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7640,(R u65 Z130 65)⟩,⟨Z986,(R (R (R Z5258 u32 32) u96 96) u100 100),Z986,Z986⟩,⟨(R u38 Z1933 38),Z6446,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2912,(R Z7045 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z353,Z4191,(R Z7791 u110 110),Z353⟩,⟨Z1154,(R (R Z5456 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u108 Z2177 108),(R Z6730 u70 70),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3151 127),(R Z7170 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,(R Z4770 u90 90),Z579,Z579⟩,⟨Z1375,(R (R Z5739 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2479 u40 40) u44 44),Z6828,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3319,(R Z7264 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1550 u96 96),(R (R Z6085 u70 70) u110 110),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2669,(R Z6936 u70 70),Z2669,Z2669⟩,⟨Z3545,(R (R Z7510 u88 88) u118 118),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7540 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5111 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1758,(R Z6162 u118 118),Z1758,Z1758⟩,⟨(R u113 Z2745 113),(R Z6971 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3828,Z7677,(R (R Z191 u76 76) u100 100)⟩,⟨Z1051,Z5326,Z1051,Z1051⟩,⟨(R u104 Z2065 104),(R Z6586 u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2977,(R (R Z7093 u88 88) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),(R Z4393 u90 90),(R Z7850 u110 110),(R u65 Z434 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5538 u32 32) u90 90) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2295,(R Z6753 u82 82),Z2295,Z2295⟩,⟨Z3201,(R (R Z7203 u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4827 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1414,Z5863,Z1414,Z1414⟩,⟨(R u113 Z2538 113),Z6862,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z7360 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R Z7576 u118 118),(R u1 Z38 1)⟩,⟨Z948,Z5175,Z948,Z948⟩,⟨(R Z1813 u100 100),Z6246,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2814 63),(R (R Z6999 u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3866,(R Z7708 u110 110),(R u38 Z251 38)⟩,⟨Z1080,(R (R Z5366 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2113,Z6670,Z2113,Z2113⟩,⟨Z3018,Z7117,Z3018,Z3018⟩⟩,⟨⟨Z475,(R (R Z4540 u32 32) u96 96),Z475,Z475⟩,⟨Z1290,(R Z5650 u124 124),Z1290,Z1290⟩,⟨(R u38 Z2353 38),(R Z6789 u110 110),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3241 63),(R Z7224 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R (R (R Z4910 u32 32) u76 76) u96 96),Z694,Z694⟩,⟨Z1482,Z5990,Z1482,Z1482⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6891 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3455,(R Z7410 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,Z7611,(R u1 Z100 1)⟩,⟨Z974,Z5204,Z974,Z974⟩,⟨Z1897,(R Z6378 u88 88),Z1897,Z1897⟩,⟨Z2860,(R (R Z7031 u70 70) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z317 15),(R Z3976 u76 76),Z7747,(R u15 Z317 15)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5408,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2154,(R Z6715 u70 70),Z2154,Z2154⟩,⟨Z3086,(R Z7143 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),(R Z4743 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1306,(R (R Z5726 u32 32) u96 96),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6809,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7247 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1510,(R Z6042 u70 70),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,(R Z7491 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z149,Z3764,Z7644,Z149⟩,⟨Z990,(R (R Z5263 u32 32) u96 96),Z990,Z990⟩,⟨(R u38 Z1943 38),Z6533,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2927 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z374,(R (R Z4212 u32 32) u96 96),Z7795,Z374⟩,⟨Z1171,(R (R Z5460 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2189,(R Z6734 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4785 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1382,(R (R Z5743 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6836,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z7270 u82 82) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z758,(R (R (R Z5011 u32 32) u76 76) u96 96),Z758,Z758⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6090 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2686,(R (R Z6946 u70 70) u88 88),Z2686,Z2686⟩,⟨Z3553,(R (R Z7518 u88 88) u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7553 u88 88) u110 110),(R u65 Z25 65)⟩,⟨Z887,(R (R Z5127 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1762 u100 100),(R Z6182 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2762,(R (R Z6978 u70 70) u110 110),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R Z7685 u118 118),(R u1 Z200 1)⟩,⟨Z1058,(R Z5333 u90 90),Z1058,Z1058⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6594 u118 118),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2988,Z7097,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1235,(R (R Z5544 u90 90) u100 100),Z1235,Z1235⟩,⟨Z2338,(R (R Z6760 u82 82) u110 110),Z2338,Z2338⟩,⟨Z3216,(R (R Z7207 u82 82) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4852 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5899 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2543 49),(R Z6878 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7374,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7587,(R u1 Z42 1)⟩,⟨Z952,Z5186,Z952,Z952⟩,⟨Z1821,Z6310,Z1821,Z1821⟩,⟨Z2829,(R Z7006 u70 70),Z2829,Z2829⟩⟩,⟨⟨Z261,Z3875,(R (R Z7728 u110 110) u118 118),Z261⟩,⟨Z1085,(R (R Z5370 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2130,(R (R Z6694 u110 110) u118 118),Z2130,Z2130⟩,⟨(R u63 Z3025 63),Z7125,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z483,(R (R Z4544 u32 32) u96 96),Z483,Z483⟩,⟨Z1294,(R (R Z5660 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2358,(R Z6794 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7228 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R (R (R Z4926 u32 32) u76 76) u96 96),Z703,Z703⟩,⟨Z1493,(R Z6013 u110 110),Z1493,Z1493⟩,⟨(R u49 Z2597 49),(R (R Z6897 u70 70) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7432 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R (R Z7628 u110 110) u118 118),(R u65 Z115 65)⟩,⟨Z978,(R Z5222 u90 90),Z978,Z978⟩,⟨(R Z1919 u102 102),(R Z6398 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2880 u40 40),(R Z7035 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4008 u32 32) u96 96),(R Z7763 u110 110),(R u79 Z331 79)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z5415 u124 124),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R Z2162 u44 44),(R Z6720 u70 70),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3095 u44 44),(R Z7150 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4751,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1311,(R (R (R Z5730 u32 32) u96 96) u124 124),Z1311,Z1311⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6817,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4978 u76 76) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1520,(R Z6062 u70 70),Z1520,Z1520⟩,⟨Z2652,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2652,Z2652⟩,⟨Z3517,(R Z7500 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3771,(R Z7650 u118 118),Z158⟩,⟨Z1006,(R (R Z5267 u32 32) u96 96),Z1006,Z1006⟩,⟨Z1977,Z6546,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z7068 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4272 u32 32) u96 96),(R Z7812 u110 110),(R Z378 u40 40)⟩,⟨(R Z1180 u88 88),Z5484,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2218 108),Z6738,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3166 127),(R Z7180 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4793,Z618,Z618⟩,⟨Z1390,(R (R Z5747 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6842,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3342,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5062 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6096 u70 70) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6950 u70 70) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3566,(R Z7522 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R (R Z7563 u88 88) u110 110),(R u65 Z29 65)⟩,⟨Z922,(R (R Z5142 u32 32) u96 96),Z922,Z922⟩,⟨Z1772,(R Z6210 u82 82),Z1772,Z1772⟩,⟨Z2768,(R (R Z6988 u70 70) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3854,Z7689,(R u1 Z213 1)⟩,⟨Z1070,(R (R Z5341 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6622 u118 118),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2997,(R Z7105 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4524 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1273,(R Z5577 u90 90),Z1273,Z1273⟩,⟨(R Z2343 u110 110),(R Z6765 u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R (R Z7213 u82 82) u88 88) u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z677,(R (R Z4856 u32 32) u96 96),Z677,Z677⟩,⟨Z1452,Z5957,Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6882,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,(R Z7395 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R Z7595 u118 118),(R u65 Z63 65)⟩,⟨Z965,Z5193,Z965,Z965⟩,⟨(R (R Z1839 u40 40) u44 44),Z6338,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2841 127),(R (R Z7012 u70 70) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z267 38),Z3879,(R Z7732 u118 118),(R u38 Z267 38)⟩,⟨Z1089,(R Z5379 u100 100),Z1089,Z1089⟩,⟨Z2136,(R Z6699 u110 110),Z2136,Z2136⟩,⟨(R u127 Z3056 127),Z7129,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z503,(R (R Z4552 u32 32) u96 96),Z503,Z503⟩,⟨Z1298,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1298,Z1298⟩,⟨(R u38 Z2362 38),(R Z6798 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),(R (R Z7234 u82 82) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R (R Z4941 u32 32) u76 76) u96 96),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1497,Z6018,Z1497,Z1497⟩,⟨Z2619,(R (R Z6901 u70 70) u82 82),Z2619,Z2619⟩,⟨Z3488,(R Z7451 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7632 u118 118),(R u65 Z126 65)⟩,⟨Z982,(R Z5229 u90 90),Z982,Z982⟩,⟨(R u38 Z1929 38),Z6426,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2885 u40 40),(R Z7041 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4146 u32 32) u96 96),Z7767,(R u79 Z343 79)⟩,⟨Z1141,(R Z5424 u90 90),Z1141,Z1141⟩,⟨Z2170,(R Z6725 u70 70),Z2170,Z2170⟩,⟨(R u63 Z3126 63),Z7162,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4758 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1366,(R (R Z5735 u32 32) u96 96),Z1366,Z1366⟩,⟨(R (R Z2475 u40 40) u44 44),Z6823,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3298 127),(R Z7257 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1546,(R Z6067 u70 70),Z1546,Z1546⟩,⟨Z2664,(R Z6929 u70 70),Z2664,Z2664⟩,⟨Z3525,(R Z7504 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z162,Z3793,(R Z7658 u118 118),Z162⟩,⟨(R (R Z1019 u82 82) u88 88),Z5307,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 Z2004 104),(R Z6561 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),(R Z7083 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4308 u124 124),(R Z7817 u118 118),(R (R Z400 u70 70) u88 88)⟩,⟨Z1186,(R (R Z5511 u90 90) u100 100),Z1186,Z1186⟩,⟨(R u108 Z2225 108),Z6745,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3188,(R (R Z7188 u82 82) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),Z4798,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1397,(R (R Z5751 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u113 Z2530 113),Z6847,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R Z7292 u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z788 79),(R Z5078 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6110,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z6956 u70 70) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,(R Z7528 u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7536 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R Z6968 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3823,Z7666,(R Z188 u76 76)⟩,⟨Z1038,(R (R Z5316 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2015,Z6570,Z2015,Z2015⟩,⟨Z2965,(R Z7089 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4379 u32 32) u90 90) u96 96),Z7841,(R u1 Z423 1)⟩,⟨Z1195,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1195,Z1195⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R Z6750 u82 82) u88 88),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3198,(R Z7199 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1408,(R Z5835 u124 124),Z1408,Z1408⟩,⟨(R u113 Z2535 113),(R Z6859 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,Z7340,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3652,Z7568,Z35⟩,⟨Z938,(R Z5150 u100 100),Z938,Z938⟩,⟨Z1791,(R (R Z6226 u82 82) u118 118),Z1791,Z1791⟩,⟨Z2806,(R Z6993 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3862,Z7696,(R u65 Z239 65)⟩,⟨Z1076,(R (R Z5352 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2108,Z6663,Z2108,Z2108⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7114 u110 110),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z471,(R (R Z4534 u32 32) u96 96),Z471,Z471⟩,⟨(R Z1286 u90 90),(R (R Z5605 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2350 38),(R Z6777 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3234 63),(R Z7218 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,Z4897,Z691,Z691⟩,⟨Z1479,Z5970,Z1479,Z1479⟩,⟨(R u113 Z2569 113),(R Z6888 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,(R Z7400 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,Z7604,(R u1 Z89 1)⟩,⟨Z971,(R Z5198 u100 100),Z971,Z971⟩,⟨(R u38 Z1873 38),(R Z6362 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),(R Z7024 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R Z7744 u110 110),(R u15 Z309 15)⟩,⟨Z1094,(R Z5401 u124 124),Z1094,Z1094⟩,⟨Z2145,(R Z6711 u118 118),Z2145,Z2145⟩,⟨(R Z3068 u124 124),Z7136,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4737 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1303,(R (R (R (R Z5715 u32 32) u96 96) u100 100) u124 124),Z1303,Z1303⟩,⟨Z2367,(R Z6805 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R (R Z7244 u82 82) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4949 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1507,(R Z6031 u70 70),Z1507,Z1507⟩,⟨(R u113 Z2632 113),(R (R Z6906 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7487,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R Z7641 u118 118),Z139⟩,⟨Z987,(R (R Z5260 u32 32) u96 96),Z987,Z987⟩,⟨(R u38 Z1934 38),Z6454,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2917 49),(R Z7047 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z356,(R (R Z4209 u32 32) u96 96),(R (R Z7792 u110 110) u118 118),Z356⟩,⟨Z1155,(R (R Z5457 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u108 Z2178 108),(R Z6731 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3152 127),Z7171,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z582,(R (R Z4773 u32 32) u96 96),Z582,Z582⟩,⟨Z1376,(R (R Z5740 u32 32) u96 96),Z1376,Z1376⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6829,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3320,(R Z7266 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6086 u70 70) u110 110),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2670,(R Z6937 u70 70),Z2670,Z2670⟩,⟨Z3546,(R Z7511 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7542 u88 88) u110 110),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5112 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6163 u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2750 u118 118),(R Z6972 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3829,(R Z7682 u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨Z1052,(R Z5327 u90 90),Z1052,Z1052⟩,⟨(R u104 Z2066 104),(R Z6587 u110 110),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2978,(R Z7094 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4426 u32 32) u96 96),(R (R Z7851 u110 110) u118 118),(R u65 Z437 65)⟩,⟨Z1205,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1205,Z1205⟩,⟨Z2300,(R Z6754 u82 82),Z2300,Z2300⟩,⟨Z3202,(R (R Z7204 u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4838 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5864 u124 124),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6870 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,Z7361,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,Z7577,(R u1 Z39 1)⟩,⟨Z949,Z5183,Z949,Z949⟩,⟨(R Z1814 u100 100),(R Z6294 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7000 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3868,(R Z7710 u118 118),(R u38 Z256 38)⟩,⟨Z1081,(R (R Z5367 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2115,(R Z6690 u110 110),Z2115,Z2115⟩,⟨(R u63 Z3019 63),Z7118,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z478,(R (R Z4541 u32 32) u96 96),Z478,Z478⟩,⟨Z1291,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1291,Z1291⟩,⟨Z2354,(R Z6791 u118 118),Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,(R (R Z4911 u76 76) u100 100),Z695,Z695⟩,⟨Z1490,Z5994,Z1490,Z1490⟩,⟨Z2594,(R Z6892 u70 70),Z2594,Z2594⟩,⟨Z3456,(R Z7419 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R Z7619 u110 110),(R u1 Z101 1)⟩,⟨Z975,(R Z5206 u124 124),Z975,Z975⟩,⟨Z1911,(R (R Z6386 u88 88) u110 110),Z1911,Z1911⟩,⟨Z2870,(R (R (R Z7032 u70 70) u110 110) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z318 15),Z3982,(R Z7755 u110 110),(R u15 Z318 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5410 u124 124),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2155,(R Z6716 u70 70),Z2155,Z2155⟩,⟨(R Z3092 u44 44),Z7144,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4744 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1307,(R (R Z5727 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6814 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7248 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1517,(R (R Z6045 u70 70) u88 88),Z1517,Z1517⟩,⟨(R u113 Z2636 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R (R Z7497 u88 88) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z150,Z3765,Z7646,Z150⟩,⟨Z995,(R (R Z5264 u32 32) u96 96),Z995,Z995⟩,⟨(R u38 Z1944 38),Z6534,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2930 49),(R Z7052 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4269 u32 32) u96 96),(R Z7796 u118 118),(R Z375 u40 40)⟩,⟨(R Z1176 u88 88),(R (R Z5461 u32 32) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),Z6735,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7176 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4786,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1387,(R (R Z5744 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u49 Z2518 49),(R Z6837 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z7271 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5014 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6091 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6947 u70 70) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3560,(R Z7519 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R (R Z7555 u88 88) u118 118),(R u65 Z26 65)⟩,⟨Z888,(R (R (R Z5138 u32 32) u96 96) u100 100),Z888,Z888⟩,⟨Z1765,(R Z6194 u82 82),Z1765,Z1765⟩,⟨(R u38 Z2763 38),(R Z6979 u70 70),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,Z7686,(R u1 Z201 1)⟩,⟨Z1059,(R Z5336 u90 90),Z1059,Z1059⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6595 u118 118),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2989,Z7098,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1236,(R (R Z5548 u90 90) u100 100),Z1236,Z1236⟩,⟨Z2340,(R Z6761 u82 82),Z2340,Z2340⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7209 u82 82) u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z669,(R (R Z4853 u32 32) u96 96),Z669,Z669⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5915,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2544 49),(R (R Z6879 u110 110) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z7376,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7588,(R u1 Z43 1)⟩,⟨Z960,Z5187,Z960,Z960⟩,⟨Z1822,Z6314,Z1822,Z1822⟩,⟨(R u127 Z2834 127),(R (R Z7007 u70 70) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3876,(R Z7729 u110 110),(R u38 Z262 38)⟩,⟨Z1086,(R (R (R Z5371 u32 32) u96 96) u124 124),Z1086,Z1086⟩,⟨Z2133,(R (R Z6695 u110 110) u118 118),Z2133,Z2133⟩,⟨(R u63 Z3031 63),(R Z7126 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z484,(R (R (R Z4546 u32 32) u96 96) u124 124),Z484,Z484⟩,⟨Z1295,(R (R (R Z5661 u32 32) u96 96) u124 124),Z1295,Z1295⟩,⟨(R u38 Z2359 38),(R Z6795 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3251 127),(R Z7229 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z709,(R Z4930 u76 76),Z709,Z709⟩,⟨Z1494,(R Z6014 u110 110),Z1494,Z1494⟩,⟨(R u49 Z2598 49),(R Z6898 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z7442 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R Z7629 u110 110),(R u65 Z116 65)⟩,⟨Z979,(R (R (R Z5224 u32 32) u90 90) u96 96),Z979,Z979⟩,⟨(R Z1920 u102 102),Z6410,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2882 u40 40),(R (R Z7036 u70 70) u118 118),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4060 u76 76),(R (R Z7764 u110 110) u118 118),(R u79 Z334 79)⟩,⟨Z1129,Z5416,Z1129,Z1129⟩,⟨(R u108 Z2164 108),(R Z6721 u70 70),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3096 u44 44),Z7151,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4753,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1314,(R (R Z5731 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6818,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7254 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1534,(R Z6063 u70 70),Z1534,Z1534⟩,⟨Z2655,(R (R Z6916 u70 70) u82 82),Z2655,Z2655⟩,⟨Z3519,(R Z7501 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3773,Z7651,Z159⟩,⟨Z1016,(R Z5270 u100 100),Z1016,Z1016⟩,⟨(R Z1998 u40 40),(R Z6555 u110 110),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2946 113),Z7079,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z379 u40 40),Z4284,(R (R Z7813 u110 110) u118 118),(R Z379 u40 40)⟩,⟨Z1181,(R Z5486 u124 124),Z1181,Z1181⟩,⟨(R u108 Z2219 108),Z6739,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3175,(R (R Z7184 u82 82) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4794,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1392,(R (R (R Z5748 u32 32) u96 96) u124 124),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z6844 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3345,(R (R Z7289 u82 82) u110 110),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z765 15),Z5069,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6098 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6951 u70 70) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3569,(R Z7523 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R (R Z7564 u88 88) u118 118),(R u65 Z30 65)⟩,⟨Z927,(R (R Z5144 u32 32) u96 96),Z927,Z927⟩,⟨Z1774,(R (R Z6218 u82 82) u110 110),Z1774,Z1774⟩,⟨(R u38 Z2769 38),(R Z6989 u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z7691,(R u65 Z232 65)⟩,⟨Z1071,(R Z5342 u100 100),Z1071,Z1071⟩,⟨Z2083,(R Z6623 u118 118),Z2083,Z2083⟩,⟨Z3008,Z7106,Z3008,Z3008⟩⟩,⟨⟨Z455,(R (R Z4527 u32 32) u96 96),Z455,Z455⟩,⟨Z1274,(R Z5585 u90 90),Z1274,Z1274⟩,⟨(R Z2344 u110 110),Z6767,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7214 u82 82) u88 88),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z682,(R (R (R Z4857 u32 32) u96 96) u124 124),Z682,Z682⟩,⟨Z1468,Z5958,Z1468,Z1468⟩,⟨(R u49 Z2548 49),(R Z6883 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,Z7396,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z7596,(R u65 Z65 65)⟩,⟨Z966,(R Z5194 u90 90),Z966,Z966⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6342 u118 118),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2846 127),(R Z7013 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z268,Z3880,Z7733,Z268⟩,⟨Z1090,(R (R Z5380 u100 100) u124 124),Z1090,Z1090⟩,⟨Z2141,(R Z6702 u118 118),Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4561 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1299,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1299,Z1299⟩,⟨(R u38 Z2363 38),(R Z6800 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3256 127),(R Z7235 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z4942 u76 76) u100 100),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1499,(R Z6022 u118 118),Z1499,Z1499⟩,⟨(R u113 Z2621 113),(R (R Z6902 u70 70) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z7459 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7633,(R u65 Z127 65)⟩,⟨Z983,(R Z5232 u90 90),Z983,Z983⟩,⟨(R u38 Z1930 38),(R Z6434 u110 110),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2891 104),(R Z7042 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4148 u32 32) u96 96),(R Z7768 u118 118),(R u79 Z344 79)⟩,⟨Z1148,(R (R Z5432 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2171,(R (R Z6727 u70 70) u110 110),Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z7167 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4764,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1369,(R (R (R Z5736 u32 32) u96 96) u124 124),Z1369,Z1369⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6825 u110 110),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7261 u82 82) u110 110),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6070 u70 70),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2665,(R (R Z6930 u70 70) u118 118),Z2665,Z2665⟩,⟨Z3536,(R Z7506 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z164,Z3794,Z7659,Z164⟩,⟨(R Z1021 u88 88),(R Z5308 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2006 104),(R Z6562 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z7084 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R (R Z4326 u32 32) u96 96),(R Z7837 u110 110),Z406⟩,⟨Z1188,(R Z5518 u90 90),Z1188,Z1188⟩,⟨Z2230,(R Z6746 u118 118),Z2230,Z2230⟩,⟨Z3194,(R Z7190 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4802 u32 32) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1398,(R (R (R Z5752 u32 32) u96 96) u124 124),Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6848,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z7308 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z793 79),Z5081,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3577,(R (R Z7529 u88 88) u118 118),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R (R Z7537 u88 88) u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5105 u90 90) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1723 38),(R Z6155 u110 110),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2743 113),(R (R Z6969 u70 70) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3826,(R Z7674 u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,(R Z5317 u100 100),Z1046,Z1046⟩,⟨Z2029,Z6578,Z2029,Z2029⟩,⟨Z2968,(R (R Z7091 u88 88) u110 110),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7842 u118 118),(R u1 Z424 1)⟩,⟨Z1198,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1198,Z1198⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6751 u82 82),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3199,(R (R Z7200 u82 82) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4816 u90 90) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1409,Z5843,Z1409,Z1409⟩,⟨(R u113 Z2536 113),Z6860,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R Z7358 u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R Z7574 u110 110),(R u1 Z36 1)⟩,⟨Z940,Z5173,Z940,Z940⟩,⟨Z1809,(R (R Z6227 u82 82) u118 118),Z1809,Z1809⟩,⟨(R u63 Z2808 63),(R (R Z6997 u70 70) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3863,Z7702,(R Z244 u70 70)⟩,⟨Z1077,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1077,Z1077⟩,⟨Z2110,(R Z6666 u118 118),Z2110,Z2110⟩,⟨(R Z3016 u90 90),Z7115,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z472,(R (R Z4536 u32 32) u96 96),Z472,Z472⟩,⟨Z1287,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1287,Z1287⟩,⟨Z2351,Z6778,Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z7219 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,Z4900,Z692,Z692⟩,⟨Z1480,(R Z5974 u88 88),Z1480,Z1480⟩,⟨(R u113 Z2570 113),(R Z6889 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R Z7408 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7608 u110 110),(R u1 Z91 1)⟩,⟨Z972,Z5200,Z972,Z972⟩,⟨(R u38 Z1874 38),(R Z6366 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2855,(R (R Z7025 u70 70) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z314 15),Z3885,Z7745,(R u15 Z314 15)⟩,⟨Z1095,(R Z5406 u124 124),Z1095,Z1095⟩,⟨Z2146,(R Z6713 u70 70),Z2146,Z2146⟩,⟨Z3073,(R Z7141 u110 110),Z3073,Z3073⟩⟩,⟨⟨Z512,(R Z4739 u76 76),Z512,Z512⟩,⟨Z1304,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1304,Z1304⟩,⟨(R u38 Z2368 38),Z6806,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),(R Z7245 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4950 u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1508,(R (R Z6034 u70 70) u82 82),Z1508,Z1508⟩,⟨(R u113 Z2633 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z7488 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7642,Z141⟩,⟨Z988,(R (R Z5261 u32 32) u96 96),Z988,Z988⟩,⟨(R u38 Z1941 38),(R Z6478 u110 110),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2920 49),(R (R Z7049 u82 82) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z359,(R (R Z4210 u32 32) u96 96),(R Z7793 u110 110),Z359⟩,⟨Z1167,(R (R Z5458 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2182,Z6732,Z2182,Z2182⟩,⟨(R u127 Z3153 127),(R Z7172 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4777,Z586,Z586⟩,⟨Z1377,(R (R (R Z5741 u32 32) u96 96) u124 124),Z1377,Z1377⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6830,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3321,(R (R Z7268 u82 82) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1553,(R (R Z6087 u70 70) u110 110),Z1553,Z1553⟩,⟨Z2671,(R (R Z6944 u70 70) u118 118),Z2671,Z2671⟩,⟨Z3547,(R Z7512 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7544 u88 88) u118 118),(R u65 Z23 65)⟩,⟨Z885,(R Z5114 u90 90),Z885,Z885⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6174 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u38 Z2756 38),(R Z6974 u70 70),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3830,(R (R Z7683 u110 110) u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨Z1053,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1053,Z1053⟩,⟨(R u104 Z2076 104),Z6590,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2981,Z7095,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4470 u32 32) u96 96),(R Z7852 u118 118),(R u65 Z440 65)⟩,⟨(R Z1207 u32 32),(R (R (R (R Z5540 u32 32) u90 90) u96 96) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2318,(R Z6755 u82 82),Z2318,Z2318⟩,⟨Z3203,(R (R Z7205 u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5865,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2541,(R Z6872 u118 118),Z2541,Z2541⟩,⟨Z3417,Z7369,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R Z7584 u110 110),(R u1 Z40 1)⟩,⟨Z950,Z5184,Z950,Z950⟩,⟨(R Z1815 u100 100),Z6298,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2824 63),(R Z7001 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z259,Z3873,Z7722,Z259⟩,⟨Z1082,(R (R Z5368 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2121,(R Z6691 u110 110),Z2121,Z2121⟩,⟨(R u63 Z3023 63),Z7120,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z480,(R (R Z4542 u32 32) u96 96),Z480,Z480⟩,⟨Z1292,(R (R Z5657 u32 32) u96 96),Z1292,Z1292⟩,⟨(R u38 Z2356 38),Z6792,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),(R Z7226 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,(R Z4921 u76 76),Z696,Z696⟩,⟨Z1491,Z5998,Z1491,Z1491⟩,⟨(R u49 Z2595 49),(R Z6893 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,Z7424,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7621 u118 118),(R u1 Z104 1)⟩,⟨Z976,Z5207,Z976,Z976⟩,⟨Z1912,(R Z6390 u88 88),Z1912,Z1912⟩,⟨Z2872,(R (R Z7033 u70 70) u110 110),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),Z3986,Z7756,(R u15 Z320 15)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z5411,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2156,(R (R Z6717 u70 70) u88 88),Z2156,Z2156⟩,⟨Z3093,Z7146,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z519 15),(R Z4746 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1308,(R (R Z5728 u32 32) u96 96),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6815,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7249 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1518,(R (R Z6046 u70 70) u88 88),Z1518,Z1518⟩,⟨Z2645,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2645,Z2645⟩,⟨Z3506,(R Z7498 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3767,(R Z7648 u110 110),Z152⟩,⟨Z1004,(R (R Z5265 u32 32) u96 96),Z1004,Z1004⟩,⟨(R (R u38 Z1948 38) u40 40),Z6535,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2932 49),Z7058,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4270 u32 32) u96 96),(R Z7804 u110 110),(R Z376 u40 40)⟩,⟨(R Z1177 u88 88),(R (R (R Z5462 u32 32) u96 96) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),Z6736,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7177 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4788 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1388,(R (R (R Z5745 u32 32) u96 96) u124 124),Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z6838,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z7282 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5054 u76 76) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6094 u70 70) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2695 u124 124),(R (R Z6948 u70 70) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3561,(R (R Z7520 u88 88) u118 118),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z7561 u88 88) u110 110),(R u65 Z27 65)⟩,⟨Z889,(R (R Z5140 u32 32) u96 96),Z889,Z889⟩,⟨Z1770,(R Z6198 u82 82),Z1770,Z1770⟩,⟨(R u38 Z2765 38),(R (R Z6980 u70 70) u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R Z7687 u118 118),(R u1 Z206 1)⟩,⟨Z1063,(R Z5337 u90 90),Z1063,Z1063⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6598,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2990,(R Z7103 u110 110),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1259,(R (R Z5550 u90 90) u100 100),Z1259,Z1259⟩,⟨Z2341,(R (R Z6762 u82 82) u118 118),Z2341,Z2341⟩,⟨(R Z3225 u118 118),(R (R (R Z7211 u82 82) u88 88) u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z671,(R (R Z4854 u32 32) u96 96),Z671,Z671⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R Z5954 u70 70),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2545 49),(R Z6880 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3433,(R Z7392 u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R Z7593 u110 110),(R u1 Z44 1)⟩,⟨Z961,(R Z5188 u124 124),Z961,Z961⟩,⟨Z1828,Z6318,Z1828,Z1828⟩,⟨(R u127 Z2837 127),(R Z7008 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3877,(R Z7730 u118 118),(R u38 Z263 38)⟩,⟨Z1087,(R (R Z5372 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2134,(R (R Z6696 u110 110) u118 118),Z2134,Z2134⟩,⟨(R u63 Z3035 63),Z7127,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z485,(R (R (R Z4548 u32 32) u96 96) u124 124),Z485,Z485⟩,⟨Z1296,(R (R Z5662 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2360,(R Z6796 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z7230 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4937 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1495,(R Z6015 u110 110),Z1495,Z1495⟩,⟨(R u49 Z2607 49),(R (R Z6899 u70 70) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3465,Z7444,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7630 u118 118),(R u65 Z117 65)⟩,⟨Z980,(R (R Z5225 u90 90) u100 100),Z980,Z980⟩,⟨(R Z1922 u102 102),Z6414,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2883 u40 40),(R (R Z7039 u82 82) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7765 u110 110),(R u79 Z335 79)⟩,⟨Z1130,(R Z5417 u124 124),Z1130,Z1130⟩,⟨(R u108 Z2165 108),(R Z6722 u70 70),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3097 u44 44),(R Z7159 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4754 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1341,(R (R Z5732 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6819,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4988 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1535,(R Z6064 u70 70),Z1535,Z1535⟩,⟨Z2656,(R (R Z6918 u70 70) u88 88),Z2656,Z2656⟩,⟨Z3521,(R Z7502 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3774,(R Z7656 u110 110),Z160⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5296 u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2001 u40 40),(R Z6556 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R Z7080 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4292,(R Z7814 u110 110),(R u104 Z386 104)⟩,⟨Z1183,(R Z5492 u124 124),Z1183,Z1183⟩,⟨(R u108 Z2223 108),Z6740,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3177,(R Z7185 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),Z4795,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1393,(R (R Z5749 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u113 Z2528 113),Z6845,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R (R Z7290 u82 82) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z767 15),(R Z5074 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6099 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6953 u70 70) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3572,(R Z7525 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7565 u88 88),(R u65 Z31 65)⟩,⟨Z934,(R (R Z5145 u32 32) u96 96),Z934,Z934⟩,⟨Z1785,(R (R Z6219 u82 82) u110 110),Z1785,Z1785⟩,⟨(R u38 Z2770 38),(R (R Z6990 u70 70) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R Z7693 u110 110),(R u65 Z233 65)⟩,⟨Z1072,Z5345,Z1072,Z1072⟩,⟨Z2104,(R Z6624 u118 118),Z2104,Z2104⟩,⟨(R Z3012 u124 124),Z7107,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z459,(R (R Z4528 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1282 u90 90),(R (R (R Z5598 u32 32) u96 96) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2345 u110 110),Z6769,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7215 u82 82),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z688,(R (R Z4858 u32 32) u96 96),Z688,Z688⟩,⟨Z1470,Z5959,Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3439,(R Z7397 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R Z7601 u110 110),(R u65 Z70 65)⟩,⟨Z967,Z5195,Z967,Z967⟩,⟨(R (R Z1843 u40 40) u44 44),Z6346,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R (R Z7014 u70 70) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3881,(R Z7737 u110 110),Z300⟩,⟨Z1091,(R Z5381 u100 100),Z1091,Z1091⟩,⟨Z2142,(R Z6703 u118 118),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z7133 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4578 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1300,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1300,Z1300⟩,⟨Z2364,(R (R Z6802 u88 88) u110 110),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4944 u76 76),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1500,(R Z6023 u118 118),Z1500,Z1500⟩,⟨(R u113 Z2622 113),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,Z7460,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7634,(R u65 Z128 65)⟩,⟨Z984,(R (R Z5236 u32 32) u96 96),Z984,Z984⟩,⟨(R u38 Z1931 38),Z6438,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2902 104),(R Z7043 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4189,(R Z7772 u110 110),(R u79 Z346 79)⟩,⟨Z1150,(R (R Z5443 u32 32) u96 96),Z1150,Z1150⟩,⟨Z2172,(R Z6728 u70 70),Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R (R Z7168 u110 110) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4767,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1370,(R (R Z5737 u32 32) u96 96),Z1370,Z1370⟩,⟨(R Z2477 u44 44),Z6826,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,(R Z7262 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6072 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2666,(R Z6931 u70 70),Z2666,Z2666⟩,⟨Z3540,(R (R Z7508 u88 88) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z165,Z3800,(R Z7663 u110 110),Z165⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5310 u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 Z2007 104),(R Z6563 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z7085 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4328 u32 32) u96 96),(R (R Z7838 u110 110) u118 118),(R u1 Z411 1)⟩,⟨Z1189,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1189,Z1189⟩,⟨Z2241,Z6747,Z2241,Z2241⟩,⟨Z3195,(R Z7191 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R Z4803 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1402,(R (R Z5786 u100 100) u124 124),Z1402,Z1402⟩,⟨(R u113 Z2532 113),(R Z6852 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R (R Z7316 u88 88) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5084,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6958 u70 70) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R Z7530 u88 88),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35539 ok35539)
