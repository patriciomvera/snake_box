import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s27599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 778267) (lf 9297915703657241051164) (lf 778267) (lf 778267)) (node (lf 106115557171361) (lf 105012756545548) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194347) (lf 6936804515414115024916) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920940896786378440712) (lf 131952670539816) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 114355585286192) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 9002956955159259398182) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 7084252365015470014480) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878454323) (lf 963875879145439284) (lf 63225878454323) (lf 63225878454323)) (node (lf 189124053745748) (lf 111063493050442) (lf 189124053745748) (lf 189124053745748)) (node (lf 139104664527069) (lf 1062960569982206000) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 9150666003643397701648) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 119861129461846) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443613413) (lf 6789068428839538032652) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 945863680867319876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 2214830097) (lf 1134992876326256668) (lf 2214830097) (lf 2214830097)) (node (lf 1459221260487139394) (lf 882810540257738772) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129454063665) (lf 9002893894868871446548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 15771984011) (lf 1135002771930906670) (lf 15771984011) (lf 15771984011)) (node (lf 1974481) (lf 936846585403932722) (lf 1974481) (lf 1974481)) (node (lf 70926621024313) (lf 846770195413827626) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 936836693155233928) (lf 6862972500923845558288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538661834773) (lf 8855301946572114755638) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126020317460381850) (lf 6124949611188743929864) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105595) (lf 8707691962986127622194) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 95661001654296) (lf 6107127819) (lf 6107127819)) (node (lf 33539064422427) (lf 9298276019115222040654) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781959) (lf 882782497342357516) (lf 16577781959) (lf 16577781959)) (lf 3473693))) (node (node (node (lf 1155205) (lf 3342673) (lf 1155205) (lf 1155205)) (node (lf 1876101) (lf 131951865233436) (lf 1876101) (lf 1876101)) (node (lf 8486466157489704943750) (lf 860288695038050342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 801731996492890150) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094371930122) (lf 10469269532) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 61026184060967) (lf 7896071250339426730030) (lf 61026184060967) (lf 61026184060967)) (node (lf 5704933445) (lf 882810542942093372) (lf 5704933445) (lf 5704933445)) (node (lf 8255266875) (lf 936846584397054000) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 136351925076026) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 7748380183268449107976) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 9002857885863061717048) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537319477261) (lf 1080963973643681816) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 860285394489851912) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742763) (lf 8707745985290935238668) (lf 7315742763) (lf 7315742763)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 11274715176) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461643) (lf 882810541734133802) (lf 129206509461643) (lf 129206509461643)) (node (lf 112434676557187077582389300) (lf 8707691956389057855526) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301985295) (lf 14362894422) (lf 5301985295) (lf 5301985295)) (node (lf 35737416622097) (lf 9150666020136072118318) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995510293) (lf 945863680263340100) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 909830483788398640) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10470203538) (lf 9664364560) (lf 10470203538) (lf 10470203538)) (node (lf 1515577) (lf 1135012667535818816) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 1098953083654111240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 9003002001051137835064) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 16643981336) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091037) (lf 860278797688422412) (lf 16980091037) (lf 16980091037)) (node (lf 13429788193594314408036) (lf 7674611227969055965204) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375413)))) (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 1319067) (lf 7084333436405832597532) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 1098983321835044876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943823) (lf 8117396136133673811988) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731907719) (lf 3441009) (lf 9731907719) (lf 9731907719)) (node (lf 12416524425) (lf 1080956277062533160) (lf 12416524425) (lf 12416524425)) (node (lf 1071971074416623758) (lf 6980100144) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712130743) (lf 1098969576328986662) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429028706310520840) (lf 9150287701274697891856) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 102816619585683) (lf 13825065012) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 114362027933776) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 1062963868517138480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 85765396856856) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184567) (lf 131956025983066) (lf 136902151184567) (lf 136902151184567)) (node (lf 2007269) (lf 9002677717688710758412) (lf 2007269) (lf 2007269)) (node (lf 3490065) (lf 1098986069003403332) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 4362346513) (lf 102265050841116) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 936830092729516052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507192107217) (lf 9002947938064399990804) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 1400973) (lf 819750795330633774) (lf 1400973) (lf 1400973)) (node (lf 102157552558725185994768402) (lf 1098983324385181746) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956283577) (lf 8707746001783609655338) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 7895990169053459496976) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 136351656640566) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 6124985639985762959368) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 9002902918560800620594) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 11677319192) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 9150666042126304673878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642341) (lf 1062926485121531916) (lf 66528037642341) (lf 66528037642341)) (lf 3408159))) (node (node (node (lf 1613957) (lf 3277139) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 1080949679992766492) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027366537) (lf 909832139229970470) (lf 14027366537) (lf 14027366537)) (node (lf 16577880275) (lf 936839987327270950) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 1116999921649516590) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 113261375242286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045651) (lf 945860937725395004) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599003) (lf 846777889042399280) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 7084387473004291375120) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 9150566947541339553850) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17181671632) (lf 9002758780282980319240) (lf 17181671632) (lf 17181671632)) (node (lf 17249050817) (lf 8707746009480191049784) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 12482723864) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 882780300131205128) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 1098955282677825548) (lf 16846266603) (lf 16846266603)) (lf 3440943))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652230) (lf 100066832859176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173196812426) (lf 945860936517435434) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028083) (lf 9002857875967457067046) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 783705503086870544) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446953) (lf 864791188308672564) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151175) (lf 1062957277017636932) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658419772) (lf 103361072824368) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 9298276011418640646208) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 7674674271766769500168) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 9002893916859104002108) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730829) (lf 1135020364117164056) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 860288693293219852) (lf 516151) (lf 516151)) (node (lf 1639378441600868452) (lf 801722100888240148) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 9297942725255005323292) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 860280997248581652) (lf 581699) (lf 581699)) (node (lf 16040714415) (lf 7231970434992514236436) (lf 16040714415) (lf 16040714415))) (node (node (lf 756683911430455428) (lf 3539313) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380318601250) (lf 9298239969427482083368) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 184723389923344) (lf 134148203995184) (lf 184723389923344) (lf 184723389923344)) (node (lf 16577781943) (lf 846770192460939306) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724190736521) (lf 7084306408210998558736) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266796662930) (lf 16643981364) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139091) (lf 1098993770618060882) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 1098993765584617520) (lf 1056887) (lf 1056887))) (node (node (lf 84626873552489231146975240) (lf 1080949679992307736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116998273120780456) (lf 138554572243056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7986815079) (lf 747674510937079820) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 1098992666073170000) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 12953329809) (lf 864776895999770652) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 81370840555540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140753663541456) (lf 1062930883168501780) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 1548429) (lf 7084387489496965791790) (lf 1548429) (lf 1548429)) (node (lf 133605361377491) (lf 882810542673657912) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905708437688) (lf 8707800044979138199594) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570453523) (lf 819734300642934800) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966136882) (lf 105565599039546) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492372788973043740) (lf 666607518621007880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023615) (lf 1098976173398753330) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 100059182432280) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 666607518017028104) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282160193960349040680) (lf 7674674273965792755724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3277145) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 783718697629237288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13960249480) (lf 1062954526560845862) (lf 13960249480) (lf 13960249480)) (node (lf 16309182643) (lf 1062940778772693030) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 548916) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 136351119769646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 1098983325056270396) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250203) (lf 936849882931986480) (lf 16846250203) (lf 16846250203))) (node (node (lf 46732801187861) (lf 9150422809263519252496) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181573280) (lf 828737101985349640) (lf 17181573280) (lf 17181573280)) (node (lf 2105585) (lf 8707800052675719594040) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663780156267462668) (lf 1080969471201902616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 990866691188293640) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 7231871355800711905300) (lf 16040943787) (lf 16040943787)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 864783493069537320) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 1098971775352168490) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355885498596) (lf 882796793409601574) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7600842263877932630150) (lf 864770297587499024) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124835161333678120) (lf 1135007169977434164) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211594469526) (lf 909835982755938374) (lf 118211594469526) (lf 118211594469526)) (node (lf 139105067245805) (lf 909834881834975280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 1080943082922999824) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136297) (lf 131955220676686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1089999768121016514) (lf 882780300735184904) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293449) (lf 945859282820808764) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939724) (lf 1080981565829988376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 882810539720867852) (lf 1564855) (lf 1564855)) (node (lf 16980517101) (lf 909808493555744788) (lf 16980517101) (lf 16980517101)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1564823) (lf 10469408796) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 801722103908155412) (lf 1630403) (lf 1630403)) (node (lf 70926084186217) (lf 9002857866071852417044) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 11745452171) (lf 864786790262145070) (lf 11745452171) (lf 11745452171)) (node (lf 1712335) (lf 846774592856358962) (lf 1712335) (lf 1712335)) (node (lf 8121131113) (lf 1062942977795948586) (lf 8121131113) (lf 8121131113))) (node (node (lf 114909770817677) (lf 9150341744470226436112) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089973376620322962) (lf 1080981565829988404) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1126020867820241098) (lf 134153237332072) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007711) (lf 134148204068912) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 864783491727163416) (lf 3959660571) (lf 3959660571)) (node (lf 136352328261800) (lf 8043744299713359953998) (lf 136352328261800) (lf 136352328261800)) (node (lf 7986798631) (lf 765688909446594572) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 1098993765584797778) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 9298023790048298139676) (lf 352291) (lf 352291)) (node (lf 14430101703) (lf 1098959680724262932) (lf 14430101703) (lf 14430101703)) (node (lf 7852679219) (lf 7231889380094826070054) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (node (lf 129754989936780) (lf 9150422825756193669166) (lf 129754989936780) (lf 129754989936780)) (node (lf 1089990970954113218) (lf 101162049855544) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615731) (lf 828760191729549360) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 79170474770448) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 9298023806540972556346) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 6789149491433807593480) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 7748479288848530505784) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 131948911951896) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 765686709819359240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925227) (lf 846753702739410956) (lf 1925227) (lf 1925227)) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3178845) (lf 2617434119) (lf 2617434119)) (node (lf 100617059377319) (lf 8855220874082240544808) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328513094792527882) (lf 105014769352746) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867061) (lf 9002812839971183280166) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 1116999922857476160) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1080959575597416494) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 909834883244310596) (lf 7852433477) (lf 7852433477)) (node (lf 2072701) (lf 1062950674377408560) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371454885892) (lf 8855301925681393827856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 945830694041813000) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8707809059874974351416) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 688152) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 1098983321566609416) (lf 12685107357) (lf 12685107357)) (node (lf 9224444023324234301610) (lf 8707610881700160389140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326257))) (node (node (node (lf 22541129293829) (lf 3195245) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339370061833) (lf 113260972589096) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300559) (lf 101161445556272) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 936839988938145830) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361898509) (lf 1116971880478343184) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1080966172666970164) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 108858631249990) (lf 8120885333) (lf 8120885333)) (node (lf 141304224719085) (lf 1062957271447273520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 9150548910053085855760) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 14630469716) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258181) (lf 1062924286098735112) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 8707773037675025088580) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 1135043453861691416) (lf 270351) (lf 270351)) (node (lf 96716463925156082222497824) (lf 936825694683004940) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7584211023) (lf 81370840170516) (lf 7584211023) (lf 7584211023)) (lf 3178813))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 90117) (lf 90117)) (node (lf 188431) (lf 783712100559470620) (lf 188431) (lf 188431)) (node (lf 141300197728441) (lf 76972794044428) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343))) (node (node (lf 9740061028098951421958) (lf 3285391) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12416524455) (lf 136350717116456) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416656582) (lf 115461539381296) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130803) (lf 990883184466690086) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398541) (lf 85771570872336) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031319406406334308386) (lf 1080969471201902644) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 189121772027928) (lf 111057654505546) (lf 189121772027928) (lf 189121772027928)) (node (lf 139104664395965) (lf 1098989367538040880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13745439023113) (lf 9298239956233342550032) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023577) (lf 131955757547606) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676933) (lf 6936642381429482881036) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 9002956971651933814852) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 4362346525) (lf 7084369465202851627036) (lf 4362346525) (lf 4362346525)) (node (lf 1459212463387459588) (lf 882786897200971796) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 111225898279995991999184944) (lf 9002902902068126203924) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 6863008546213539004462) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712273) (lf 105015306682418) (lf 1712273) (lf 1712273)) (node (lf 8121032761) (lf 7453367404769078444074) (lf 8121032761) (lf 8121032761))) (node (node (lf 936836693155217544) (lf 7084333429808762830864) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325524299827) (lf 9150449851752004452406) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 630578717843881992) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 9002839868166017318962) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 819750793317302296) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 1080981565829988436) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 936825693676109836) (lf 16577781927) (lf 16577781927)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3162451) (lf 13221601413) (lf 13221601413)) (node (lf 15302197380) (lf 136349911810076) (lf 15302197380) (lf 15302197380)) (node (lf 14027382981) (lf 860290894061338662) (lf 14027382981) (lf 14027382981)) (node (lf 16846332147) (lf 828753594659766310) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094170578948) (lf 10469531676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026049810471) (lf 8855301942174068244526) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433491) (lf 882808887433527356) (lf 7852433491) (lf 7852433491)) (node (lf 8255135803) (lf 97863514603568) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 819734302656217104) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 138550948364346) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 8117315064743311228936) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 7748515317645549535288) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1116992771199516696) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 828737104602660872) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449960491) (lf 936825695286984716) (lf 7449960491) (lf 7449960491)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 819750800968704134) (lf 1080956277062271016) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1053962173398212802) (lf 882798991828877354) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434528969722038816768052) (lf 9002839861568947552294) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 16644595832) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446959) (lf 9298239972726016966702) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045589) (lf 990899676537126980) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 936852081955274800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10000416900) (lf 117657408552976) (lf 10000416900) (lf 10000416900)) (node (lf 35737953558581) (lf 8855401031261475225664) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 801715507442368520) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1062950674377801784) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 16912449560) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 860280996711710732) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1639371844329750628) (lf 765693307493105684) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3391797)))) (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 1319063) (lf 783712102706954268) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 1098955282677751820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943791) (lf 828743702276407316) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520455) (lf 3457393) (lf 11342520455) (lf 11342520455)) (node (lf 101166412513416) (lf 1116985074618368040) (lf 101166412513416) (lf 101166412513416)) (node (lf 1712209) (lf 129749620351024) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 9003074048749571244070) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072140) (lf 9297861653864642740240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213631667) (lf 688180) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 114356189388880) (lf 51133398278219) (lf 51133398278219)) (node (lf 9335178535360133824700) (lf 1098992666072973360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1677893641) (lf 837755296490422296) (lf 1677893641) (lf 1677893641)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876165) (lf 747674507178983436) (lf 1876165) (lf 1876165)) (node (lf 3522833) (lf 8707800062571324244042) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 8855274910680699322396) (lf 10805813393) (lf 10805813393)) (node (lf 125357547602052) (lf 945837291984273428) (lf 125357547602052) (lf 125357547602052)) (node (lf 141303419347153) (lf 8117513229723985657876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 1941675) (lf 8855256906177794457646) (lf 1941675) (lf 1941675)) (node (lf 102158438002440724053245970) (lf 1098976173398679602) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200477940) (lf 909820590197129258) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570207763) (lf 8855220860888101011472) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 138550679928886) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556701) (lf 666607514862911496) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 936846586007912498) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 1080959575597105176) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 9298276037806919712880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642281) (lf 1098955282677366796) (lf 66528037642281) (lf 66528037642281)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 1116978477548601372) (lf 30239724199943) (lf 30239724199943)) (node (lf 13960265924) (lf 990896932522786854) (lf 13960265924) (lf 13960265924)) (node (lf 16577880243) (lf 945847186716229670) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 1135002771930857507) (lf 9731940485) (lf 9731940485)) (node (lf 96218744414351) (lf 11677630510) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 105015977771068) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980598971) (lf 882806686598234160) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004497941) (lf 102264245534736) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 9298276008120105762874) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14765654176) (lf 765686706665242632) (lf 14765654176) (lf 14765654176)) (node (lf 17249018097) (lf 9002893914660080746552) (lf 17249018097) (lf 17249018097))) (node (node (lf 85835946946058649289785356) (lf 1080966172666970136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 891787499385962504) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726091) (lf 747678905225494548) (lf 15906726091) (lf 15906726091)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 105014769811498) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028069) (lf 7453367402570055188518) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 79168327057424) (lf 11745222795) (lf 11745222795)) (node (lf 62125695639569) (lf 12214255668) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 1062957271447494724) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 1062952873400696880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910035) (lf 138548129792016) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558553) (lf 13825114190) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 828737105206640648) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 909830485801779260) (lf 3211529) (lf 3211529))) (node (node (lf 6936696433977169445004) (lf 131948912214040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 828739303625916428) (lf 516143) (lf 516143)) (node (lf 16175177963) (lf 828743699055116308) (lf 16175177963) (lf 16175177963)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 819740897712701468) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 105013292957716) (lf 614467) (lf 614467)) (node (lf 8855513644349823500462) (lf 7305757411287486660628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 9298275998224501112872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513271052884099088) (lf 860288695843356722) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577650871) (lf 882798990016774186) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697059469) (lf 92368640737296) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053390700723) (lf 16912449588) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733439131) (lf 120953259155548) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 1062970465587003440) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 138555109113976) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047274567) (lf 8707610877302113878028) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 9003074071839315427408) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 4630618117) (lf 4630618117)) (node (lf 1319057) (lf 7896071240443822080028) (lf 1319057) (lf 1319057)) (node (lf 12027736546106338197510) (lf 1062954525352886292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663525072) (lf 1098959680724336660) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1941693) (lf 102266258800686) (lf 1941693) (lf 1941693)) (node (lf 120410953375891) (lf 882806688410271800) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477880) (lf 945849387216158762) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 837748699420852240) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 864793388674187322) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492372788973043740) (lf 9002677715489687502856) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958079) (lf 9003074055346641010738) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 105557411659800) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 860278797419986952) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196222757368004648) (lf 828739304229896204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3293529) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 6715398561528040243240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1098983323579875366) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 1098969576328527910) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 138546787147828) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 138550143057966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820741) (lf 891820491177246788) (lf 6241820741) (lf 6241820741)) (node (lf 16846250171) (lf 945857082320945200) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 105562780467216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 119859653066816) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 846751500763267080) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 9002947957855609290808) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 1116998268757737496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11658900734477227950108) (lf 74773770788872) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16846250187) (lf 7453232284685629177876) (lf 16846250187) (lf 16846250187)) (lf 3211569))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174537) (lf 8855301938875533361192) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644899552838074382) (lf 105015306240048) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554908754148) (lf 8707745999584586399782) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1187857) (lf 9663873040) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 864793387331960884) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135254360342678) (lf 936857580520210502) (lf 135254360342678) (lf 135254360342678)) (node (lf 139105067245789) (lf 936856480001851440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691175955) (lf 1116971880478834704) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136281) (lf 136353267253326) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 936823496263729160) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1062952873401057340) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 1135024762163740696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 882782499154460684) (lf 1564847) (lf 1564847)) (node (lf 16980484325) (lf 936830091722620948) (lf 16980484325) (lf 16980484325)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 1564815) (lf 85767544537116) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 860288693830090772) (lf 1663171) (lf 1663171)) (node (lf 62129722695761) (lf 7748515297854340235284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 15772016811) (lf 11677368366) (lf 15772016811) (lf 15772016811)) (node (lf 16174948559) (lf 882810542271004722) (lf 16174948559) (lf 16174948559)) (node (lf 66528306077753) (lf 1098971775351783466) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 9297915697060171284496) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538930286643) (lf 1135039055815114804) (lf 33538930286643) (lf 33538930286643)) (node (lf 990912328639266970) (lf 134148204068959) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 974943) (lf 1099008059235991600) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 11274616856) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 9298122896727891165262) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 801717702841729036) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 1062970465587101788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122437) (lf 3244369) (lf 1122437) (lf 1122437)) (node (lf 417827) (lf 113260167282716) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 860280998456541222) (lf 15503909063) (lf 15503909063)) (node (lf 7986896947) (lf 765703203097755686) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 1116999919636250640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 1062954527768805432) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615707) (lf 846774590507466800) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 1080943082922737680) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 113262180548666) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 6936723444023752441864) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 8117414170323392626744) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 136347495333912) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 74771018940424) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449976939) (lf 7453367388276404027404) (lf 7449976939) (lf 7449976939)) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3244381) (lf 4764917767) (lf 4764917767)) (node (lf 96218610196615) (lf 9150368779262130241576) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519691862294538) (lf 860285396771553322) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528305913909) (lf 7231952430489609371686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301739535) (lf 688163) (lf 5301739535) (lf 5301739535)) (node (lf 35737416622121) (lf 1135002771931168814) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704818709) (lf 936856487451033668) (lf 5704818709) (lf 5704818709)) (node (lf 68727732084845) (lf 1098979471933243440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840616371656237060) (lf 9150449830861283524624) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925142) (lf 9150512907644345892928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 990866690986606600) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9002956965054864048184) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 14362001432) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091067) (lf 1098953083654496264) (lf 16980091067) (lf 16980091067)) (node (lf 1941613) (lf 9002758786880050085908) (lf 1941613) (lf 1941613)) (lf 3162419))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728186064937) (lf 11274977320) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967751) (lf 105015977410608) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896983) (lf 8707800042780114944038) (lf 7986896983) (lf 7986896983))) (node (node (lf 26939175854089) (lf 1134986279256260624) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 1135009369000722484) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839167513) (lf 1062958370959122502) (lf 5839167513) (lf 5839167513)) (node (lf 141304224719069) (lf 1098986069003108400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 9298122862643030704144) (lf 14429642899) (lf 14429642899)) (node (lf 31339638497305) (lf 16107044948) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852630117) (lf 1098953083654569992) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 936856481612562500) (lf 3260685) (lf 3260685))) (node (node (lf 778273) (lf 756690502795198492) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 945860934504169484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 1062930883168043028) (lf 7584210991) (lf 7584210991)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 155653) (lf 155653)) (node (lf 778263) (lf 6715398554930970476572) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 1062954524816015372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194319) (lf 7453313349478921994260) (lf 16175194319) (lf 16175194319))) (node (node (lf 9740061028098951421956) (lf 3375473) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11342766217) (lf 138549740404776) (lf 11342766217) (lf 11342766217)) (node (lf 936862535504150670) (lf 6979838000) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712130791) (lf 8707854085975643488294) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509398537) (lf 702640712344371216) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 1116998268757737524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 189124053745688) (lf 945870277333106768) (lf 189124053745688) (lf 189124053745688)) (node (lf 9445872513900345131228) (lf 945870276460675120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677910037) (lf 9298275985030361579536) (lf 1677910037) (lf 1677910037)) (node (lf 66524279021593) (lf 136353804124246) (lf 66524279021593) (lf 66524279021593)) (node (lf 1941733) (lf 7674512144379207122956) (lf 1941733) (lf 1941733)) (node (lf 3440913) (lf 9003002007648207601732) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 100066027552796) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259480481796) (lf 891794096455729172) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225898279995991998988336) (lf 936830093333495828) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 7084369475098456277038) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948497) (lf 1062954527366152242) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950943288) (lf 7674728333653995716650) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 12214501430) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605909) (lf 6789032397843495747592) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 9002857882564526833714) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 837765192095219736) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 1135024762163740756) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 990868890009862156) (lf 15503777959) (lf 15503777959)) (lf 3522845))) (node (node (node (lf 1220741) (lf 3195219) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 138548935098396) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 882810541465698342) (lf 13356277897) (lf 13356277897)) (node (lf 16443662547) (lf 846767993437683750) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094371930116) (lf 11274616867) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 91276186993368266130636814) (lf 9150449847353957941294) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5704933397) (lf 891816086688284732) (lf 5704933397) (lf 5704933397)) (node (lf 16980599027) (lf 1062947375842476080) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 8855256889685120040976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1080966172667183162) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17248788689) (lf 747672311913824264) (lf 17248788689) (lf 17248788689)) (node (lf 17249050865) (lf 8117450199120411656248) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 1135007169977434136) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 860290892048072712) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 8707800028486463782924) (lf 7181262891) (lf 7181262891)) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 1035923583082487942) (lf 1134999473396023336) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 981897982089117834) (lf 891806191083634730) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676543674628493180980) (lf 846767996390572070) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956871) (lf 702640708586242064) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688721) (lf 9298276001523035996206) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 107764958167108) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 945859281344233520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85771907383428) (lf 119856431841296) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 9150666030031676768320) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 9002812823478508863496) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 9003074058645175894072) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 113255335444504) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 105012756086796) (lf 532543) (lf 532543)) (node (lf 1639378441600868458) (lf 8707628896098669903892) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424565)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 1319055) (lf 8855220867485170778140) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 860278798225293332) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911055) (lf 8707691946493453205524) (lf 16040911055) (lf 16040911055))) (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 1134999473396285480) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 129755190755376) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 801734195516145706) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849072136) (lf 6420223621556246741008) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133602945163411) (lf 14362001460) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 1062963868517261392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 115455700910128) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3825410069) (lf 864776894657298456) (lf 3825410069) (lf 3825410069)) (node (lf 136902151184553) (lf 138553095848026) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892455) (lf 6789149493632830849036) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 945870277937086544) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 9297996768450533867548) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 140753663541484) (lf 9002956945263654748180) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 12684976269) (lf 9150404811357684154414) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020455122562727954) (lf 860290895269298232) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410315284664) (lf 8117504234619358806058) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422773267) (lf 9150368766067990708240) (lf 3422773267) (lf 3422773267)) (node (lf 64325524299797) (lf 9150666024534118629430) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567320846287716436) (lf 6789068426640514777096) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2056383) (lf 9002947954557074407474) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1116988373152940056) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 860264503768612872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860044900) (lf 9002812825677532119052) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473695))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 56628540203047) (lf 1134992876326518812) (lf 56628540203047) (lf 56628540203047)) (node (lf 13289160840) (lf 105014501376038) (lf 13289160840) (lf 13289160840)) (node (lf 16846315731) (lf 990883183661023270) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279629) (lf 1135002771931029550) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971431) (lf 117659421818926) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 103361073111100) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315739) (lf 891813885987192880) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 837748701165731856) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 113262583201856) (lf 101717107957927) (lf 101717107957927)) (node (lf 17181671584) (lf 765686710423339016) (lf 17181671584) (lf 17181671584)) (node (lf 2105593) (lf 9002920936257845018680) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 12885426200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 936823495659749384) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906726059) (lf 6789149498030877360148) (lf 15906726059) (lf 15906726059)) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061863) (lf 102265856147496) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 1062954526829281322) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 7674728331454972461094) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 819734300642705424) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446929) (lf 1080963973643681844) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 1098986074036666436) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 1098981670956531760) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910023) (lf 9150512881256066826256) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023607) (lf 117661569302606) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 9002839845076273135624) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 936852083566051388) (lf 3227913) (lf 3227913))) (node (node (lf 8117288054694580748428) (lf 136347495596056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 860290892316508172) (lf 1581247) (lf 1581247)) (node (lf 16980484331) (lf 846758097833033748) (lf 16980484331) (lf 16980484331)) (lf 3506487)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 1564827) (lf 837755296490618908) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 81370236190740) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 846758100785922068) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 819750793317351470) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1513271052884099088) (lf 828760194346844210) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2039929) (lf 936842186350526506) (lf 2039929) (lf 2039929))) (node (node (lf 88520417976457) (lf 756683907872915472) (lf 88520417976457) (lf 88520417976457)) (node (lf 133053122240658) (lf 131948912214068) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003542139083) (lf 129755190755432) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 1098999263142838320) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 92362466721816) (lf 1946378259) (lf 1946378259)) (node (lf 136351858475176) (lf 981897974504915022) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274535) (lf 9002758782482003574796) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 9003002015344788996178) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 1581217) (lf 8855301932278463594524) (lf 1581217) (lf 1581217)) (node (lf 12027736550504384708614) (lf 1062930883168428052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 9003074038853966594068) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 1941645) (lf 837765193840148526) (lf 1941645) (lf 1941645)) (node (lf 133605092909203) (lf 891813887665029176) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200461496) (lf 1062942977796407338) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10403094675) (lf 864770297587728400) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950764785684) (lf 8855301948771138011194) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1567320846287667228) (lf 6272640657369000624136) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1153058960071049406) (lf 7231970454783723536440) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698373275) (lf 426008) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 747672311309844488) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860044840) (lf 8707691942095406694412) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3342681) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 7084333443002902364200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519692063694914) (lf 1098969576328912934) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 6789203551122010554406) (lf 2007157) (lf 2007157))) (node (node (lf 1140973579) (lf 12885426211) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260750) (lf 9150512897748741242926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852499029) (lf 891820484734795844) (lf 7852499029) (lf 7852499029)) (node (lf 16846119099) (lf 990893079265738800) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371656237074) (lf 864770298930003984) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 882780298319101960) (lf 876645) (lf 876645)) (node (lf 2105537) (lf 8117513249515194957880) (lf 2105537) (lf 2105537))) (node (node (lf 86322065875085) (lf 1135012667535654936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559227) (lf 1062954524547579912) (lf 12953559227) (lf 12953559227)) (node (lf 16846250155) (lf 7674593213570546450452) (lf 16846250155) (lf 16846250155)) (lf 3244337))) (node (node (node (lf 22541129293831) (lf 3342697) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999399) (lf 9150449844055423057960) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300615) (lf 101159298072624) (lf 114912858300615) (lf 114912858300615)) (node (lf 138555110105316) (lf 9002893904764476096550) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9346855575561) (lf 79170474541072) (lf 9346855575561) (lf 9346855575561)) (node (lf 91882494649641645491159056) (lf 12482723892) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135254360244374) (lf 945864779774967878) (lf 135254360244374) (lf 135254360244374)) (node (lf 139105067245757) (lf 990899676335603760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691175943) (lf 1134986279256752144) (lf 3691175943) (lf 3691175943)) (node (lf 35737953542185) (lf 138552290541646) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 8707800026287440527368) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 1098981670956892220) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615890572) (lf 1117024657037197336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 891789698409218060) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 945837291111579668) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 855771900466610318) (lf 963856087936040988) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1728707) (lf 828743701672427540) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8117450179329202356244) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885902347) (lf 3449251) (lf 2885902347) (lf 2885902347)) (node (lf 12550758539) (lf 95663149187118) (lf 12550758539) (lf 12550758539)) (node (lf 16174948559) (lf 882803389875388466) (lf 16174948559) (lf 16174948559)) (node (lf 8121131065) (lf 9002812842170206535722) (lf 8121131065) (lf 8121131065))) (node (node (lf 936828446616682632) (lf 783705503489703952) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579221) (lf 102266795671606) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126020867820241050) (lf 1099008064269221996) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 909407) (lf 6936804531906789441586) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 1080956277062172696) (lf 3959644179) (lf 3959644179)) (node (lf 33539064487979) (lf 9150566958536455831630) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 828739301008605196) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1099008059235991656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 13221568645) (lf 13221568645)) (node (lf 1384581) (lf 10469670940) (lf 1384581) (lf 1384581)) (node (lf 14430036103) (lf 105014500917286) (lf 14430036103) (lf 14430036103)) (node (lf 8255332403) (lf 8707628905994274553894) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 105564793733166) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089990970752647314) (lf 1098983324787834936) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 882803388063301680) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 1134986279256490000) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 12482936890) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553297944732) (lf 7231871349203642138632) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 846777891995222072) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537051025421) (lf 864791188308672536) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 105012487651336) (lf 1548349) (lf 1548349)) (node (lf 8255283307) (lf 7674728317161321299980) (lf 8255283307) (lf 8255283307)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3277149) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 819747494782468136) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 860288695306485802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329169461) (lf 7674674288259443916838) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301723147) (lf 688195) (lf 5301723147) (lf 5301723147)) (node (lf 26941189333009) (lf 8855401021365870575662) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852433429) (lf 936856481008582724) (lf 7852433429) (lf 7852433429)) (node (lf 70926889558125) (lf 882808885621522480) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85771907383428) (lf 9298023783451228373008) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 1080969471202066496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 74773770403848) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 990893080071340088) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 14630469656) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 860268902083624972) (lf 12953559197) (lf 12953559197)) (node (lf 68727060930667) (lf 765693303735009300) (lf 68727060930667) (lf 68727060930667)) (lf 3227955))) (node (node (node (lf 9739988966106397196292) (lf 3260781) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 117659019165736) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858267791) (lf 107764957872176) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896951) (lf 9002947947960004640806) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143082815497) (lf 6420169578360718196752) (lf 18143082815497) (lf 18143082815497)) (node (lf 30240126951443) (lf 12885426228) (lf 30240126951443) (lf 30240126951443)) (node (lf 8120885273) (lf 1098987168514957382) (lf 8120885273) (lf 8120885273)) (node (lf 141304224719037) (lf 936857579513495600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 9150566924451595370512) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119897) (lf 16643981396) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693637) (lf 6124985642184786214924) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 8707800059272789360708) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 7084306414808068325404) (lf 221207) (lf 221207)) (node (lf 96718788228421268288176160) (lf 945832893937762316) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449927727) (lf 1098959680723877908) (lf 7449927727) (lf 7449927727)) (lf 3375425))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 86441664369572614215221262) (lf 6862972507520915324956) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 1062926485121916940) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194287) (lf 7748461254658811691028) (lf 16175194287) (lf 16175194287))) (node (node (lf 92918464454791) (lf 3408241) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 9150512894450206359592) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071971074416656526) (lf 12818645040) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712130775) (lf 1062940778773151782) (lf 16712130775) (lf 16712130775))) (node (node (lf 82208726765350394861289480) (lf 8855139796094808195088) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 92487031319405306755432466) (lf 1135012667535654964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 189124053729304) (lf 990906273606893648) (lf 189124053729304) (lf 189124053729304)) (node (lf 9445872513900345131196) (lf 114356189265968) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18143619751945) (lf 783712100156669976) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719529) (lf 138552827412566) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443547845) (lf 8707529812508821061644) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 1062957271447568452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 873778601320824964) (lf 3244363) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346521) (lf 7084387479601361141788) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 909808494965243924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111225898279995991730552880) (lf 8707800032884510294036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 1548459) (lf 100067235512366) (lf 1548459) (lf 1548459)) (node (lf 102158438020456222141603906) (lf 1098976173398417458) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554745) (lf 882798992432857130) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 783705505637187600) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 131953610063926) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398294557) (lf 630578721601978376) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 9002893911361545863218) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 864786790262095896) (lf 10537361547) (lf 10537361547)) (node (lf 94902964506261946789871642) (lf 1117024657037197396) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66528037642343) (lf 76972793659404) (lf 66528037642343) (lf 66528037642343)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3227987) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 927827290783072284) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027382921) (lf 882796792805621798) (lf 14027382921) (lf 14027382921)) (node (lf 16443662515) (lf 882796790993518630) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940491) (lf 11274838056) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 9298023799943902789678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995625029) (lf 936852082962071612) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599019) (lf 1098976173398310960) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 9150404794865009737744) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1135009369000935482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832771233) (lf 8707610875103090622472) (lf 14832771233) (lf 14832771233)) (node (lf 2105597) (lf 882806689014251576) (lf 2105597) (lf 2105597))) (node (node (lf 51131384569877) (lf 864793387331960856) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 882810539452432392) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040960235) (lf 1062926485121990668) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999046) (lf 7084369471799921393704) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1053955576127045770) (lf 936842187357421610) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187076642734132) (lf 8707709970787567370278) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745239183) (lf 756683904919994384) (lf 11745239183) (lf 11745239183)) (node (lf 35737416572945) (lf 837769590141796404) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 107759119622212) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 990895278289027120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10470203524) (lf 131951059927056) (lf 10470203524) (lf 10470203524)) (node (lf 66524279136309) (lf 9298239982621621616704) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 6936804508817045258248) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 882808888037507132) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730837) (lf 981897974504865816) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 801717705861644300) (lf 516155) (lf 516155)) (node (lf 1639378441399517284) (lf 9002776801278559600660) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 1564833) (lf 9150368772665060474908) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 747678908379611156) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 9002839851673342902292) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342585993) (lf 3506545) (lf 11342585993) (lf 11342585993)) (node (lf 10994520702000933650442) (lf 9150666016837537234984) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 184725470322766) (lf 134153237332016) (lf 184725470322766) (lf 184725470322766)) (node (lf 16577781975) (lf 828755793683021866) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429036952849055752) (lf 756683905725431824) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133603213598867) (lf 16107044916) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 115455701016658) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 1062964968028782640) (lf 1056891) (lf 1056891))) (node (node (lf 3825410057) (lf 10469212184) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897448) (lf 136355548954736) (lf 105565532897448) (lf 105565532897448)) (node (lf 7449944167) (lf 7674593209172499939340) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 1062963868517335120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 1319069) (lf 105563585773596) (lf 1319069) (lf 1319069)) (node (lf 12027736550504854511682) (lf 105013293416468) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507124990160) (lf 9003001981259928535060) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 15906349227) (lf 9297978763947629002798) (lf 15906349227) (lf 15906349227)) (node (lf 102158438020456222074355730) (lf 846777891391242296) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284664) (lf 936842187961401386) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 9297942718657935556624) (lf 5570256915) (lf 5570256915)) (node (lf 11363464596172608782356) (lf 9298276005921082507318) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1567303803656110108) (lf 6936642379230459625480) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2023663) (lf 1062947375842918450) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1135002771930857496) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 630578720997998600) (lf 103916399648939) (lf 103916399648939)) (node (lf 108807751488355205487820840) (lf 6936804511016068513804) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490079))) (node (node (node (lf 1543577607) (lf 3227993) (lf 1543577607) (lf 1543577607)) (node (lf 56628540137479) (lf 9298239962830412316700) (lf 56628540137479) (lf 56628540137479)) (node (lf 13960265864) (lf 91266445205542) (lf 13960265864) (lf 13960265864)) (node (lf 16846315699) (lf 91266444820518) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 426019) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 131953073193006) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1062954528037240892) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315707) (lf 909828284765110320) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801155093) (lf 8855274904083629555728) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 12885590080) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752254009504) (lf 801715503818473480) (lf 140752254009504) (lf 140752254009504)) (node (lf 17249018049) (lf 936849884542795832) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 105558753935384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 945830694914506760) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943819) (lf 6936723450620822208532) (lf 16040943819) (lf 16040943819)) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 1098983323848310826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138555110105330) (lf 7748515307749944885286) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892968591) (lf 837748699420622864) (lf 13892968591) (lf 13892968591)) (node (lf 11215908654132681310224) (lf 1116992771199516724) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254360342726) (lf 1098986069003329604) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852675792886373586534460) (lf 891820483057057840) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 963849490866536464) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 119860592590926) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990851) (lf 846751503716155400) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 8707800054874742849596) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615939732) (lf 138546787287064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 846753702135431180) (lf 1564859) (lf 1564859)) (node (lf 16175177957) (lf 882786895388868628) (lf 16175177957) (lf 16175177957)) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 1237135) (lf 864776894657495068) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 860285395295158292) (lf 1614019) (lf 1614019)) (node (lf 62129856946281) (lf 8707709960891962720276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 837765192095268910) (lf 12550791339) (lf 12550791339)) (node (lf 184725470322704) (lf 860290894866645042) (lf 184725470322704) (lf 184725470322704)) (node (lf 8121147497) (lf 93465468076074) (lf 8121147497) (lf 8121147497))) (node (node (lf 114908697043081) (lf 8855193839290336739344) (lf 114908697043081) (lf 114908697043081)) (node (lf 133053390676114) (lf 138546787287092) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733373595) (lf 129749620686943) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 129749620686896) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 819747494782369816) (lf 1946378251) (lf 1946378251)) (node (lf 1116998273120780456) (lf 1135020364117213262) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7986798663) (lf 7231889365801174908940) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 1062964968028962898) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 9150449837458353291292) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 1098983322371915796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852679251) (lf 765703199339659302) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 3506559) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349197) (lf 8855274920576303972398) (lf 15906349197) (lf 15906349197)) (node (lf 133605361344659) (lf 936849883938816056) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 1098971775352242218) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 9664102416) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950966136852) (lf 9150449853951027707962) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16980353243) (lf 747672308155727880) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 7453331383668640809016) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 5637570584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 860280996443275272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196226605860028456) (lf 9002839847275296391180) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227943))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 95668786282536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 93462716612650) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867093) (lf 801732000116785190) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973575) (lf 12885450816) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 9298086850338686091310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820693) (lf 909834889686761540) (lf 6241820693) (lf 6241820693)) (node (lf 9298289549712696230074) (lf 101162049536048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980840614172431630340) (lf 7896071233846752313360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 136352327729216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 936823494652854280) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 945857083797553208) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 13825064984) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 1062924286098661384) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772246187) (lf 747678908983590932) (lf 15772246187) (lf 15772246187)) (lf 3309873))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 9298023796645367906344) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 105015708942384) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 8117504232420335550502) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854093) (lf 1080943082922508304) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124835161333628944) (lf 102260219002932) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1108003719927611542) (lf 990900776048754758) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067180253) (lf 107759119401008) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838921751) (lf 8855401004873196158992) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542169) (lf 14362001492) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852597349) (lf 990866691792273416) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 7674755369545411149892) (lf 3195149) (lf 3195149))) (node (node (lf 270363) (lf 1135039055815114776) (lf 270363) (lf 270363)) (node (lf 35738222010417) (lf 909804096918732812) (lf 35738222010417) (lf 35738222010417)) (node (lf 1957999) (lf 990873288056373268) (lf 1957999) (lf 1957999)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 2214830105) (lf 1080949679992504348) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 860290892853379092) (lf 1613893) (lf 1613893)) (node (lf 62129722499121) (lf 882786897804951572) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033385995) (lf 3187075) (lf 5033385995) (lf 5033385995)) (node (lf 15772115115) (lf 1080959575597154350) (lf 15772115115) (lf 15772115115)) (node (lf 14027448465) (lf 891810589130145842) (lf 14027448465) (lf 14027448465)) (node (lf 8658034793) (lf 828755796904312874) (lf 8658034793) (lf 8658034793))) (node (node (lf 936836693155233932) (lf 6715398548333900709904) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864371) (lf 105565330604086) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020867820175514) (lf 1099008059235991647) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 115457138689183988937637950) (lf 828760194950823986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127827) (lf 1116985074618007576) (lf 6107127827) (lf 6107127827)) (node (lf 67624059232307) (lf 9298140911126400680014) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911015) (lf 846753699786522636) (lf 16040911015) (lf 16040911015)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3293521) (lf 10000375941) (lf 10000375941)) (node (lf 1876137) (lf 117658213859356) (lf 1876137) (lf 1876137)) (node (lf 127008023109831) (lf 860285396503117862) (lf 127008023109831) (lf 127008023109831)) (node (lf 7718199347) (lf 9002776811174164250662) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206973497100812292) (lf 1597464) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941189316623) (lf 864786791604420654) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241820755) (lf 1098979471933562936) (lf 6241820755) (lf 6241820755)) (node (lf 8255332443) (lf 909824986230177840) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 7084369458605781860368) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508519) (lf 131953878499386) (lf 65424767508519) (lf 65424767508519)) (node (lf 778331) (lf 7453232278088559411208) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 8707709980683172020280) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 12214255640) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026805) (lf 74773166424072) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742795) (lf 882782499758440460) (lf 7315742795) (lf 7315742795)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3293533) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 864783491727261736) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 860290894329774122) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582389332) (lf 828753597881057318) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723143) (lf 1597524) (lf 5301723143) (lf 5301723143)) (node (lf 62125695688745) (lf 9298122879135705120814) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045637) (lf 945863686705791044) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 891816085010481200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85771907383428) (lf 113259361976336) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1116998268757901376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876579) (lf 1062924286098276360) (lf 876579) (lf 876579)) (node (lf 3227907) (lf 8707854095871248138296) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 16107044888) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980123837) (lf 666609717040283660) (lf 16980123837) (lf 16980123837)) (node (lf 68727060930661) (lf 6936741465019331723284) (lf 68727060930661) (lf 68727060930661)) (lf 3309875))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 119858042454056) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 107758515421232) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798647) (lf 8707809049979369701414) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175837705) (lf 702640710196887568) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439150206995) (lf 105558753935412) (lf 32439150206995) (lf 32439150206995)) (node (lf 8120868889) (lf 936859779543466058) (lf 8120868889) (lf 8120868889)) (node (lf 141304224653533) (lf 1062958370958917680) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 9298140877041540218896) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 16912449620) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564549) (lf 666609713886167052) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 8117513256112264724548) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 92369446043676) (lf 221199) (lf 221199)) (node (lf 96718788228421268019740704) (lf 990868890211549196) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449731119) (lf 6789203541226405904404) (lf 7449731119) (lf 7449731119)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p27599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6640e64a6789a23dfa3d2c8090f4926f636583b4932f180c30085709137227444d437186e226f44cc836d132d26f61c1837314cd0dc61c28371070226f284fcd6f1a4e070c698509d8246202a84dce21098a3e0a84cce2f1f0a133c7ca50978e461ca43824b23881e00d40ab9049084d270e59189c2a12b39a46ed81c31b29424e3a285f10e0d3c4677d8dfd099e3c421dbc3ef076d424601d8063012121ae2e080990ac20a4c43587c58ff61f12591cb2306fe0dac5354b2394ea0dbc591508f9a7634a40e18d208857012421549c39386267c1b489d2a11b04e425e508b8072057c844c01d0121421e2d1859f0e69421614b83b4860b08ec1824ac585ca2b1225dc41d027212ea841c6cb076d40263a29008a103107425d507f90e61dc64308770a0fb1cc47d74fdf8c4e1f1e7ef87c6a0f7036416443b987de0ee283cc3ef0d960ee283bc7370cb21baa83ac22b019a047a16bc3f305ad41ce1f6822d080941c62bc85b2a0df08e404c828ea0db0b4c835c60f0c1615c2211c40f084541a611c80990529419e25087510aa14196228844d08f61102206c7550819418e2bc8426a0c30a0c1ad82689a4b20ac3ba4b05960a35440808d9c960b040c0828d2495df37ac0c58d5093633ee44d889bb15d20e0c57749bb86d60dcc58249b19f7226ec4d8836d1365417e022815ca0bb1ca439086b29b2309f41378d90a0b7351c6af82711af1416639c86eaa0af391c13b8ef69fa3104c2e28fd120a141560198428a0a70fbc32186470769414611c80a1052910a62be84288f7b15f42e0840f0472026401982950f7a10a2409c8611025413e2c58049048541362c4866c8f2321843c8504b881e07147ed9003209320543c9c7fb0f253efe2d28fbea08f05440e6440987da1d5411a8408a08b1d54821c235081541062fd83eb05ca03641634887914a229c443503f81ce047a81ec749081540ee39d83faa07308c4205470d819a03243868067004d40de207857d084940d66d082b11db93fe604c8ff8a06715ec37085e6a0631b143a18734a03308cc80c502b8eaa40aa16cc2d9015a03bc23347db81420a4a091c89f0fb50476091820d023940be0c58deea05b0114121492385be0ba4491502b846a15421a4c3e9069140a63b5880ca04f00bc2125025883201a40778440a04702a423250218ffa407e45787c68f3b229c3ce501d8c4e3f7c41746c58d8e1b142b8501b846240660738120a02f0fb43a78389081940561f6840ca02707fc08550118bf60b7c313500f8bf6091c164481981de2062806c0a908d1402e36181a3075540263008734a00f0fbc36a8734a00b19440a1831483eb19042b886850ce107ce0f9820903e93fce2b08ff30bcd400e19284e5200304a40ac4fff86fe0dbc58f4ffd8b36017421a476b91421daa35ac2330eaa128c2a846b18d6a1c8c3584ffb8dbe179a7fcc02b020202fa7fbc75910153fd62b08ff390ee227c4324ff18dbe138c3324fef8b7e178a7f6c5c10bc53fae37085549fd310942f38fe7901e21ee44c887a9fc71b8433247bd9fc61ef23b1c763112a19927f2c69303020d6a411c8231fc7227c4054fdb8afe00d427284289f93134409581589f4f1a4c0c084f28f07043445288a70f051e3e441878e9d27083410582d70e5e0d722f4c60705ad059e364851c82c3059c00b81608bcb106c74945558bd215542f24633902e0572317c62f0e4a18ca777c5bf0bcd3a4e2eb80b108cd1d8636983b48ebb18742ba86e105e61f4c3ea875d0ec221e443885e10ab216c240bc13502660872004c0fb0012205c7f2802f1d251ece7e487b29d270ad477c4079882e10aa004c0fb01b201e406d80f301a600247f148198c22121a3dac3f305a91c360ea81db0192087409987b48e171c2c390870c8f6b034401381d503b63e9a004cfe71fca00bc0168def005e00a41548c7d1d261d9c3df875d0f6a20640038fdb1c8e002477781d503b6032420c806f043a04cc0134fe79fca00bc77b4f898b123e227f2c58b082e00a4215481f90c2207a7f1c0fb102d3f8638f8627115a3f7e45788849fa7227c411481780523f4c20b858b08551d663ac8816800f001c000859504a53f2644f886c9de3105c7e4482b913e1ef23b3c007000617041494009805e00a40038003056a0aa477c8e930b820a4c3e18767105603440048003015211647784fdd8b8216fc75148498ec621227edc00900023f662c9843290df1d744374fd78b66156c32f4fd58eba20627e9c02f005636827e8c4591f8f3f1c3e14fcf9046227c43b4fcd8e72189a7e5c8a10f693f262c3842a85a30fcc1684fc78ece20aa7e2c7b511421efa7e1c89f0f651f763ee87c191321f027e0c5950b651e1e446878682ff05ec0bf802682fb05f40bc802688170fb42054fbf80de099a7ddc7f1115e228a1fec3e507f919d609b8314810f021c04680268cdf19d42b3866e9f733ee47dd8fbd86fa0d9c4de4fbb9f722c8c1b289d29f730de41b1837713853ede25f84d31e853ed6310861f1ec53ece09b8fb18c8e0c527d7c1d703be08727d6c20d042607c2490c2ed12413cbe797831b1f573eac30f861b1dd13eae77586211ee53cbe7d58ec50c423cba7d5c61f0c363b0a7d4c0671f4f01ac10e4fa585c60bb44964043808610aa7d1c03f02c93e8626084d31c553e7e20784db0845) (ReplayFast.packedGroup 6 0x40ec0135165a07602428b1c0e1051a44ea8b0c2130241457e0d5853903e1457609b8162a033023c80c515b8aca15b43384309853a0c228acc17d0729455e3d18804a2ab08342a85153a2520a5c2058209041a44928a8c72b21e90c261848026a29f0a1416850d98e8e43628a6c22b019a023c08d51238332448a0d3c1a5034e009a8a5c2450515448e1e49122a07b08c481e51498f0e1eb2442c8850c49451e39187290e1145163bf8880a2871d142f8862ca2831a2c39a464b8c961cd289fc22d227b1d4c205513b8bfe0b1a89cc72505ad449e0d49126a26f00cc06151358da60ee2899c6c90a6e1c22898c29721ea084c83c512f879e1cec1fe512d8e8a17c485c512b853615c2894c2970e421c941dc821321e9404680888a704ee0432893c297224b43d439583b8a2471af41d65121912a1ffa88fc25906ba085c2f4511d90de21e288dd0412233407c3c051178a6e153288ac29b0bb1444e3a390cea22305f41ae510f81c211c2886c6d50a41442e2f78570a213032c0638026a20f05f41ab50d58bf24352882c2e101b24402881c03f01a144061fe90dd021543fe4cb8630a1f71b3c87d50fd81ca048287dc1ad061e0eea87cc4a1205543de07390f5852e1ed23d4c79d0f5122ae37687a58f4a22aa879c0e720e943c60318264a027404c0e750ef845e1542876c48b205543ae0d5851ea1d317e4237448588721212873c14d0399439621c848921c71cbc27a50e18446437e3a083fca1bb1e2440250db81ce1ed286cc53b2191435e01d8242a1ab036c23750d39116189a448c80711214346119854ca19f128c866c2330aa1432e3cc8804a19308bc2a650b7905e1e02855c6070f69426e30887b4a10b17fc1644f11a14a3c4283dcd5509b235823c5c10d0f16189a836c8491021418e1f6840ca0c3148c2a647af90261eba825ced91d1e3b2c3de8d9ca077017c030821c90d3081c434478b8f162242813c01b0121403e2bf90b6a01310e427a500381b604327fdc0eb05a13fc6252862e9fd3181c1694fd98286194418b4fd7912a1bba386c03f0e193f461f990aa90d708e44354f9fa0c20992749c40f1fd1270e2bb8fd688370fcc83642d988360b624ddd0a52135248e2bd8ff0917315ec7fd48b785be403a45ac02f20c522ce3639008915f02847e848a787d641ea452c3f3210922861b289ba86e30dc44e1489f85d6248a44ec3e5207510a620784289133103c813488d806a412a3edc5c50fb5218e1078e9290c310447ec4857806a400a1ffc3e507fd0b1e1f582c6852308e4148429584720a52149c23905251176209845c885f10442174435882210d21a5c3e90695095611b825484a308dc1284253846e094a12bc23704ad0b261f582c8858b0fac1624459882611621a3c3e9068d0d161f4834487530f9c1d4428f84720a3a183c23b060d0c0e11d830287f70f941fd43f987ca0fe2212c40f0849202601a8f9e8843103c21044ab882a12aa218c411086110ce2088432886f104421b44a7882a129a257c415095d12a620a84a888df150c23747ab90121eaa403c809100d1fbe40487ee8f9f20243e7478b90121e2a103c863040d1e8e43187a29067218c41947fb90c6215a3c4c8630f111e6643187988fb31fec3ec477f8ff61dfa3b9c7fb0ee50046430801090bf218442f485390c2214a41fc861107d1df6430877c911722344454831911a20c23e5c88d0f951f9644e87e4912b229c45247f3914e1fca3f1c8a70fc5219645788648ecb22bc3b2482f915e20ba3f8c8af0fe11f9e45787e69107220c44a485d91062172428c88310a1216e44c885a9077226441d48279132209a3eac8990fa91de644c8778909b22844264839914220e23e9c8a10fa51ec644f87b08eaf227c3ab4843913e210a38fc8b50e3d22c645c871e915b22c438f4869916e1c7a433c8b30e3d2196456871e8ac3219c2b047b190ca15823d7c8690ac1081e3d782068f5b1eb410347ab8f62081a3d3c7ab040d1d963d3820680231d94008475f8ebe00423adc75b00211d5e3ab8010a18f011c03c43a787ce0e9a1d5c3e707550eb61f383ac8a1b14fc28644738a8611ca238c54308e1115e209845688b7104c22d445588261152256c41509593e8626d8fa0937b0fbc4de5091850a4242206c2350819010e20b80428857105c215508387de420a846c41d211941462e29050a07f08c481f50238836408a806c41b20193f6e2078fdaa0170f9c8054ffd88223ff22f4c3f30bd11d861f787609f13162c7c442d387e60b4a235c41b08d5119620d846488c7106c231435987e20d621aec3f106b90d7e1f8835e8973107425c43bb87de0eea1dac3ef07690ece1f783b286af0fc41ab435b87e20d6a220c4190881119e20d846688d3106c23444bd883a12f2203c3ed080d10161f68404a153106485450c58b1240b27f2c3f11fc9430e0238ef08f2f22743cb42d584c6099c2cf82d4a18304e40b240ed85a203b407380908f531ea410350bf806a109a85ec1592177412421347bb913a1eea3f5c89d0fd542e6303862ca16f198c85ac4272167204c44b50b182522c8a857c791112d06ce0d98166a15b018c037844ca1571cd4167821ca15301bc2d28440a14f03b40758026884f103c2134da59bee3b9c0e18da4a14b130c26e84d91c35374626e84d91ba1428e11183c12143)) (q (ReplayFast.packedGroup 6 0x310c0e1820f042a07ac1f68a17056a3034107821507e6310c2dc81eb140617c461e82e3143d16e60e182b517c10a461f783f107e60fb48ca8c3f0522314c4998a2118a216e41598c3b188630f4191839d15e62a5c50a83cf05c62bec2f88af8944324cc1488c5307e20fbc8ca8c3f0e5a1c9c1f685db1636310c38383230dc22c1c5108c4b87822bea58dc29118a615ec49983f107de465461f836f07da0f8c36c85b9056230ec61e8be10b8202642f3887710fe20ac3be8293017e0b8407f8bb316360a2418f8c4096370fb457e49338522314c1f883ef232a30fc1b7821b041e0fcc1f685b918762c6c62882b3056a310c61e8323073a2bcc54b83f705c23104499828902352c6e1f883ef232a30fc14885b9187606e462985c116360ac40f38be11896026445c914501852c6e2ed8c530e5a0fbc3938c430e0e0c8c370839d15f516e6629872d0e661c9c1f983ed05560a9c61e8c510e0e310c19186e1160e2a84171862d16350a461f883ef232a30fc1f982910b7205840dc9211242630ec1548be10186024c04d920ea427310c0dc8c510e5a0fbc393839d188a2f840f28c4b0e121b945a14c458132030a2dcc2b517c20aac61d8099187a0acc621829106de1c9c39880c3017e072407f8c4b17661c0414486b30cdd0a461f883ef232a30fc10782152426310c1488c5105560ad461d8be1073a16e462581f1039228a22dcc3ef07da1c045a18af5079a2cc2148d2130efe22043ba882b18860fc41f79195187e0fb42dc8be1055230f461d839d0b820a446228c4918961b9459c82e30aa931260f28160988b0fbc1f686d90aaa0b8c59845b998860fc41f79195187e485c61d85b9188a486a2dcc3ef07e616e42df82a50162312290dc0450b120fbc1f986730ada0a9490cc02102c5311636c85e7218615f46225217873a48562e09068a4270a9c61d82b318a217043bf88812426178c2ba8c4ca42730f430e8c4ca4230fbc1f981b903c62f8406180930132026c61d920f9892175c152520d83ca3e8a905c61d1606482654f82e11275481e50b8a1507862882902c6950725480e2c9920180a610d28ffc59320e147e631f8131095547d601c91f38272058a8f8c7270e621aba52ec6d90fbf06e41f1436f86de0fc41f983ed14ba1f7a8f7cc43073a30ea3efd1e9187e413c62291ff06de0fc41f68c5323de30348fa803509ca47cc5748639060a1f7c09187911126055c331838323e147ce8f48325187d47be62983ef07e20fb48ca91f9187e0c7c6208391a3ee0e4252ed1f315d229748f78a94a3ff31342bc904f18890dbe1f883ed071e0dba01ec03d00f147f631c8662a3eb0fbc1f8812502520c4461f49958c8a42321b7d1f507da31044ca836906de26ca4cac99506d6297a8fdc3ed071d47e662983f107da31348fb8b1107221a6c62051f78e4e1cc435551f58e4e0fc439883ed23d230fc8f98c53063e31043558390a3e747a461f83f107da4314606831d23e30e3c62051ef85b630f28f6c03b23d7162412151e987de0fc418983110ace005c12151e787e20fcc131c06304c541862fd9060a3cb0f3444e51e387ce1af443251e18fce1ff2458c74104520bb48804807900e22c227bc4b509ed477e3a5862c8c97193c32551dd8cf20bec1b383468ddb1af4376517f804e429c8bf51db8f6a0b5c14d825d0ae14766391872f0c59475e216844ca3ab00ec01351d380a200bc0409029084547460da86d50a39473e3a686ae81cb038c0728026a39b1d3486450dda1ba0ffa8e5c19923931af41d551c787b641e28e2c3dd0815470e3408177069546fe1c691bea3831fcc45651bf8e9e40520e7c3c9039d46f60bf84f4a3770dcc0b78679069546e68dc8f630d3a3e728dcc6990d463d928dbc18109ed46d60d281ea827b050409e821c8a4b1aec2929058a367089c1e6873b06ee0fea8d8c3ef035208728d7c1a9077146b630880ef091146ae859865ea31705dc8c541dd83ba205a8b6d16d084946a63238670a34f08a482087412023407c3fe83fe910b066c29390468f432194442479b8bf603643cd87a1203e1e1c4459010a02708843c487a3202503ee0bb8681040e1fb41a440f783320f9c11080fb039603dc07f91a58f4e1e5c0c840fb8f3e1e6c3cb876501f60642206c40d233a2d5a8d1c05104a9463e308918ea3431d542a6519f8b16431a8cec3dd208910365ab840d12d146360a5821f039910368cd840ca0c30b94312440d8eaa1034830918c8f331e643f6518d9622290c11089e116522d040a582fb0d7a06641d590eda3060732206cb8f0eaa41841f6840d070e2a0c5a08a4305d60fb420683611622066487689e10442052c03d81cd0f3e1e843cb8787231a06428cdc3d520894666394868d0d2612ec28e519785f6402a8cac1370621464e0c084f48fdf1fbc4585191a14e0b5a8c7c0ef05ad4636101810ca3171a041a45189803a05728c3c1af043942de85b810ca30b0e1c80a87230e4a45e28c1c7a30fed22ae2fd8245114d073e0cc86bd1156073a8c0c7a50dd545fe14c87b48a1b066c286517d848a0a34169517b90de15828bbc25905a60b443979176a2f3096416b9177842e0d728bacfd50eed454e1ea9152a13703bc84d5173817e45c63bf8814a2df0a54028801180221f0a8b6c5b322d721bc40651698da60a7c1dc51678072) (ReplayFast.packedGroup 6 0x1cb614882370e5a1c9c1f883f30caa1b843838aa11fe6093457847f982461fe2583c73f07fd285639383f10e620fb4355839294270fbc1f883ed15ce2ba41e08a128f1b1d5c3c648d384da494a1b7d25d142a0a4411b83ef07e20fcc92a90af17da0c4418991e9004218d42b682a506de48a461b8c091a2231bc20782b1099e17046688c8f057a198465e828917b230cc68c466187e60fb4193926086df0fbc1f88311062615b41f98021054a18d40928bed215e495492e829119062f7433082b117e22f8c5f282bd06dd198692a90af17da0fc41f783130ada0fcc1888021054a320c5ee8635024a176c92e8a150e5a1c9c383866118c231a45fd8c5e8cc30cac14885c10cc21b84660836f057a31ea1b7c4e5006a0cac1f883f307da2a541b78a988cc30a4411b83f107e60fb45508b0715e2234c126836d0f62224c3304bdd8bb60a44396872707e62f7460882b10e0e307c60983291919320e1f783f106220c4c2b683f300420a945f685db215e4954148872d0e661c9c6418bdd18220ac43838c1f182630bc31686e1057a18745714c8387de0fc418883130ada0fcc01082a50c6a04948f48bed0bb642bc92e8a1505221cb43938c8317e2318415887071982484463e4c8d8dc20af45504c838bb60a44396872707e6139468e82b10e0e32346418cc918d2484615e832d0dc22a8268ec40f052208dc5f48be3051217045d68c3318013236272840f0bb60a4411b872d0e4e1c1c5fd8cad18be0a242e08bc5199630ce45a85950f5d2fee272803507de0fb419686e11fc62bec5838897078248425f6d0af1a3a495492f8bed186630142728bfb19760cac14883ef07e20fcc1f683130ada489c1588c6d199e498c6464bfb881e0a441f783f1062647a42b6826b0512489c5ea8d15191a49946364bed881e495450a829105560ad45fd8be3099a2fb45f491e904d60a245d68c0117ca499602888b50b2a0af44058fc304a52fb61598bdd06560aac5f1829107e60fb45f68be524c70af4930c3f71531497692e857f0af6497e5f882b519d149761f783f1245215f44998d1d98120ad468e525b802e00840685259884e3f9c2f152578c6a0c4a7f1c4d10c6e3f8a914c2f9245149561f783f12329494e15e83f705dd0bc615e82f0a44f0fbc1f99226a4a3170445c52238b8216fc63592231a01493e927802f00562fc2927cbc700662eb2926c5930b61492e3e1877d1889492617282ed134d491e3228570a48b026404d8c612446335a918c02f084e40a403f4291885648c4148524384fe00bc40a880d0ee621bc040837320e149063b98080a47f0fbc1f8893b129e0bec4a2523d805648ca918d231050a479a3d3c7eb0f4d48ee2b485f482bf079c0af47c785ca41843e388a6a4730bb41728abea1631394858523780a6020291ac69b162148ce07f807ea4633104226522f8ada19b2916c013003a058a915c3f107da0e42914c3ef07e233b44998c9aa44f029c1525225813202fa911c3ef07e648862eb80b10549487e30e85b08857162c215517ba2f616ca90ec5c10f61485e2248550a427040c4b352118f220562907c2ed05ca2af2905c283205948264a9892505c6259a8f7c4ab0b6621bc42250af87de0fc4499500d909220727dcd2050b6531462a180e1040d31367ea875a9887062c0404c4187e20fcc134c5a500de09a261fc01b01a130f68ab81cc987711d42f24c0d8b2610ba5f0c50f20192ece05085c508b52bce04d80c29443161c0214a1587de0fc43e5c1430ca20c623d6c5cb0be916e63e587ac86df0db41b58157215e198a148c72707e21cc41f6836f052230f42dc8a1517c200ac5d9828918821acc7dc4a15987a16e4148800307de0fc415a82a90562314461d8c430b8228846069195187e0e7414a882b189a21dc62945b98e661c9c1f98c4d142a16e45798c510c5a18749044af385220dbc15a8be1056600ac6218bb307ee0a2462045b9942a0fbc399872707e20fcc1f68a9915e624d41728b030c5a16e48f79195187d285662683ef0e661c9c1f883ed2416465461f8a1515e647bc628862d0c3a2c0a8f7c2ab056647ba50ac36f0436083c50a82b502360acc1448c4307ee310250ac3f107de482c8ca8c3f189a1ccc3938c510c5a187457c8a1524220aa415891ee942b0fc450a8aeca4173134148836f0e661c9c1f883ed181a16e40168c510c5a2ecc30e8aed05122c0c50ad21318810a461f787330e4e0fb41488c0d0b72314450a8c43144230f490b8c4d0c5a482c30e8b0315f203341e08a1ea41730f41488c0d142a310c51085b918a21ccc39383f307da3134316920a942b0a4490782b1242e0f8450a521b96060b8454f52178b7248446208c3d18a21ccc39383f107da3134316861d15da2c0c909c36b137148465f08c3d18a20dbc399821b0e4e083c1448bb30236313431680ff0c3a24ea50acbe1187a16e46288c0d06de1ccc10d8727041e285462082891766046c626862d01fe1874483814b11ed483e14885b918a20fbc1f683e303720a9c1588c3b187a2f842e08c450efe22046268c538aea2c6e30e85e2942b0fbc1f8831d065628522dcc2b30b720ad45f08c0d07de083c10a83ed188607ac0e1920714430fbc1f88a208b7330341f783f10566310c2dc8a21865a0c8450acc53187e24ce32383128b730ad45f08c0d0566))) (q (q (ReplayFast.packedGroup 6 0x4cfc277535f9726196c58947998f320d229aeca7b029e29829adc14f029a280a4dbc6570cb226da9acc6bb03361e9637587a503994d5e32e8b10a6ab1af41d453538fd60d227ebc73723660f3432c8fd68ddf10b4377535189fe25520e8c14d03a149e693c80c2a69f18a4815534d894218ba8e0c67923814d263f39348a697008400e80f0a6931fc41a282bd07514d1e0c0835ea68b4d1c9a28a1ea68f052c0a68b14a68b053c52451c187d247029a1c3890d594c964a2894f02de4c923f7c7b90f3d1a061f486810fde470a9a0c14b14954cfe0bd84bc8eb705bc970451f8ed61d6a28cc51f0a3206bc840533d8a6e147a99dd31324994ce621c8612a66f04fc10e4fd79fae1ffa977d2ef0c3e3a1c15e8eb4a66b1b943708f60a66709641c944378b3610da998c33907254cbe0da81ad0979494e24c902a913706041ae479f8b36494a377c83308e107de11183cf1139074e0a5819083a307440fb81d28d4b196439c879f0f46226c45490770dde1c54352532d8a464682352c61d0d494096854902505a124c6996893111d60d9c476493186e60df4498532d928e2c441b288f89f6b3ed45888aed06e626e27dacfb506fa0d9c4e04fb5965a0d944fa4f5193a20df45b24d6b9f6a3d4430e8f4e9a7301ac1334c37986e35ac1388d38986f09f41378e5e85eb4b5461b82f4a65706d41dd532980de099298fc06b263d4c9e028930ea63703ac98d47b38b2a4a7c3d985b0a3c31cfc11391e0881b10345d5532391f613fc4ba4e27a646389a992c2fb25c14c8e310861f1c61389e713861d1c494c86392872f0d65207e031806106bd1ee63dc881f1ff94c7e1a78266a3c346ec8f083fa9a4b3494912531d83ce058298dc0a705a14c662ca85b08d7f1afc22d531790561f6a98ac21702354c4e83f807ea62308c480a505b8e4a1cbc35540c584fa416a060c0c500060302987c02f00fe40a681488989af73a241378d7aa61b039c168530b8cb22e3a984c2cd0c254c1e27e8434a60b0824109811a8ed300bc028929f0ed201fa981c22b03d54c062ac8c52800f16542d8886d10e63f0c409800708494bfe31c8129060d4bf69318424a5f704a4963516d8af245b28edd06b23b503ee2a080fa8f370b743cd51018452440297cc5cf08d13a4e2be8e928adf1a2c2b7502184524082299c4c70a654bde01984249fc70cb47f147918af61e42668c57519a149762ba925c8f8f17ec3e351058452441216cc3f305b14bd626c92e4a5e715e485f52618b2a4982978c033084d3bbe2be8eee9a2315d46884c5187d631428d3c2ed234d449e1ec9126916f0fac45b4c8f84ee323a27bc68b09ed472e1e491caa25f088c897515f845e457a82ac40f20a922d620788b48fb708e43ed52ef9d5e0af473c52ed8412084c08f52eb8af22262974c0990b820a4a973c4db084d4b962bf8426a5c7143c234415f808a057a2b7c56f02fe009c21e84f4a3271a4c8c951c5845a4712970c67906914b7e14b926aa5bb008400b811903c2034296dc1ab0a394b66117854aa5af1cbc3958653132d01a6034821ca0430b841fc9021114d4b562ca8252a457431491552d38c960c5a968c0e904394a5620c85a50d89211e1118229044e2392299c50b252a14cc42d88469497264c0a78a4a939f4b449698aff0296273a969c151029a26ca968c98d142e053c51852cf85f60cca81ec3df207918263048570a59b1cac24352cb81b612342fc8470a34308d48d052c98e861aaa963c63906094b16175810c8cdb191c33652c18b124b02961c58900824b061418242a57f000421352bd850a435a91ac32b24694aee14291eca573413c22652b78506413a3b4cfc30ed14ad611c82bd0fb547a626391e8a43b08e42ba921ca56709ac82752b1a2d641c2957c39b0f794ab620784df24a23f9c82a52ab80420572954c8150efe489258dc5c116354a9e09b815ca54b109c951d17101854a4e949880ca54300e48448162a53f1654028827704a54a768b88424a2934524086529b8e0619ca94cc07b01794a5e854844ca52b142c5f1529390de16b2948c647251f04dc18b528d8512435a945c1b902b94a26622917108514a1e0e18a1a8ec71d8c4084c6f98de205206fc647062d037606e80df0ead49f6176927c8dd344843745227826e489a89dc0e122754a168248152a507140c940c84d101949fe3bc876ca4fb1d042fc8229091a49ee86983fea4f31de43af51c18d8647048cb50d3a1a6200a93bd1210dd549d615e8252a4e709ac86252718b0a40b2937c13720bd302631c8129084e202c40a881102461e4c604526d8b0a435a2e5c5cb08c549ae36a81b5077149a62a98426a4cf16fc92cc57d24b149963a586b2a4c745ac2d852618af2497e35182750b65497613e921ea4a7017412952298fe60eaa3bdc78f0ef5489e1ec8316a4231a6428051e98a162de28dbc5cb08cd15a62b482649f93175c2344d1d813602fa68cc0970ead34462df8cd18c36178a664cfa70629116604d85bf08b110ce2c9805308651e461968fe30386225c3c88fc8997b0d341334c8f8b2a468a646c5930b65320e1a6831498df1e4c0ab4c698d2646da61bc7d50f6d30ce8368426983f143c8464c0991060c1c42b83c90cc92fee19d8cba97c704c45f14bed8e060f8a5f1c63f09592f763808bd98b0219ca578c00f060d) (ReplayFast.packedGroup 6 0x1cbc1fd88050f4624b424593ad132e2c440a5894712f215442a48523039a082c0cd84f3096225f24a3c4fb12e524b69cd893f12b60f3c10f873b07f6201441988010f2e08143028947125a03842fb872f08e210b4588894f12f24dcc27a494f829610b410f8171032201c4250844e928f25b456a82e116b524fe9e48984926305843378e1891db4e6c47946a580ba0952102c6a527361c9410291c511d22b144ab8725238a2afc5624867879a4d22352d39b0e4a4f7c102c20527060e1c831440d8a56439a102d39b0bee24fc1de938307aa0f7c476840d0d4a4f1c92483e90cf20d9c4338991139627dc17d86bd0e6e0812433c2e5130e26944d782fb0d7a472c8d087f10a4641da352c867164e08941728a05152a2a8c557837d03322aa429586a5208d219e2fb83e906e619e44988b0f128e293c515873705f61af43ad87e90fd61fcc43382010755251e38d84ff16891c6e0a5816f06e61c6a498c2e5126213fc505493185ca0dcc112893109fe250c0a591a10a461a940e681991569250e1728a9a926305bc1b98aa11576052c38dc2fb03324dbc3ad871924521fa2206c9ad081a2ab4596440d96220fd438d82e5046a103238dc16f06ca2ae45078ae505f6052c8e5936f0fea1c6c9a948ed8bee24c44a3894311ee23b447288eb11de23ec39e83e90cf20bec35e8205a3961fd43f987eb115a08149704943928e250c4a38931264624ec483892b129e25dc4c15323928e24c427f91a126462414291821f126e052c35281cd033225324a3c9ad1622251c4848951130a4e1610f814b27a14e0e9cd8ac511d24f6c9cd93d495834e0c891493fa736411456288e911920dcc1c9893f1f4a2b0427f816127862d72560c2ed05ca2b02992c20b0a992b068228abc927f4e6c82288c902de2b141b983e90e562d8c9c293dd127e4ed44ac8907125620043fe83cb0fd64784657875b264a0afc3b282f903260eda49fd39b208a2b02464c8c9127d28e61e283c7147143ae29c90eaa7d718a48774b37879a0f1c59b53e9806e03429f3c5f126994f965088a0327c73f5c2918548a6fb4df45ac53e1a6ea4e443384ac1958224929efd1c527ab23a49ea8ac4a473052c4824ad9a4722b645ae53dd844e087c48053dba41e255e27f895716b92b8e90d82e115c52b661708ad8957f0bb41728abea7b30ac482253d7843e052c9d54927924e25529eac4ff26a2249e49389708b8f171c2fa53d387be41129e8c2fb2342148c3064ac7958e2a641e38ab0a79f273417089a8a76706a41ec83b6a6930f1c59a48c9a7660bb49a448bb919222ea9e5d3cb16ad4f3651b82e1141d4f2e1708ad0a7932b941708b68a78f268417289b8955b0b9455653c586fa23a29e1c2ed05c228341e5814b1c014f0692d8fa291fb0b8c47e53bf8872464a9dec14309794eee29b870491f34eec47c895b06fa23c247cc37706f223e29ddcb11126a0e0c47553b3a7662c829dcca35276f0b94504521b96ce0b94563443780ba10da49fc93f243625129d9c2e515494ec632c865b12e9236646c83cd079e23fa46cc90b079624f2464c8d905c223222a7c2090a9d2afe27f8abea70b1cfc39e8958a6930b84555521b85c6247a5b1cb6312393e9690d82ed05ca2a625b1c93b05c624d256ecacf05c22d524bbc6592691255e1709384924f0b8c493492992ee255c4944ac185c6254a4bbc97705ca0b845b1497795820bb456e495792ae0b8c4bb4ac5a7622b145b282e115c12b167d28ac4a7634ec44c0524993820b944d149ad93ea26b417288f891d34ecc92488f105c623a29dac95912764ddc48353b393a223dc17089aa9fe716fc7f953b19f4a256a61fc013187d4ebe322904ca75b17bc31753ab85f618329d4c3c5166d4d260a586bd26914e9e2c085f4a74b1d041fd53a385120a141ae53a18e7e0fea9cfc16f06894e763388704a7371c948674f6f8b3a11026bacf6f0c3a3db26b9c2e315a1292e52586210c3a35d2525cd730c3e35e250fca1f16062cd41e28a34915f0e7445749ed93da292a913d22724dd4e660a184f2a72f08ac066811aa62b082c98a53918ac64e429a0cf411c020c9478e49eda68205444f649b78cb626dc4f7539593be0b8c4d451bd883a46f2516c3bf07960f34516537184164dc29c9c2b502394196832859d08990a9615c83b705494e462b286129693066c0cc8b48a71f088c1e5937722ae072a57cc3cb077e281a50fd38f143e0f0457c538f87960efc515538da71a0b8c1e583cd14214e361e583cd149d4e2e2e78466a713191c82640a5814a028c10e538785f6462a8b0c20922c14e1627f8ad8a6db082c9b653839f761bb296bc4b125ad4e060cd8206a6ff13fc5a7537d8a522d4a4a1c4ff12854dee1e58884a6f320cc402537784460f2c1fd534982de4b3c17d93490fc14dd62b5856d0c254dce10590668ff3150c0b780f687a71fe41e95371842e04829b6c217023d0c2e395872f06164db41af536f878a03da3d2c52b0f494db610883baa6d70d7c876cfd91f4d228e8f186bd0792228c375460da3960f240cc90ec8c13183430453698cb6383a9b3c235237d40662519018883b107420c84eea30b06041af8fa7083a19442b850e38416438a431c387230a096443153658e0619ba9b1c0f104392a3632d8659151941de4519076a6c30ddc588533f89ea)) (q (ReplayFast.packedGroup 6 0x4f2c5f993cb19d62f6c2a18d1b092220dc7e9845519b220f4428884f0ace339c2a086990a0213742618c23183e338268dd3cb1a35213e9e58ce727962f6c67185430a821a6426a8501109e20ec247862118fd115e40884208007206c3ac88271016115c0018424a7972f6c9e5857327cb150426c869908424a0428053d58a8614fc9ea53e3902221449ef53cb97b615cc9e584d90a8610844068839091e187c64453cd80ca112a296c53f0a5941b6266906ca797161468b506d884e41b49e1c53f0a8218dc2534cef8c6e14fc2a08cee9a37040c63f4cfd8152009a677c4c3094d32fe053802698e3187c63f4c398a7e15042668637187210a2296c6df0a5930e683684a6981715040c584c50a064f44421884a97b7346c61c8c0b17b53156428881c9873150c9e18c55197e4f2c61c818910821dcc648810504f2020a62accef17b6346c9e6883718aa1d646068cfd18e2150c2a08a79087229f222ac5430a7e16fc22a53df8316140a62ac26b27be0a0c62a53df90821dcc9e58c3919de2f6c9eec02d00a2310a9e1d3c3092133be68d8c0ba79a20dc3ac8c0b19de30342228cfc981b150c2a08c0ca79b4f3468d53db90a2140a9eac09b08ad4f4629f8541025612a29e7cfd310b14f362a1848f0c4232429e5cc0b233e33ba9e4c139004d4f1e3a885489be3014c2184d1f907621c2638c27d1921302e9e38c0b1922150c15482b518e2347c2e0861f0afa178c6f8848ea78f324408180330a86124442088390efe203481b8d1f0556489463853c3820a32420cec82b013a0a540ce8756860b18fc18253bd8d4616da9dcc749080d490e1ce82bd20dd116e2df845a80ff00ac03f51a38b2a014440592431f86468a2f0c6e10af61782878d0d70ac643c29dac3f10d121cd233bc6770e5e0d2c12282d6a21717ac885415b8c0e056a7e4c0b11f914ec634784f4a75b192c18953578cae4d5a324c64d0c921cd29cecb7f161619645be539b894218c29c6c7d30eed4e0e17d8884a6e7087c11088f28c83190c3208734a6df1624339508581c242129a9c6850d0615c29a8c607269f17c48ef46258bf212343125349855645da86ec22921b94cf634386aaa67710e48049339842e122286ed0dd02194ca6176897aa6471d0c38253098cd24b22973c68709e9021625b85208107021400080829e2b1d34539c4990a9124364868a59122e0b845394ad99e2a134c77d492795b2249a5b1c5a10e692a362b2856d25cd2a2e5468a8a94ab0a2482749119f4a2d8a486c91105da0b8c486491194aa0b9448852f58e9a1532973c6c727392a4e01390a700c60b5a545cb111516197454952d794ea24641768a8ea5530f1c1e68b32a4ef08a41fe5249a1ba042a571cae31dea3c542728df69163123445852299e1a3bdc2678df8a4370f3439d9277236546de2e9846283fb20043fe87eb0fe207f41a45183a1da3f928a6c7210e521aaa887c72b0e4218b2873c74d0aa1056e3a5863082ab056c0028154a1c3014c30e857504fa4cea869c1c5039237b2289c4190a25432e01692e6a16b15e497b50a58afa4bda7f1c57b1fc51e4601887908b3f17442cf49cb83ca272a83bc22527b91d6e364933c86e70dcc3ad45ff8bfe443a832c02f25e9411e3a690ce91371a4c44d500f8b4a4ca227bc17b09ed1cb62bd872c882f105c8324a2b85d20b8c52b45138b3a15c21c2ca2b070a144c5ab438587020e144e64e2b9fce10826f8c83910f136de95484249b63045c2254d6d8d3a1a8c78c451386fe27820dbc513036d282e50584d909b637f26b4c9ff14da0f0453749bb9376429426d84c11c592d6e16d8ace9697432c1fc4b2d8a5a216e42d880e8ccf15fc01a84e5216a199a571cae31bfa137c6f74ae389c6138477d44a5894a047256dc8390eed2b56251811c957f039c08d4891912225ea2cfc59f26112aee6a88ed704ee390a55cc99b14de0dac5344ab5a5d23a6a556c59d08f6184a4bcd0df112322444bc4aa9836646da527c2bd0ed128ae4cd8a83070629ba507cf1b09ca37ea3b4c2770ed1282e77d84dd1bdd272e01f90c0935f37c46fb8def23d237d24d6c6370cc9269601a84e5201d194632893bc92ff1d0486990e092fb38ac2668e1c92f71d041ff49798e82189220bc419082e11324bbc29703520f641dc497581ce45324b6c1390ca5255e1df8b4a929f160433649478b3a4ce2442c3c52016460c442493f8fca4b3a498cd6d01fe36da23bc5cf08ee118a485c601271a0f449dc48bda5c207f60fe83aa8c032b8c176921a840b1c94300820527d622f2476c539219122ee1e38b308c0308149f382050c0222ec250902b279d22ee4768601840a18049a788bc8c0308149cd860111764f3445e85db0c5228bc39282e127c922ee39289011212242c47f934d0bb618a49f1460386fa2bf2300c8bd0c0222ec3018afd0cb2052c1e882b3126124f66d880ff1ad1180645d860105c223e627f8aca8c0722ec300860316b122f69a682048c070b8427f8ada8c0322ec9cd860126a224fc47c84ff043e227440087e5127219640a583368c034e6c49f88f91176087c10286030c02257445e893d2742052c27e8801100a25ec3f287a3047e15c433793b112ea0ccc9bd82f925ae25fa49fc8d9125b25741e8893491774f2c9cd88f92736081449f895b079e1cec45d821f0e4a) (ReplayFast.packedGroup 6 0xaa41258a07077a33a45f8879119362a8c1f983ef2442335c92285bf0826308405f872d249d308643f824b18fa1dd43bb8fc30fa6448486982ee95470ef45f8820f042a0fcc61081eb06422a8a43fcc7d05221f2e1388ce484970fcc1f7922119ae281c67482a917e249142df841318fa092c07f8bc7054e33043c88c9b0f9621fc3be8a230e5a3082511c0310386030a3e5ca0719d20fcc1f7922119ae16fc63e8c5319c9092e1f983ef2442335c5038ce905522fc42df82a719821e4464d824b249e438468e8ced0efe2204819479187de0fc43e590af24aa337c67687911841092e89e82a719820fcc1f7922119ae281c67485bf0826092c396ca2319da0c8c31c872c9447281c6748c7d0e661c9c1f690c5051233943168cb10c3a0fdc18d8b02849733041f983ef2442335c5038ce905522fc492285bf082631f41488237041e08541f883ed184207ac0188129038634743ba877f0eae220412585e305c6288a89eca0719d215d467250e187e60fbc9108cd7140e33a41548bf1248a104c1488237178e493c0288d1d0eea3f4c3ab845b026204a42848cdf132a3082503d0e1077a31f4107821507e60aac15a8c61218e2fc45038c9b215e49546768c2103d60cb4551c1c31405281e5f883bd05220fbc107821507e20fcc1ce924315461efc19d8fcb196244849158c2103d6070c503512185220a245e3929f19c92ba619d8ae8a1cb0cec6584cdb8206111c66d50e185663302869c3f71961431e14882bd18c1402601c81629ae717042f341c7a1a635fc0e38d9e99fb45c42114bdb847202643ab4b9b86ca23225c0c0ff21c122f68b988988fc304ac268863709590d9e1b382fb0d7a196445e87e1066122f63f387f1117924fe49f87f4960306ac117853903dd279e01f915c8a1b149c286445f8d0e13ba21fc3f30c1e1cd2181c303087e279a181cb010606122c56d902b087e195438c8543040207ec389845e9603122c21f8543107a28ea56dc7470a6e152222fcb4d16ea275c22f8b6a946700dc67e4a1d8e9e1aca43cc3dd227918262b686728a5f216c29744918eb210ba21fc541092210fc22e8b76887f124421f874d0a822e122a5c231080912466b9843e890b08cc2a54481a2420ff221fc481087e4f2a240c48b0aa2082c10690e488bb13fc4ed41b5836a1b541db443f887e14fc2a0848b205615248778b810a4610fc2a085371736276c21f83030caa1c6410081fb0e26150422e8a332436287222ec65508ba0f441e78b0088bf0f3c22e443f8916455421f444f8d0e402201ec44b007a113a22ec52b2302103221fc303091610fc22e845f0c8a10e4955445f8e5e10e499f445d8916117221fc48b087e117621c8488887f1174181848b087e1914397841d0c1111762c48302887f1cbc95584f309024b32181c48b17b6124443c8303218e15441068adb087e1174242443f95b6122c8638551041e083410588790606124446f843f08be1cbc30492d9896213ca22fc6d10e6a121c345845f0ae12b6e2a18b6b0916431c43c85490a6e0c0c5ed8543267a2b6a863d0c70a862dac86387470e9a2f6c2a18adaa18f0c0c6b9c48b0caf1c94391933a887f15ac21f92d88607150432b83030e9a2e12181c5430a822db42a08b7709161544106887921de4334815830309222f6c2a08d73218e4ce440c84870c0a24a410081fb0a822d4451f89db079e44bc8ab840ca18f431c9d84d73891621e42a48537173715045c3465790f212445ed85430a82122c6b993cb0cae4f3c2a485510a6e08345cd845d090d4f3e5ed93cb0cae15043a38b8688bb117499c53cb8a822dda6b9c69510f22f6c2a0848b0e4a152429b8d72a7631374618445d80f2011c26a845d0a1e13742618c2aa673136426a84c319c6143c67052d98c12120c244845f042e4ec42b852cd8422085c9668520a55713c427782170e5e12224f3c54313cd44368ab83fa90f321e45cec53f0a822e0243cc54309162f6c43c843913cf14fc5b748798a8614fc43c820b041a13d4973872f09122e545ce84ff13cd21e687385510e461c943a384f52672150c29f8879172941be26c8ce6a0db06d4886454f8e8e153a6b9cb85170e195c5bb48798a8614fc43c454f8a6e153c3ad46d18d9a1b442b84c719ae62e3a62ac57f20d92e7e00a92aa95b72dd432b8b7290f32e7432b8b9e86072f6c181861b0aee150c34c848f107220fc43c8873109f16b42ac85e29083010412140038a8614fc001483b89aa338a41bc74d0a9117166068c55109d117626e8c2c860710ac22e8302892b13349e18845109a213a22ecbdb0aee4f92181cceb056a2fcc1818cd5181a206c41d8c7f0a861884081849486070ad45f98bdb0aee12442a183031792040463f862104fa31c424a869b10822b6c65987731846482c03f8051188d0c0e63f85430c42040c24a82ab05662b6c01d883718c6330c611882b02460c0c8ae8c9c8143150c29f80a10b8a117256dc0310a860aac1598c7f18c6330c31081030132070c24a8adb01750c0e31c832324860e741818c4720de0ce415d8268a423003c05d4d1f8e8e152268dc455279e14b2677c74d267931c62a1810504fa125468f85b6909f1504908483d8a724b62248c58b0b0a213c9e58bdb0a8633ac248883d106e31c4247483d8aca3f4c421845519b22f846778ce08923)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec692826b21ae16242b984451ba24c0431084ab1cc23a2c1cb86991bb200d42138815102220343bf888310de16b42ad8663065a399c15882a71b26434c71e44ab89261884138827b1a4a09ac86b85890ae611146e88421101a203c437887b18a63fb42aa85590b5a2a8415482a71b2a12ac019887f0dc242541cb8e6295431a6471f44ab84e21a6473444939a4a09ac86b85890ae611146e89301088e124c7448e871cf2187c210880f10f63fb42aa8e3b0dc20a9c7324493888e124c684826d1e9e09ac86b85891f224c047c78d250ace15cc2b184451ba200ec03280910956389401a842710162044407882b110621ec6cc8f6d0dc23f8c19686671f1a199434a855d0c720e642f08f2b207a40e416f8143062e44a45504d9985620a9c6e18ce51d5d12ae20c8db8892709b4692826b21ae15cc2228dd10076111c0328419095636fc30f8421101620344078843107221ec2f1855d2446024424981391cdd124e86b85630076111c0328419012203cc7378493024a04d4099813708da366422092ab1ead36fe13590d70ac600ec980844700ca106492f8d15012236e67378139026a04cc09b8d999d020e541cc911904624b4422044ab84d6435c2b98d25088a374498080650076158c2b28589095638c401a8427102a1dfc7ce8d991ee60cb46df8dc705523ad415e80ed1535366615882a71b8e434c75a44ab8832187c210880b102a203440788430efe20e443d8fed0aaa178c2ae85bf1b9236e415882a71b323aac0818033017e124c007809308da009c220846b09ce12cc2558eb29b7310647508f6b055202c46dc802702060494249846d088211ac27384b309563dc26e4c6e11c663adc1548dc91b7f040c0e180c09a4b09ac86b8445088e4c043178f891f0209b41388f471ef63e1c30f83971c3e34947b3832d161d34967c38f7b05620a9c6df8ea7020600c46928ce49f0311146e88447260218bc7368e730c3e2dea1cbc03b088e019420c80911cde04cc09b83969d031b9c22092d104620e3c344835e9cdf417c07290749ba300ec13590d70b123a047c48f811ba2130c8f98e6e9f0309c426184dd1f0247cc70f4f898b123e241388e749d0313647cc84c109b63a048f98dda9f3309c499c84c102c604e47cc533989b638ca980c26b24d94b2620c82d321360b44561872f1ede4ac48534397a056411c86783970e460d7a869c1032449365634c82711b292b0e2b690d2913f227c9648ac2a5e30bac5aa52cd85ce0b6c49252c985ba0b6c4ac4ac392560b9c56152c7806a1092958c419087605ec27984b50ae14aae27384aaa53b15e42ca92fca4bf3d8c1388e60a49703245cf42058c0e0812922c80d101e21bc43d93010b6121fe2bc810310fd48ce15d900e8c631c8c397863095e30e74578829499fb00cc67e80bea463403c7df909b1fca42a2915c03509c242f2903c6051edd46de3a691818d0e1aca89ec7430e0e1ca496451219e16136477950bb81ce0b5a443c1611bed1b9e34384f28c471b9c443862282ab42ec0aa51198d264d1a872d2b125d543869259214a1a70a6c20d50c78b2a497a3c8c79121510bce3df87d305e50bc6138861d0b2a15d467282bd0f7e3f2c43787d304a216bc1b682f0a16f0af452c456988d23f242b44b8180562e027efc2bb25d13f267e4909b08c911e69ed881c815b02b423c84649f9f14e40b045158a2a46da284c5091f9110ce23684329a3b1914676c50f0979116e06d822307ca150c994927d100a4e0422d41078376041a22dc80311162014419878905da1d0411486250bf2036c2ba846f021616fc05b85e71f9e116a3d3c16f0f4e0dca674cfdf208118262b2860892bb0bb449c491b92ba246c1768a7692bb0ba4175895c99cb0af49744a27a40e28b451c8a2699bf137c9784cdb8a1e265266bc05101fe4c3a127c123046e18e409487b10eae093c9634cd387be102a660c2fb1e390c6632583189963159c2fa497985da12344bc467f8cfa19fc4354879845a21e264dc1810d263f941af8259073107e67478eb9073a3b220f7c22b03dd043e01c93c8821304240fc810e98fb0fa40b787aa9163036c4584c6184520bb4610c0db216e4b2a5f8c68d07320d725e3c71507551d4e3a98406974b0a341d34b8587be4ee25adc57924612aae3a791c49547158c2b5867286cf0f1c1b3424785d6091c06c85fb114e44640864a5387121a243594a2ba73a4d5c9af48bf917e009a503ca0726c22782503c379070626d2182c131060927ce4e68b1f06ca2bf24f7c9ef14de2af416f8b5493df28ac5ad8a80932f13fc4ef487fa53a03023e5c7cb09f213fc4f947cb974a13f44f7445d8f9611745c284fb13c1117627c845c8f9727645bb84fd16f91e467d38fbe82f30fc40bc93370e5b1a241ad4413932e18b2125c41306de326c63e824b218e281c67483ef0e661c9c1f883f319ca18b430e8ab715560bec54f441398fa0a443e5824b18c2281c6748c7d218e4ba43e18771016a0a442098bc7249e01449194413849631845038ce918fa431c97487bf1f960a443cf8cd30fa6339430e8cdb05e5092e5038ce918fa0fbc1f9922119ae104c2df82a917e2092c43f80ff178e0a9c660879119361cb4551487f90fe0a9c660487f90fe092c1548bf1140e33a414883f107e61e4464d8aa31842294c91590e49843) (ReplayFast.packedGroup 6 0x1a4c1ca455f8abe047c115823107c60ae2255c3ed0042005c31784190d564564255855f023e213a2afc0e9109d12ae2b185670aca11049c884f30e6a12cc36b42a58512435c2b28563000e0084223806505520a9c255936d25da40e481f8231023e03a4391872108824e6415244ab800e005c24bc0650121123e0108017220d11b67a184c31e950e5e57689c106ee2c82072c70326dd02ae56e89668147023c4ce400781ca02ac24b80a30c3a111c3178493072e2a042bc861d092616dc439881310124bdc438887b107e0194223808f051212ac00382bb0abe1d3424786b308da1a5e2d086870881157e8158ac4895700ec032841902c635f45198d111ba50e5e07280ab0146187420c80650076009c2bc84470c5e124c3518397011e0a24255924525ee20246c6924b1b9912ae2bc8595000e16c415d88731026108427f8696872f028c07280ab0c3a15e4223862f09260e5c2ca85b110e6204c21084ff13390e5e24991ed0d321a8c30e85791cc60e5c6ed92451011125e05184470956125c35186991cba0a8473e44978956028c072861d015615e4223862f092616542d88997092d12ae05180e50c3a124c05585790b6e125c4368fc310561064032803b004e111c26d84d30956029c2af80b11bc24834756455f9baa483473b44ab8c3a15e42db8873102612ac97b8d8e8957165401d916d0066058c6c2449790e6204c05180ab08e715e421040e58832019401d8027014602ac2bc8493088e039473d8595092e157c2d9886d10e620ac40984730955157e35186991ad60a847c944978146111c0728e7b0b2a02ac2bc84930b6221cc4098497095715e497b8dc4892f028c249844701ca39ec2ca80ab0af216c4436882b0832019401d802708e728cc0538f8b256a3ac2072c0a3015615e4249862101ca125c2db887310264bdc2398d92892f1a8c34c8e6105423a2a239c421101213042698dd91cfe272c74240e58146188420c80650076009c0558579092616542d8887310264bdc07280a7000e109415e803502c63792072c5790b2a16c44398813007620240b18d868157028c223862f092611140558f7d0c4211cc75480e51b82040c540808f12cd11ce22280ab1ce60af405184471efa1884317849300ca106401d8027092e3704081847314b2023c49544978832019401d8027088a39cc2ca84470c5e28cc98d8f7914b20a247a486a30b6a4c5c43640e580ca106401b8cbe81630af42e092d500160a4a055c0a3092618742ba84ab0b2a16c4438887b10da20ac223862f088a019420c803b004e024c23980ab1466029c7ee80b11a22157c07240b19eee4ad475240ab8c3a15d42ca85b110e221ec436882b015636f46728ea501623fbc7bb40ab8c3a15d42ca85b110e221ec6888497016202ac6dd88392425125e30e85750b2a16c4438887b10e620fc24b8cd08abf0af414944978b82365c0818496895715d4223844500ca1064736803b004e12ac2db887110f6344473580b11c72156e2e08cd089571a8c34c8e5b1cea0a8614491ec81cb00dc03284191466009c0538ea28147124c22384450542157c051855b01ca005425580a70c5e245c738887f1d4d245e053801509b6058c6eb8de310ff0af456744ab8956187c7c384c109b6134c7cb8e2713963e6a2adc06508324752072c01501ca156c3178839109e0a242558103124a245c97744ab9ef6136c255455b9b8e187c6e140e58c5e20e4567896705c240ac5aa40a38abe111c2498065083200ec07280270156028c317884f05120ae4804887f159e259c2ad82e107ba2d5243fd2ef1c4e35ac0c689a8909f213c540455f8832157c01d90a68abf0b44032841900760a6401342a180ca106401d802708e6111c150841900ca00ec013862f0926157c05580a71072213c1448d6b122e24944d482ed031a21fc55e49179ad600ec17282e311e6254c0c6887f854e389c839815c909f295c17289129073023c08f823113dd157e22382a10832019401d802725de157c0729109106308cc08f455f8076024431782891ad6157c34bd02b11d1157e317818d1c4e417c06482b907ba24441bb8abc8957058c7134473a14e0a6416842a1888e18bc2498a81088a111c249841900ca00ec0138473095618bc14482a1014e032498d8fa30ab72c3c52089df159e052c6eb82bd1bc50a8620c802701260a847a38f4f1b66040c82a803322e50a86317855b054226e42af8b111f6a13f444d8b188abf1064013855f264245fc7d242a18c5e08fc20c80270d2e157c150889b264245fc34fcb9b11d10a8682e82a108c31d3435942a188321cbc2d0935308820a8423085d88d2f40ac7a8837706f227822afc23f083246fc3a78209041a101c35982a70b421a1c9a980b308c211022adc8f712760d941be8377128a26044ac8689143912ae049862f1f0e3e3c25582891ec6156c6e3810319f9156e74382b1014e032498d8fa31ee63ad471882bd064e2a7a255ce87122e040c6e380a7263642dc75a4473811e111c317849315010376407887b101a20e4437880b081e0c0c2f18d110ab2157c2de85bb0b5a1a7c34b871f115a20c43f18337066200d4094848f01ba11ca249c4451ba2111c980826b21ae15cc2c48d25092609ec13884ab1cf639f472e861d072e1a646ea8035084e2034407886f10f6213a255c49304e2)) (q (ReplayFast.packedGroup 6 0x43c2042c1af010930a6341930886070c0c6144c818606320266ec30319b92f361818bcc9a170c0c6854d078606341a650c303194132de1818cb698cf0c0c6334bf986062fe2686c3031a1933fe1818cfe9a0b0c0c6824cf3860633ca6bec019214d1c6e1e2871a8a5314a49ac42f584e20bd2206c21f08191a062a0868081f70fa407d4d7584464dea6b5c36b23c1349684d9024890f3b942638edc81d303a42434d118e8e44ca684c3bf06c6330267ec5dd0f61331e1818cc6874b0e3451c4343833210721a0c3a506820d0c4344cd381b64372140c22706fe0a021c0c3810b560a02668d0eb0a7232fe39090c888db08a4236479d8f3a1ffc1fc4c4b8a522b0261ec22500f606425e3cbc706912ea639f90dc97471a241c74b9b829a053c50c4b678c224e2a5b2c5f905012d760f280a9220518ae314862b0c812c8601a8b20967300d40958b21a50a109a48ac3cd1489243626c84c31efd239e26a84d3097e3e0a0e3c1c71b49227e44f890c909f213c1e683cb1499213e58b83cf143512ae42784ab11ce2452581c84707f10a063a0927a846308c41404aed8e9642e256ec74b0d552afe3a586ac94b31d3c1ea8406941b00bc506451f8a3e0202513c383044e4ca2102c2050c5926b64218893135908ae11580cd157d25e6122908491c30f2485048df8e92334a45fcfa11c3a13147bf446d8bf225e20b3c4bf1c35009623684d909823d6a011c63f14b1007e39d90dc8033289c4708025003e008c00c88bf02ce237a513ca2709f6237a471cc3d24ed059e0b384ff11c50736111819b03992b0635d873b0dd52a86344846095131a241ac4a718d622c42535c2892059296609887dd873a0c1c3ee905094a706a41d944af8a8214fc25749998e9e40e237fc9990dfd28e63a78406945b15f444c4a27804a007c0118019117d28767fb8426941b40a404049f58e521c8435746a58b361a924f8c7290e0d274e8e2874f07292746112807b25891e2e39e80db091a17e417585ab0f151ea60b783e90f5246324e3c72f05a510760a8865d0f49059e343841c81bf037c7ec813f02cd26ae1c48406933f0e24344835b0416405a209c5630ad6104a4cec64d097126661e78a268dff289c5168c4a8def1bfc37b8734932f0f245604991a59a2af416e89529307192425e49819302244a21dc23321cd106620c843b248e1b9a4c0ca6f05c2295a4acc0a526c5251652f890f05c22942495c563247524a621d89178d264612003d26d000d187e48b861f12ce0b9c54049178c3e0ba41768912920f241c48b423184620bac17488f0922f2c0c48b893a920f241c49a82eb14bd241e17482ed121d23de4c182e716cd239e17489548b9b41ac2b885cd0f6920669a2899102a226e2140c2811339194e390865290131d0c35947bb90321e42247d18f2716123a30fc95325e229ba2d0c565245d125e48382e11419124e88c81431f4d123e2f282d2872f13f45d143538e9a43ba152c39712b20dac1b28b02850323dc17389d08463239c4cc82ed133905060bd86e6823f1acc3a1867281c719a4335857081bb0f7483940a38e9e294a003c4472056038c003808f054a111c3178445085a047c4e880a305b6124c4d590f31322088c12283e500e2435c4dc92bb0ae60dd41e586b113ea46e49d088010f761f9414086991e963d4c19b80dd1011047e0718007011e0a94223862f21ae1624358811f09262a3c27f8a88823f023c223900f01ce047c91882a91061047e0478447201e039c7df83530281038e003808f054a111c6b5848f0d62187c58880e3092e0dec1bb8a7481c72c44047803b088e10642a5823126220ac4391811f207e038c8079111092629ac1b2899e892f274c174899e891f001c04791ec800f0a9401d84470c5e019420c8497050a001c49589291ad6123c4d886b10b1216844a288c915864d4c23045a180760a9422389291ad624ac24b8065050a001c24789b10d621624317841911d24b2456182a7052e4d4c41c86b307ee1d0c57e89d5078e271a247cd6b004218bc20c889b091e444409b85a11c4e11040c6918f11d124a624b84470c5e24a44958285000e10644e0843b13021cbc345899705a608fc8954997925224ac223862f158a265c47449c1938227c44fa84f916f527064cb8ba909f62e9a4cbc4ff16f526064b88419047e2b0c9584971958a23a427f8926925324ac24b8285000e0a9422386b1125205ec37386870c8a1acc3a1936e92b326e41b189d0928b0d941b58afc925318bc873874d041a1acc39782d711d224a427d89269257111c81544978076125a30fcd6b0d4646e434e861f1f21245e1738a6290ff4b5c43f82eb05d2256a43fc98105ce2d92152c06500760a241528090909f25c44278a8890e321c470884d91c3121c626d84dd1ed1213e1738b5c89570bac1768a70854b12ac1448447054a039c2d2931f02830504418483f95fa28e451383d11671050603280e707e600ec20c8115014a087401381410f220aa484d48399f5635d22afd35d133512ae15280e705420a2498682d7054e1cbc39286ab20720e62152c28921ae0a2401d806501220a24152904707310a9611883ed00ca0a2480780070042124c150803b088e106415284ab0e461d3c2019159072a0ae41af8111266d12ae81e82310ac618bc20582b107aa157c25584410d0e) (ReplayFast.packedGroup 6 0x3ea62ca916c9adb35b476b86991db536866d080311bdd3e9616e82eb159d36de5be8a7b0b562dea16ac0331b6d098e8f3806304c6039c16a426184c215c27ceceb11b7d32c62b68cb09f3723cc4b484fd12c53e6600b90889a4b403c2d28d249f2f16fc7154bb38fb63f1c5d94f93894226027c8cdbf0d1a1a446de91d895e30c8c5784343878e0d0a375c3d10dd52ce62678b3890af00d442b4e678062399a561c56515853e3e0199288854703ac15146cd891a4352042c6cd010911a6287856508d200842b384bc91c7088447147a9843e1ea220cc41925cd116e246845a8c471ce431148bd805e22f220ec3d108391e9e1f487a6833b08e40ce49299252464a7c1c27f27791ece13b87b29ba729bc4cd837714c126460f081d91ba52606936862e907f26444c0430f835a0c3a37fc6ff107d0da67ff83689e9305f41ad44cb89963d247c14f8d96c20f445184f7586f23ef27b6c2fb03322f1a25ac4b502fd12962528ff09e8f3dd44f044a5856a3db425244138be2104a79ec68324c90c3e18783b89d572d5c32c8b5886d327341b489be986f191c9b744a5894a0ad47f84b639e7a3b2413e8d66894b12949368ff0957730dc55d46e98e761ba444e4a67a7522c42187c29f061e0eda0bfc17f09e5260e154905326dd22ce84c8f4714ce131a3a2c13d1305104e3a28eab23b2104c5b188b301c51a3e347873488cb37047b486f10e6902be05784649f173ea41324f8984460ffa7c3c72b0e110ff637483fc9c5715f471585e281670844059817c9f030ee40d6864b07693dfe1f8817d004e087409f835e97472e8c35544218af24a4c2104f7d9506266c27e8a7c9eaf038c3834305a13a0c121d8c3ef07623d5a7bdcee91aa609dc7224f11a5c63c427bbc0e320b53dd64f189c906ce26fa7b9c5790aea3be27b8c9cd16ae13f45a84f6d811e1292043c115010d3dae0c6818f1a5531be758835e8adf139463744f78ade4ac427b4987811243f2043c111102e021a27ad35b130e05444d042198e62086427a46cf8d9e0eea7b3c7291ecd3da66e086aa9ecf17647584f57843a04ec3254f538daa4caa56ec5890d6118ae6e08adc8437160431586728237083c10d811a9ce7460c85441198e9e39ca089c1190226087228cc51909713d4675887349e9f001c2254267a10e099a621d00518853d2627084c69e8f131c27290989e87172436785708d1f450434785709e5725a447989531ad6250275bc75127353ad687d83bb0da615c2759c0ff01053ac6348868d0ae1174e2e987349d5f1a9c3548734828b05146be4ead84fa3a12752cea50d461a747ba4eab8e4e1ccc3164ea9880a101c10691389d4f4c848ef4ea59e821a6479e4ea385121142750d30526052d8e5b191de9cbb07840ec821c9643136c0c590cb164220540068e5c886710cc2f2430f861e15c2745c6f90c81270e34c84d913864192744c6410ae13a162bc92fc9d0315e493192f69cff499435885811b8139f609b80269cf71b7c3728eec91ff39ec47f88eb02a2239247fc14d029e23fa73dc8f5247224e273cc2dd05ce2a6273bc8510a01192e3258314836306c40d6802699830d9466042a3854606c489243af875e3f6273ac747222d38be2bb8fc09c5b0c9497d485789ca215c82492e49c37075410e497d89e605ec0b144c9807218ca263c97d098e38b426f8e1a898f131c2648e2092fb25f47174e738d124d0a0e9c22306ee074a737c46708ca174c28e4d7584460f0488690a28f3b088c1e5879d1ae939b66e086ae9cd707543194e69801e001405f4e67824e06ec0ac459b8b361ec2731c63f060d38962bf8e249cbb1dcc2e64e5b8c6e487271fc56b0ce138f630e8a1e9c7323a40a7892685e70af430e82f29c63004c8c44e25864a42c270fc07b018138762748de1201a47e26f2c1c52455055601a81549bc700d40ac9049084537862748ffc9b0f19942ae903298df3f6c01a8c6e940f361c9754603940e2d5c30189cc9bb30a1c85d4af985c62be2341c6850d061cbc6de91de8dd7197429586ea9bab00548134dd3806e4592578c6390af61b842e08665112620ac0918af09887310c0bd84f093872044406888310de270a6e8d00520d937363ba8c44896f3f0c4378c8f06723ee2036c6cd096e4b6a034c06d00d124fe49f919686871af41a14dc98e0619149979082988713bc8c9868b0629055e000800d02ad0bce17992e8895b04ac2564b638e5e1c943564821821a042c029802b0136020493f80c28f730f840f94047808e47ca352c7b90d4916de017920300a620843ac877310da020427f91fe8b6b16dc2a985b48b9b00b4621459d8b3a2d8a00cc0190b99038e00c80e2882700642094dc780324642561c0191585043e00c810e9467006451946d180321b426e1c01921fd2a4e00c8a92834f00640d34dc180324d4a6dfc019222136f600c910a861300641844dbb803245fa6dcc01923b5369600c906a9b3300648b34d978032442220dc01908351c3600c870c9b2b006481841f5803207d2362c0190d8905f600c817c82ff00640bf40878032021a013c019004d15c600c85709b270f1c8cb4bc790021ff43f587f1178d363e019842298970f3c625490d89aa243237fc3f50dfd36361ed913098c312346304d8784e6468a4d5c74f1355337e2bf8cde9b0b08a499441af850a))) (q (q (ReplayFast.packedGroup 6 0xefc5a3464da4d61944326490d921a3e142608f948c9b0ed41d9864d265d2c162fd889092a319449358fd892132c4c50c83c915e91cc6394872f0e621a3a47ac951078224222f1c8f50bc52bbe07f8ec695d33b246b380ff1b5d2b7618d8ae895732d5c7ba8afc932304dc9694981894a20fa4b7cb5916560dac4f146e3a66a3d943718f5e87fb1cec1fe492d83ca440a46cc8d9125a240249ec03324b124562e0925891eb3f9c21240b3842e02ca45fc0cf019236fa25cc649097122ee25084509167277c479848d13ad21867b58aee8d4b2c1449e8ed0836f1a9470184dd1e95006e00d801d036e01a2427ceb106b11eee017807c8f1715e42be8f628d4b136426d8e0e8b4701ec112878a8ad3204434c8e768a97089c4bd45298b2a4392274cfa71f7e13bc27885a31a71132609f83b8881722ec5ac4397877e0f345a1435d909e3e3457f41679f4222fc26b8166822b1aa43208114869f13a435243078e7e404489d430592de23d427e8972856f0e5c5d342ad92a612345a641d78072077c0eb916485372dcc5b684fd13ad098e5a78b7f079a2c2a0bcc151029e263a032c06515fa28641e78b12822b1b5c75740e98f2e074a032c06516b20f44517406587962452031c6f90de22ea2025c04b00ca018c08a80e90e9e0ac420540e981d22b740324111835a3ad2074c52900c9024630d8dfa80c7012c01b809100c601943a791c5187d018e0328add0096375401b80d1012201940308f9900c60ac415082a9229a46bc1c7868910c20d7a031c065009600dc0318091022a03a43a7901704c6102a074c04b006e018c04881150222365c032829b02f203a214dc38f00c6012c01b80911b2e479c08a8111027a031c08b834f230e15a414d904f08950a6e3dd900e84c70ab413140e98552098a032d04f00c902263978f6680cb012c074839500ca0224158854a8113019402581171e9e0e140258065022204540448117094a03a41ca8c771dae3b2c2bc80cd099237ac01a82b71d92365c092813d0876133c7698eb9084e18fc190880b02460c1c15481f880cb03a41ca804b006e375403280dd01a101960328dd5009600dc068829b1f8e1c94399899121910a6e03284a1009600dc048806300be260444f822d85520b42032c385009600dc04880e9072a3b5c1588ec9187e3b2c02580370122018c72180651d9a31dc0dc835d1bd63ef401a92f3101620543ac87931bc23b4c8028eb906424002074c04b01d2001c6d880e9009600dc6ea8f99012205f41168399053503a61f88339009600dc45981170112045408880cd018e13241828ab92072365c0be87230e4a04f48c38f7f0ad203a43c8844a95730ac40254305819a12941cc83851dae3b2c6f58579006a0adc7648d97027a10ec2678ed31d72109c1908304856f3b2c76882ad056e3a3c76c85c10c36206471548b39166012c01b80911baa05f47cc822d845a30fa40fcded1dda0c9475d422d80be08b48e291b10e46207c430c861062d22ce02580370122018c6ea817d1f320e645f883571b7e0c5c39488b3187e012c15491ae91670f6461f44cb806a42f221dc13b266d0d7601b81d503b6459214dc04b006e024403180611baa0d747c8829a80973aa4950843b089210ec251804a898f22cc26384e309951f563a687470cdd0bbe1cc838f0e9a1a2435540ed8faa0bba025c0ed15ba03b40258f9320c608c443f84ff09552a4e104875a81db3e4c21d804b157241147cc8da1054e00ec86b9091054203b42b3908113762a4a6d0cda11baa012c0038687007646f26d0c04b000e0e548c98f931f363df417589c09527368453d437586ea2a4a754c4a30875012e21d804b09463752676c81702c531e6971856d19d92a4e4da837f15f9012e21d84a30095091e822839880974a848f6804b0876112450589d918f23e642458f9300e229ec4b08b7b164a08941238acb007642445498ea920b60e5263cc43b088e464c02580a308b921862b390d6809749b4025886115b931d67c78e8e90c349b4025852985423d4202dcb6b0e82334a02bd0770a51012e21d84470892122c0388399070a31e463a8ecb1b3a3b3476c8861214a00cc005804b00ae016c40a80910efe00e46f580c3017e08840dd91489bef134c26d8df69beb136c2608df49d5300ec07682a71d5127ae9a289ea9fa3347428780210c1211aa56ecadd21ad0dd61bd837513993ef676584db1bd519ce33985d3a6ea19022e7c5cf0ba536867d2896705be2492186c30d06bd2a7e6d08035006635fa528ca791502123448948318c124e9a2eac43f263e3f4221dc5d5087640ac7c9883101ce27ba21dd26d2056175421d8f9321ae16245284a63985236942324a5187323f7249dc93b14c6243c1728a50927724ec16e82eb153d24ee49d82df12391ea60cd87a88bab00ec8278fbc8ba317542e88eae9ea3416c3a686b1229a4ed41c74529829614a25d4c3f11ea10a6e3978fc684c30a6c1304ab98946187a430c48b1db236747658ed71d9a00cc2be84250b26202c406875910de218421a84e71f36036c55c84fd1752273255cc5ad15722d5a7eecd6d070a2e3c76c8ed10c363b5a7ded3cd01212ae630c8cd2899f3b2c6f584cf1da50da61b48ab895b33ef456c4fc79baa3e64549889e88cb1d0c2324fc1853a009a7dec4d909aa3bd27dcc20f03d5) (ReplayFast.packedGroup 6 0x18c4228803d01161d4475b93c720ce43bc6e192070a7a082c96c45c994563d0229dc01909ef1ac462084ed8bde17ac31544cf83ca4f021aec35d25ed131e0b084c6878f08541e340b184e202c2011c27500450f9e61f8a3286830f9c1a0424f864a093a264c56709ed11b61588982878f082473543158e863d5a177c02f1d590ade94b828a84630c542648312816702cc1ad421d9ad229bc53c8a8108da244a0f8c4ed043904fe18a8313027e41e20d2c2591135008e34d8e2e8033310411882ab0a7616142fa85c9235e41cc3d682b5196224ac00c8045251e069458880230be610ac8f982b71ad9008e8af9073122242343018ed31d923a3c76780231d71069629d8cb104620aac2c285f50b9246bc49582b500324a3c0229073034a17cc326842b23e607c415bc025168e3a920f8c69705de2cdc32e8f40834b08bc83982b703e206940b142b799624a3c2ed85230ec235dc4748601158a271c7eb8f4110ce0f1c56382e5129100668af822f20e616146ea91b5003212f421582b71222180c2678b0a856f0adc14d47618c061932386c24505221c32398cb1315fa0f0c57a45f3870a4d244d8453b84620ad4117853b03e21ee40d28483808a058a1aec03325450ade6bb8926853736ec6cf4231a08a310414d8385056a413c118429b82c2310415b8cb11256176c11f82b5055608f42fa85c70f5a17242f9917701661cc484893a311361c8c1ae8449088a15442418209226a1bfc14d4731856e31040b082ab047e17d4658892b0b9217cc145825f085623921aec8d906b917ce11f89b10e621d8437f93410be523964a886328e630c5418783128c6711342288499088117ce7528b10856f1d1c82182b68957011431942b78c0623ac15b8c4102c2367c155904f11ca12aa15bc8eb0c0631042f985ed0e8e176c155823d056d19367648edb06463ae215bc1610856367c493909b11ca276415b8731120a23bc32682a302fd2416700814b148d23960b089bb10e2193447788e5137236ba477c90511de28c24dcc1610cb623944e78e0e91d72c446208d6d11d613fc4ae48eb91d626e24a8c9511fc936ee6dd8dfd064e3bb26ddc329065637b26bbd3c51589285e50b83831311249e56289271c724da243fcb0f126e0bb457e423182c235dc6cf8231095621fc0a793689b3f3b2476d832d1bd535de4838ec91db636746f58ecb09ca4a1a21dc43b0621359e5c8848d16e90ab61568b549a931fac1b94d39a6fa28ba65ec96b16b20bb45c84a9185da4eda48dc2771b95239650f82ed11c90a6e7cd89c11ee211b414d48f7923623dc5484c41885603c2614c44323252fc61768a2e9753096c6dd4b47968e25721a7c34f1e090e461f88390974f005c641856b19791b3e20d82d104261b3a232d18f08c92d9e1f7831096bf0a644a1446588ca2d9a15bc2b71ee10d761ae892714563bb2519d25b14652d16144804a955b023c02540f181e2012c14480f094c70a1c0254a498e8e43424e3cac51222196430049b3883643ec4a1499d9aee09bc7414973975612345d0495b819a2b5246cc87111b2282a47ad02f1aa90c1627d8b50856f0c144ec82ed056d23be1768a4907822d12472c8e511e213fc4ad48e591ea13fc47283c111dd25c66e8831281e303c4159904492ab26d427f8b0a928735f4168493984e209f46a4490b926e250c58748e797e234e207dc1a305f603ea078c2b301e11806300896a8d2f2eac5b482ed13090bbe4b98b5f05da2e9a0e3c2ed169d03c647382b505de267411e8585038e0aac13585db125632c42fa85c70836172448591af15aa03c2294d17125d503c68af8361089a114424584990d2e03c449c8eed1dd21a6429440f195b2282c4a6908d02c60074099844101e241f40bf4697924e25c43a691f70d561a1c34b84b9003a058c4dd490b95aa071c4ce82ab0b0a32c420d826b121601947768d9f1dba3ba472280330d323ea2485c8d912aa249a46cc911121623624cec8e705060bba4aac16110e1239e0e388308def128c881468fa1c61542232c5e51ff5071e15982b513661d1c2f685f3219e11442268aad0d1e0aac86c874702c2071c1c9846518523da41078bdd0a99071e1f889551d622ea403186f70d9226744738927038e28f2347c44d08a21d1c6b38c410d1d26ce2f685f307e6298c15589c68d1f4a5434748eb91d60bb44d9495d962a257457f4eb5807e3e8c953813507653aa67d18113a78204cc09a811296671be42e98670949f377c7088e151a5e293c6e74a3195fe2ccc1e28a309cef0114905896c9c5701148ae44c786ba1bfc32684c68a533ba46a98edd0a5239126f0d26f20be04cc1af414585a2084c10b81449bab084c10681ea938f0e641c9823d05060c364e3830c9b63114423e844c92732d1c49c496d85a6106c168872f0e5635f409b896c9b5f299c51b4da1929a058c0be813706bd0c3620d82d1042e0c346be4d6789324a5a69cca45078e28a25f8c3d1078a2d0a554cafd145e0f14598431988760c62448c8471121172e55485ca960b02141884a9da5ca15fc8d54955a23225464a88fa6929b005490c490592aa24141e0894c927324e457f8a9d162a08a4582464fa32a19d432791ae948f2924518890508da291a5b9c17d06bd2d8618893ad062610ec23f9374921b007465e48e791ce24325a3d2a916c2)) (q (ReplayFast.packedGroup 6 0x39641358ec702063cb4798805d08923c9a02ecec701e600cc94e861d00323cca02ccf3124da413c86b8f331e4e15cc0198059084a20344378ec7000e18749268f2880b33cc404780591e450156798808f1e46015402cc27b1d8d015603f8d651e623c940478f231956329c02a805d050a01647638e590fa21f5c3ec83f70b2a3f0c3be88751102094c12a80ed057e0b0419e833f1d3a0aac79985750c3a314c06085af0b7a06f40e0405d80fe012c6b240599e62023c79182851d8e39641fb88d305ee3a7430e82ab1e650156763800100163cc4792808f1e460fdc02a82ab1e66187405f938d05ed0156000800b00fe359479880b51e4a023c7918cab194e3a7415c926d050a396402e88d3057a165402c80551e521f443eb87d9088a20ac7e1877d10ea3c9c149828f04a202ec83886c10b860e8419f81c183821a84434407f80fe0aac7998ec71e4a3cc40478f2307ee09e407f85750c3a0bdc3ec88751f0501fe0158f251d3a2bbc91287770ed61f4c3b88f27209e09ac0478f231d8e0fdc17b8f310c423cb4221807f00a63ca23b8ce9d00562bbc912877f102a4bac798408f8ee232a452f808f209d297e5278770811f023c00c4a4f924e03c23b8cb451aca3ccc7988575149e3c9c82792b704d63b1c72c861d0b2a01443d9925d057a21cc74e8771055248f46d64a4f9e663cc45a28d65005e0bbc7634a478afa178a177c61d0aea0bbc2ac85e2878f38c402f8013078e076c81d4a3381321f043bc887b242a030c1e48d72946315d42d889fda23a3fb24fdc9fb07a20f3c52f49fb93f60f344fe4939927235ea50bc03500663622507c283073127c68ad867103ea19140bf49eb808a47ca4e7c09b1dde451489b46c78d8e44524e3caad272d26e639189f0933b08547dc4983819e01e24aac77b0b123a22384c70b0e121dec2c486c492a32d3c59e83bf1615216e42d842692933b646ce8c751d9525164fa8704926b31148a28d72925724ac0f78ba30731023e04781ee92570fc48fb8392924f129400c490d8ace158c4868c828e8b186c2f14415882a396a347cf371e723cec8f48f3489131a3c2444511894a1102277d0ed2231086627782190e6a14443a2491d8d1245e232bc2e906fe0ffa244c4990872195c8aa84888d1f126421c87250d1d246e025811c8243012c090490fa63a41121acc3590c8e15c21bac3751ba50a562e0829492130dac1bb8aea920b3edc7a284c11ea923fe3928f868d3f1a7c48848d9827a347241cc32525fd0a1e143918e8be317c4078481990323572352ca0f1df1031606286a4807b00f413e82711a7520660c58df88f6f453499141efa08e07ba329c7230ca507be56a87b7056207bc0668283208a43341c987231bc11ede0f780cd1d511bc66388b5681db49d415e80ed0f6d12ce259853c8b072d3c5bd82e31595131e2c180f083df2b5415a88ff208a23fc56a828304d6128c378916103de1c2c07982a90856131c40c89048de3128c47f8ad5050609ac88980b501e60334154853d085649ac37f8819206a37b437884e51dd9206625280f31072293c40c88d8920b2b8c37848ff85622b52473c8e7121123be1928e8c91d715ec2ba8f1891cb165412a48d9894a27aa45dd3130b650e461f682a107211c1e36587470e0d047e08f86b091233694757486780564892116c283045920266fc891b1a551ee62e085e68f5b3b947738edd23d23b823bdc5631c7d1d8e3bd81528e0335e41388d468bdb17b46af46f995e2358a378cd531c8a014476e8d5316b63ba2352cf171af209bc74345e78af6179c7f38fda8a2f2c9c1b38b3e815f145c057464b8afe1d8a29ac1c50a69190e7208e511ca62bc471b4631803218ba16dc63105b5110600c934c8037006c220440b84ee3c621cbc397081517ce2e0893c8bdb352c6a98d6115e2353a2e5c99d04fa09c46a14581a326310a299c259231d146e6bf8dab064a366a27bcb670c9510fe737851a86e309dc72541f39a4609dc6c540ab815648220e4c8471319038e77984db1be502ae90780aa80c725545884019856610ac32180190b0213dc2f686f10df21eb407193b900c617cc33886450e020fcc74586110b9617dc32388a5269217c436c85db05560ad40f986a50916072410ed0d902c107ce11e8285229e05147d68160839307cc0e489cf11fe2ba450f82ed112107266c08e011c1237fc7018e071c0a072429940638032160427b85ed0de21be43d6806301c7038c6e0843e80c7012c27b86430f5a00642f68581043a018c33886110c8e213c7f290a908561132133c03f02c5087600c84f70e02160402586f10df217c43d683f30c864ee41b886711d16184432388a50f72099c55d85db056a43140f9821c8f73004c12142118422420a3d6c4f70c8600642f685810f5a370440446a58d4a24dc4a089531a12252a3d6c4f700321be42f887010b0215342a4820f09322cca321c4f70be23102314cdc108c117ae4e689df0a770bb447944f789ee20c400c44f789ee17ac00c8e7f0cdd13de29d804b00321eb45ec86430cde1d2c314821b276a47ea01ecd6f04de399200cc4f7007a17c400c47ada09e11423b0cd6d05362c4234bc25d05563fa2318ce7912890b6e487893505b62472315ca17162114ee21584a11d4500f629d803d0c03012c21588ba807b14ec2f7842b0942) (ReplayFast.packedGroup 6 0x162c17b8e3508920aac15982b51c52379c70c8d8921ae040c719862105120a147078ddb07ee0af446982f50fae00043be90d285ef01fc7108dfd06d236241aa82a71c320f04719861d0aea09ac14482851c1e376c1fb931910ea1f6417b8103089238a21e0c58b21ad0d566c48dfd1c6618742ba8de71fda21dc41592e919ca0d521b4cdfd1c6618742ba858b0552379c7f6887710563f0c05892bd1bb501fe6fe8e330af201fc71a861d0782285c1548de706d23fb21e0cdfd1c6601fc71a861d0af210942f1880d0ab221bc2d8826b009501fe719857905560ad46f38d89142e109440a877f00fe48921b4c87710563f0c3b380b106ab0aec0d78dda866b110c710422da00a25c48368b04840b014c626920280d71d441024067848a0a4461f806700d639720facebb1dda0c7c76441d5856241140fc823f0b86007414481f502c2099c91681d503b6260c09988171b6225620fac1f9003a0a0c11f82a9056a0ac41168e7705a64c6c106892d11fe4bd43374135901612dc406401da78207d400e90d90e6211b409a41f5a1b2007409a846d072d007609a90c303ca195400e8369078e0ac401f80b51dce07d419a91f3090e2d3a19ac2b1056a3b241e380b506ee23cc4ef874106ee051c93b88010fca0cd417c8f2f220a26a20fac937161e2bf44588b0921b23c54337413586d20ad415881351d923bac77689e71d760c7c9e081e50e163b9c73d8b12826b00fc8ae82a9056204d45298eb4826b0ac41b4849b056a04d457b8aff07860f0458b8a1b03ca1c2a09ac36903f208fc09a86ff03ca260c56c4135856a0ac4267870a803b0aa484d82bb06d207e411f826b056200fc1aa896d1586106c1698943263619140fa856b003a04d428e846b087e3a447708e450fb61efc7e5879f1dbe05fc7b7443f86aa4c6c56182a9213607e411f803f128604d420d856b12da191428e846b13660ad415885630a421bfc0f284cd055200fc0fc823f12da10fc8bb896e8ac700fc4b682d3263619bc49688fe86ab07e4154917721360da411f82b5056200fc142825d22ba058413391f3249607940ea90d9130604cc737851d0f5a158c4d8866f06aa3b6a2b1d09b089a1b9c85445218b861b143b5831516ba182c363451d8da214845ae851c86d30f1c1b493c108ff436465e4369878e02ac1b493c1087f00fc8f982a90db2426c15881e503aa032421f8e6f08fe1336861868f120a098a23fc1f9055245dc4d8847f21224c84169447f83f20a2c0fc82a922ee26c4861803f23e6426c3868141056d0da60fc82a9078e02ac11f82b5056200fc4b691772136170c9e081e503aa076c064870d0b5e205c8f989b1059e39bc4fa85d90c510d567478ed91d723b2c76984cd15e107e686283c705520ad415888410ace0d5433a93c103ca0b04385847f071e0da42d788f70c9a07e457d447f93a641ca1aac2b1208a21042b1904f218a0aa415a82b10baa1a6c1c2847f0c02170c01f872913720d541da93c103ca07540ed80c90b5e46647c591f31f921a3c1cb8b1285df00bc177447f8d360e142ea904f009643141e382a9056a0ac405a8abb0dae1cbc16980ab08fe354476d8ed91dae3b2c37089c28daf22fc6f0469b8baa43143584601807e45749258f488bab0e6434488410ace15942b190c505520ad415885c3007e45740b0826723e6492c9168da103ca07540ed8a5302663e7c385909b087e1b5c3a685d48a173b0c78b8e9715e23c6224dc64d06360ca402a447f9aa63b247748eed04fe1a6c5478a7512323eac3a091051162296c84d8a86878f18043b8803f08fe4f0406482b523b23d24887862f0eee43640ed81d503ca0ac43a982a90b8626c41e3870d0272205c33792db0b5e02b45158b8d1e9a3d842858f5a878f18bc2e18fe905160f1c6cc8133093625623bbc47f056a3a9a23fd3c1056244fc0ed81d5056a4764887862f0b8600fc1338ced245a04cc3bb874b15da1cd423f89588eef0e4c1cc82831b411dc609b905f03b6419a3b5d14711fe365237bca3515222402371c33b14251b061ce8a968d430794327cb9f0ded170e393820f18921532170c29107de0fc41f983ed119224442e182bd18da316c635861d05f62cd4170923e8b870fc41f683f311920a442de82fb1782329465185750c3a1eca2dec3ef07e60fb455b8921156116be3718f411e761b7c79f44ab85320b34397823d1b7d032e5b9835f01964c52202c3ef0412084c0d484aa874300cc952412181ce048219fce511c6e362c7c78e46867b08a444e42f19d7a37bc1928efa858306a432783b283e307c439a42bf955a4e4a147c5c11fea3fb20d8c1b120f109568a888a484a32d8c13d82791add07063a083e506da19e44038d84837b122422e40ed955203b451483bf143103b61e083cb15e9023e358923480ff03cc00c405d87361f7a02ac05505660ac41538f331b5a3b1c74e85c100ba359401580ff244a1dfc4408c531e61017602a82b31e660a9c74e85c1056236b4763808f1e463cc41788c531cb221dc0d7882b1fbd016630e929c80ab3cc40478f2300aa36b476382b51e66187402c8753080a28e4203820b0e460d6c7da405980aa36b415a808f1e463c94154804100b247648879093157e0ed437f80c91e9226c202ccec7056a3ccc30e808f1e460fdc5aa405580aa01fc6b28059050a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec2238e130b2615f4852880d10de16b48f582f38d3201fa003c0071bd90b8e6f683c71c2e385430e8dcf04e215f41718ddf263221b4058c82b1f8602c2171cded1b9e38542ca83c71c2e18741388e810552360a170c3c71c2e37b41778e14857f0aa46ef4291857e00620fac14b03e909d614b87b50e5606b212ac2971365092e14f829d1f3908561ed8706841f0a5c1d9821304a906b614b82a3077206b411e802704b6250a0fac3771c0107ae06681608393266481c83950e46032a08dc49b03e902ee7838ed11e1648d46f9405988da41dc0e4404980b201247788059209e0a441228a1505160164393820f242d016614883ef07e2016405d8c7702360dbc5f28c730b860aa419d8c1318b20c741588c7b073a2b9a08dc059049600cc3258291017631dc13a859507e20fb44d8869522d902ee1c880590522192c2ca824b07e20fb45de8277240a439202cc7330e4e016405a82a906de02ec1c882b50c5a0b8402c82b10e661c9c32580bb056a18b41c8829104e2092c1f783f107da03cc06683930d2a195c5ea8e3d178902ee05d8059016a170c1b782a90e661c9c1f883f307da0ac415a862d1192244408d83f718220c9c62e411b852232b419d8c968177016405a85c306de0aa432584a50562033415a866107e20fb46568ccf0c3a0a9202cc059155a00641f987330e4e0fb431680aa80b302ec325829104e2092c2bc82ab00b2301466b8bd480b3092c148864b249e09c402c40bb8b7a129408d864b05220fc41f680bb054a26c430e91f1215e085415981eb057a0b8c62f8add18b507ae1f883f307da07ac54c89a106d62a520f5c3f107e60fb40f58aa506ca269a0f5c3f107e60d8c0f5421585220fc41f983ed18da193415e8aa5152a07ae1bb89a2817716f425280f30236192c1488271049631745f4803301760acc1798cba81772fa404c8291057a0fbc1f983ed195a07ac92a8c9324860e743e18ab1152e1df41e580ba83d732b45f483ef041e08541f983ed183607ac0e18a1f14122be450145bd823616f41f6864b052209c42ca83f107e6006434f8cbb18ba187451845bd8e661c9c00c862c8237192c1258391023616f45db82ef003231b22dec39105220af42de866505661a121c8c289072116f639987270c9618b414882bd0b2a092c2bc840f07de0fc41f983ed023624442de88c905f61a6c5d68bd51782495c435469b8e661c9c325862d04960a443b480ff06de0b82342c24b0c9615e414882b90b0a03c494686150f662f12332c3bd149e0ae2330c29107ee304462d8c5d06421b8a325c24b0cca192c63582a918020fcc1f792211a02332c1f682ab1a2a198436c89cf037203b2330c66507de332c1f6851c8c971a6c342866107de345415a864a8d37199466546858cca321c2e1828d0572170c1f983ed0d0a1a6a330c28d0cca176c33085c3057119862ed828d0cca0a441f783f3190e332c61782bd0d8a02d41b7866119450fde14882bd07de0fcc1fb8c1b1926198619086c087ef0a441f883f307da0fdc3308aa50676305a362c66505711a6e49380aa8d0b2ab408d4665849619940198c8705220fbc1f682b3054e3454635857d19ca1f0c415877d10ee311452e8d728ccb0ac4600465780a200bc2bc8595117519361488bfb1949192e1f683bd133a03b2317c7411f1117c682785f08beb36a40808f088b3701442e686990b3517a60fc80cd24dd166e83f824e85b73a846ea82db120e24ec89c91c485b721e42f482da80fb062c26d859b00fa002c00687630175166e3b7876d0f1e1de490881528adf03fc0828dc489d313a4692434b89ca15fc60441cf8dc2073a127c2771c5d06ee2728035081e18e4094859b20aa15bc26586dd0db6202c408821f0376048c4418e2d107247f40b791230cf21fd43fb87f30fd6081c456834b012a16ec12743d3806a13942fa41cf873a0f4a026c1990dda073c4cb88a917b6013410343d387a620e2314c2831f7d1886370857b1b0d18062cd855d0bcd16be57885af1ef117d632592e48b733c44571459b8af619948599054882310442cd43eb87d616e445b42c98bf60b222f9c14b07960cda2f1d2b30b651756142804a88d3191c94d407988d201e400a801718f116c614a839b1fb116be19681290c721f722c5c141199115ae0c58b38810f170c04344c98ada13222b1c2270cad133e3a384ce8747181c75b41db83b6170c70d405787a2015a1a0c3a3068114861f78f808a3b0e5c39844cf8d924eea266c6850d65131e229875a896f0fa439b86790e3d121e13b81f31c6e17cc723446d843e088411188f088d707bc1c7443f93f629dc53283cb1401109626385f4878f0ad400c8aad15a90f0e0738db88783089c1e58b4b03a5049e093878d1ccd0da61b487410e762e421b4cb550e722d62081c031084a20543c9810306b90cd60188a230386040e007815280ff0cd403f8e351bfa38cc215810285eb2f84287856d015a12f496e813c80ff0bd421580f100fe34cc6fe8e0f04f210ac7108e33056a362407f83558af20d5219ac07f1a650bd603f8d33124e38d46fe82f51b1238cc3178b811c460bbc19a4355a61e002c45e42f7a28a3fb217acdfd124e38d403f8d331c66040c4938e351c6615d403f8d331bfa09f431786150552110c6f38e2313fa4932081c2ef1c4101fe6fe807f1c42) (ReplayFast.packedGroup 6 0x1dfc4058fc3006609ac31081f31fd640cc1918d3105d60b7c2ac8d63205a02fc2b3800b0cea0ce412b4185805201f46a28155017a039415980c520aa202c4158ce5054e353203ec15501ca02f4019802904fa03fc13781c904fa09bc07f81851bae00cc01e81c300f907ce19686e10c0107261598e8720aa20543bf9225054e38ea0c2c03304d6011493890c51d0e24e482a88151022203c3bf888310f648940608e3b03720a9c01e862106464a9c72b415581ca00a4135818504fa09bc26d81551bad06160728029030a072426d8d30839309ac0aa418581ca00a4135827109b634a40aad0c509b224e205ec0e5005209ac05e8155039209c40c28d2109ca01048f589388393055407280bd005209ac693804123d624e40f584e51a61055607280bd005209ac6c8827d04de01048f5893903d613946eb40e5805209ac072827d04de413c73840e5805209ac0728271209e34f2072c26b209e35c205ec02904d602f40aa803d01ca06146938d31056a43140628939055217a437c8d4c830b00a40aa803d04d609ec1388abb1a4234a415a81f90bd20aa406284a5018e03340e4861d1d6a287a0aac02902aa09c41588d2082ab0ac469340e5817a00a413580e51a4e0ad402080c523d624e415486e10f723532072c0bd005215e413892f31a42203c15a887b0552031458d8d34817b00a41358d9104fa09bc15a80410562399474391eb055224e471d86e115e2170472b85e90bce375a014c26b0052413c82b836f017a03946d382b505620aa40208f171ef63a5c8f585c105c6142c37085e90bce2022072c0bd005209ac1398abb209e03945278f1681cb03947bd8029017a393c028826b209e415c1b7802f0afa415440588151022203c7e187930efe220c43d8a3302aa2024022902d218a159c17186e10c4240cc2aa83230ab215742dd8ec30cbe19d409b873d0672095c0c2810119d106163bf928b0181055619a81c31c3d039605e8e4f005209ac827905706de0acc78b9055101e21ec40a877f101620ac2be8051046e3214644802f081e0a9c74b8ff90f7a170497489151ae62f6c1cd86bd0586092439c81251fc21ec431d8635062e3b0a05ec02904d6413c82b836f04ee15e445a880b102a2044407882b0efe220c43d80bd101249c48628e5105c603940f981491ef60a9c1b88e37067e121c73492ad1ff21ef49748d730c3203f43cd88e082931b8481985550aba16ac32f40e584d602f440490c5005249c413b904f20ae0dbc15882a90bd2190c7bd40bd805209ac827905706de22d4407887b04ee039417180bd1b160ad415882a91ca23dec71b86e1065a170433385ab0bc102f607282e3005209ac827905706de22d440a877f0ee6202c13b81551ef60acc72880bd00f638947208371025606141d78fd9255e38da05ec371005e003c00680bd02921eea0aac8b5102a1dfc2bc802f065a070c6f18155001e4a62072c02904d6413c82b836f116a20543bf880b0af209dc2c4884103e60394725812b06e23dec0e1856a86e300bc20782a71c6e2f6c03a922481cb00a41358589108207cc827905706de22d440a877f0f2615e413b86450316040c72680e5066a3dea081c1c502050dbe1b784db10110dbe13590c509b20b8a139c27f04e6393a0c2c3711e1900a6135904f1aaa0dbc6b090c51012136c6ae826b06de35848f5804103e64314404904f1aaa15e401483b31abd00a66ae826b1a6e0dbc6b091eb008207cc01490c51012413c6aa857920aa202c40a880f10561dfc43d81851ef60a9c6a58f8f0f7a245497492251ae6156c11081c50d7a416406c8782830b09ac8278d5520aa20543bf879310163f0c40791eb0052005c2bc8595177e2eec0e18a33066a288c06082250016003c04a809709960c846a78fb10672095c1c885bb058e1f340c28206872315e449e8745223627421b7c26b1aba413c6aa865506de20242728391002e01040f983b91abe41541ce880f0aba18d431c863710f6353c6ac831707361ef46a583af20663dea1dccd5d0caa0dbc4048391008207cc135904f1aaa13942bc83b385660aac7bd8d4b03860e8604c83a0873b357432a836f10120e4402081f304d634dc8278d5509ca103c2ca905510162044407921d110621ec1ce439184d6413c6aa82430b0a357c1c88d2305520ac46a58f7b0dc21ee21c8c26b1a6e357412185851abe413c6aa84e5081e165482a880b1022203c441887b072248741cecd4b054e3dec1968620872309ac12185851abe413c6aa905510162044441880f10f60e746ac855d0c7240cc6a78f7b1fb20a9c1cd87bd1a950dbe1358d5d209e3554171927120f6357c1b781f320aa202c408880f110621ec1ce8d5902720e442ae903311723dec0af8d5a873b35742bb8d370b2a18dc20a8d4b054e3dec370865f0b5615521c8c26b1a6e35748278d550066103c2bb8595046e1a646c78421153a33f4405436fa4e20aa415885e90bd90b8e6b0840b1ca50906494843d0482009a170c25d1e85097e141890d0485092e184825f04950afe09b920c83d707ac0ea4007800e10ac708400785c234bc1718285057e107c003844a857f0dbc70a82bf08e50dbe1708d2f05c60a1401d841f23d621c215fc36f1b0638541e38e171bda18742be880f10f63fb415f436f9c2a0f1c70b8ded0c3a0b8469782e3050a)) (q (ReplayFast.packedGroup 6 0xe62f5813306ee436465e801d044a4794400879705da05fc077825b21b201c40a3803903224574036816902de07ca099c17f21b2007407785eb02aa01f41388039055607d41308133026e01b41078f1d0e5a2cc417d8b1e8557055403e872f0e5625dc59882a3163e465466042a384b245dc14c8dbe84e305fc2f5825b84b6001a0fac15500fa180c48e89f282ff436465e836902aa01f41e6851d16aa0a5c893820f054625dc84d91770582375480287290d6e1cac5a681e7163e033c16985f902fe09143408b50803b254c00e83cd079625ac0d3d0d9120500762f58111003a01c44a98377044e259c3a083fb10021e5c12d81908223055403e816f02e225040d28962803b17ac4a9837712ce1d0400e81dd07964ddc0fa87fd27821fc40d3815500fa0a3414b894b03320e9c17d894104b20a2a077c01d03ba17ac0888377079603bc0fa93c115d103be153801d03ba04441e585eb06ee0bb40a5815500fa426c8bb8b71164e150c0b780f7167e0f6c0b080ee822300740ee815500fa09c49e082ab077a0af41158b3124de417c11f811104ba1b3a15ec01d04e24f0415382ab803a055403e81a7052e03b4574860313e61a24255917884e317ac00e81dd0296055403e80ef04e2001c07682a58d9606b2138c0ef003a07741de83db16620a9c115c5eb0296055403e909b22ee2d340f387f9163d03be2f5801d03ba052c0aa80ef051507765208bf1120503be0aa807d04b2079c0ee8cbc803b055403e822b21b203741288cbd003a03bc12c887f03ce09c40eec1c70cba0772138c07d0456037412885eb04b7053c0e341dd9a5a01fc4188e0d1c1610ac1778e0281df0a2c0aa401d82aa0074145406d8c0609c200ec04900fa0554128822b0556096412d80dd21b208fc11e842b003a25341308e7d23e604cc077820f0a3a07741658db91f5e01b47e4868f03cf0a944f989090a75077603e822b034f006415c40ef809201f40aa825104560aac11e826123e6096c0d3894d1cfa037400e823f04ba096412290d9077a077415981e7054e03bc73782bd0bb218244fa82c2857b15c415e86531cda0b0e3018f2b145624c215ec0490cde1d3432042ab8092096c86c822b0c220b3c2cf823f047a07544a685c7004e077415c42739e8e26d2138c66f0b9109be0108b5e838f071c5bd426da6162c3a0e3c1c712c109865d48dc6839328fc27e898e82ab0554128807d20c6187c090c233094604820aac1550d2a0e64025807d0392128c80d41c982aa1a5413093d3233a0722130c25104c20bac13693d3172109b612881550d2a1b648ce80ab148109860aa86950732055434a93d3233a095e05589fe849312941244251894a01f43a88249803242e20aac155150609244b482eb05ce2e3c87c8b568493055454184a5171e0ba435a8b5682ab0554823807d04922a1412182508437086c276425180fa187c5559153133627fc5368a6120c60e248d08a690a464f5a124c07d0492187c555915304ae0bac5c889df14822cfc5878225265a277c0a593ab0c1a0944593425792d623cc481894b126e4dcc0a5932d275618344a0825185f2267a124c07d0487006457641f98dd21954276415582aa450c0aa81f904864f4c30f424380fa436c146804b01ce1d0c6c6903d272e0dd4076824904862a044cd89ff14da1d0410f819907f61ff43f883ad074e1adc9da8a6905f62982121c07d1b1a012c0739397207a03b485d90db04a2095c121424980fa363402580e7272e40f407690bb21b629bc128824904af19a43358261071d092603e90db1b1a039c9cb903d01da0924128c2a704a1092681e82438e8624aa0aac07d0c0e05540fccb8f15060ba41758b57207a25a20aac07d0c16183c7bb407d80fa08d48338154839302ac4814185871a3cf20aac07d02aa06144b38fa5150207245c8890b26ce418c8228b8f070e0f5428b41f38e5a2c9a0e4d3d300f9061603e818503924f4c56941c9830a055449282eb14ae01f448581c923362aca0e4d36720c62b441c38367154d06160aa807d05ca0b7c489818507aa0f7c4a5890b12d6418c1c6838712d20d9c4a04185a08a01f20acc45320d9055635a807c815706e40b080f1145602aa078c1b901e227640bc89b481e3052c0a68b0a815719bc03f407d80fa02ac072c6f101e2039403e9394829312cc27940f180fa273405586f101cb13fc2c1407d894a006403e80ab00d503169bf8b56817b012433940ab8a22411c055407d930227ba01ec29717d900a6135804b0052039405e803302aa01f40788271007a0acc062861d122a0a9c69a403d805203c413880e50af201f40aa80bd006609ac01e8159018a187482a893d24ce202c408880f122a157469f8843110621ec69a81490aaa24e437290c523d6172c69480171a3a350428484ac82b300a4078827101ca15e403e8155017a02d413592710556423c1d08d3481e301f40aa80bd016a039420f802904d635141368abb030a00f40ac870124e203c41558d31213e3fa46a682bd03e60cb419089390392358a0f9c2db140507262c28243002e107c07884a50be23ec44a789ab107d056601e8d45006602d41359055101620547e187930efe072449c90c523d634c484f801714460304005800f05ba0bac0ac893d064215646b1825706723ec20e4d055101e21ec4088883102a) (ReplayFast.packedGroup 6 0x4c1405a938e80db03bc088815500fa1d0c9a8806d02b206141ed80fa830b012403e80e701da2cc459f89c904460d8c9d2816f10021e5c3f581d30cee01c423586ae82b319ac33483c280db01f49a88111003a01b40ac8b3102ff0bb459f415987b63634365860f0c16310418a406d822201f49a885eb0296252c4a983db079601b2065c0ef0222055403e8b1d16560f6c9a880fb00722502046c15902fe023407789bf011a03bc088807d26a200e44a08b1f164e1d040a580e91aea148c524408d822201f430180cb0296023458f8b2907261cfc6ba8523149244b400e408d8222180c1cd815500fa0964896808d09de055403e8185171e0bb480c8968830b052c39f84fd1aea2e0c29182ed1492258a046c15500fa09640a581110c0606144a9930d21760a3414c872f011a0f140cc83a70fea1f94197418582aa01f42998b4d0a8609640a583c5073603dc0b4817116a21a4c9b540cb8222273408881f30c060f140cc815500fa26fc4f0825927421ff43f8912d0bd64c3485d828d05321cbc1d3808d85f2032c0468b7282ff044419c817f03ce07cc0c28363157107ce11189cc830b04440f3818505f60f140cc807d057607cc0fa89cd12d219e497093a123ba07f410188050ffa091438b86c310661fc48c78965074e257c1468bb308de0b4c24584650a9d0616252818483eb06641e2811103ce07cc17d807d0576083440287fd10661fc41d3919707560a345d9871521360d1c1228fe905a60b44232821304560bb40fa422b8eb62e22106c3c50222079c10693a113c1083608889cc83e70bec08887e90fce1fcc3fe83ab0e1e0fec4e641e785f60f140cc814b02de22845e381e725c20d245ab871126ed05fe17d811100fa05fc209801d01ce06140a5836503ce4e7c122932105ad079e17d83c50fd21f8c197418585f60f140cc807d139a277c1118363274a20043fe87eb0fe20e9c1d5828d0e2a4c34122834682ff012417d8339078a0664088807d06c205fc4e68223030a079c30389df0bd64e9423587fd14c61fc45d2930c83cf01240c2811100fa4d3c2f5846b14c642ea0c2c11102aa01f433586691b4a0f0c9a785ea82ff01241b082fb06720f140cc811100fa052c0b78bc700da05841e3817f0dea19ac334889082ff01f4576821f06c205fc0c280f70e2630d461883fb0c3a2d520c2c953274a259a0bfc049155a11aa0acc3c503320e6c08883e316b205645c980ef16560d8c17d89e3029605bc0038bc7232a4ddc1b484a5193203dc4b540ef82aa01f41c58689223e03bc00e41598d2a02aa088c15500fa40640884133944a290c51483671489044603e8155208a044403191bf071a083400e90ab055e2bb2088c15500fa218c8a9904507ba0f7c0889063071a04cc4b58b4317262cac38d8a448267055403e8863026602ac512413382662d049c28a4282670d9c0558a28822341141ef807d02aa454c4318273071a061400e40fb81ce09d2077d17704b212ac85d40eb936a0d8c4df40e9921227ca02cc01d00fa039c4e3401da0c6007443f4039963e0bb4593401d8bd601f400e80390e56184409981e701d60a5c1ec805903ba052c07480fb12a62c7c5a680ef07d205bc2a180db00e206448d287950326066c41783bb16a61b34802815881f703a400e80eb07b2077402c813303ce00e4392872f077a17ac0aa82ed274a0444400879703a601c4359914b1e5503a600e80eb07b60da41ec81dd0266079c2f5896716aa2c9c077937702de01c4074880081d704cc01c87250e5e00741de85eb01d6091407d8b55164e35ac3598b8e81f717ac07d822500fa00e407582cd048a04cc0f38611003a0ef415d82ed163e2cc45a683e902de08ac17d854301b607749cf90d90fda1fa465e8833040e1fcc36681a317664d5207dc0eb048a04cc01c87250e5e00741de86b31e5503ae03e81f305a203ac069803908ca1cbc0aa823f047a36946be8085096a04cc0f380390bee1cbc00e83bd0bd62e7407d846102fe2c7c5988b5716a61cf48e040fb92ce2c9c59f8b891706089407d41f3854e00720d6c9c102ff0bb47cd413380fa00e40aa84ab22ed00e600e815500fa00e41539176807300741de85eb00fa079c01c813321b232f40d6896712a625044a5822702fe4e920d6c13321b232f401c81e7003a0ef42f5807d057608940d682ed163e2cc417d81f3048a4e7c3f687e910661fcc9aa919704b70a345d9909b03eb1b345a641f380fa007415382d2835b01f45aa8b27167e47940bfc2fb10021ff43f587f1273e45f49aa41338072079c00e83bd0bd607741f1814b026605fc1768b27167e05bc0cc82fb01ee2f1c389937682ff01240a58b1f166205bc17d871b01ee2d5c60e8c950e862642099c1dd00b2079c00e83bd0bd6259c4a981111282252c7b693a48073079c00e83bd0bd601f414b83d921ea426c169805903ba034c122803901de259c4a981111282257c1f293a50a86200440282070fd6066c9cf896505f23d4a01cc28502a900762f5807d007207740a5801d00da01946c680ec80db0584003401d82aa01f4397801d047a0a8a00ec07d0c221cac2f5803903ba052c00e80ef00e208940f3806d169a2c7c2a180db07d205bc8d2819903362cc496f8b5280db079c2f5803903ba052c00e815500fa0bb41e58b27195e05bc07b81ad167d))) (q (q (ReplayFast.packedGroup 6 0x1144298501098647cc67040ff84fa1694037828304ca0aec1438c63054e31fc66180ff0eb90a1e97487bf10de16d430e8c7e84fb09f463f4275970231fa139c54118624ec49ef413f9846338c09f908a84e3150c5b5426f89b207f2136c4d90425098663180a119b1097600e8c7e84b7007464042518a821a64280928108e5092695f84308427150410942418a7e337c26f8b2c841f0074107422b89863382107c20f0031088e972821b9fee3032109c56925c9083e2518c80841b15d4014921e8407150c2a08df083fb007464841f98ac217ec7ea886f240216cc80e85fe83ef36149bc92ca83eb08a492441e7885a05a497341219596079c09041f1935e07be0788a3c83cf406456541dd920628ec2468a408093012417a41138092044a0ebc04903e1074e0248cec838f01244aa41ad809207ba0d3c04911b10616024843a8037012400d417f80920c620adc04916c1055602484b8822b012408a413f8092075a09ec0490ba1044602485ce820b01242e940fb80923aba034c04900d103de024859c81df01249d640a580920292073c0490c81034e024813c816b012440b407d80921cd2036d08100d701249ba864880cb04fc4de405986420c8c03f4057939a01ec5374039844a087c0d3401d80720074088815500fa02d402c8b5700ae01944a980e71bb24e5a032c0390222055402c8b5700ae2bf40778b1f00fa01ac0ac8b3105f6019428e8aed16aa27341b080b516b201b49c3939f16a209148c782d705a62d3410b828d26aa1fdc41992cb085a4b9a036c0390222055402c8b5700ae2bf40778b1f00fa01ac0ac8b3105f601945ac86bd0a3a2bb45aa82bb0fda1fa441987f31b26096c1d4406b822200e402c8b5700ae249c6204059803a01b4035805880db055403e806d05062b0a036c111007201945ac801d02aa01f407b806b16aa01b44a980fb163e056406940fb8d2a02d4088803900ca2d640aa807d0a6609645a682d3139a2bf42fc80db051a0a5c1cb8b3109fa2d4464d82f91fb24d5463486ef0fed01ae34a8155124e01aa069c0d3166103de00e807d091643cc31881110072007403e848b21e6254c082806502aa2d5421282ad050e292a05ac039022203dc05a8b5681ef044401c806516b201f400e872b12ee2cc4303805906c21c940778b1f139a2bf428e8b4f0cba053c49f88ed16a502d6088803900fa00740328b590e5625dc59880b5163e034e1b38afc816b00e4088807d02aa0074303805900da182c30782590bd613f45a8823f122d00e601c875100fa092401cc03900fa0554088801d00b20e4c12c807d011a2b0c01c8155003a016403681ad092609048c9408d802a09ba036c0e705124e5a01cc01d02aa01f44ba806d00ae0d8401c801d022217ac43f91b308fd01b602b836100720554077811100fa12949a881d30a3a023411383fb113a1c445958b13168605bc17d879900d90236479833d13c5015e00e815500fa079c02c4039809204440aa807d0072023425286070e962bb4341935103a623cc39a85db13c614741148056811b0074088815500fa25d42f54039807220043f2801d02aa01f404680d312ea04440e3887f079a053c32e80b50665034e024806500fa056c10d8aec816b007403e82f905f605fc1ec820e811b00e4032822710021e5c036c16f00fa2dfc1d1801d022201f465e80e7272e2c4c038814f0321019686c801c807303bc00e89bf00724364595403980921b64077811102aa01f411380b5128200e4303874b15da1a0c0e987350bb6147402bc6b703f1007605a811104a2077400e86d900da21fa00ec049011a094408881f500ae00e4032887f003a0d840ee85eb0726052c0b781850e421cac06983e316624eb417d8c9901ed034e395811100fa1b5487a8d3916a6034c29f87a8811b094408881dd10fe0da465e801d06c207dc3ff8895011a061435b86eb038d0236088825103ba00741b08cbd03ee1ffc44a805705da07d401c887f01f62e3c62583671712023459f40578222094402b85ea811b1b540464057822209440ee801d06c232f44a981f710021f940fa894100ca21fc1b4814b072606148a6865500ae4b3c4b286d5129505fe0bf894a83eb044412881dd003a055403e85eb10fe01940a58259158608fc0ac8eb107c6378400341e780921a0c576874b0c0e1ab432086971b79074e0248aed0bde1a0c303874b0e6a0a5c7a1825d1fd10616024807d030a181c3a586830e69061608885eb029601b436c801d07a2055403e8161000e0f8c0acc283047e08f412a408d80fa01b436c808d022200740aa815907260a5c12c830b20990566036807d052e06141688213077649bc0ac4185822201f40aa93330039056608880fb022201fc0a585ea81f71b64755865904da0bb44b4408d803a01f414b815505060b4a036c15500fa01b404680cb87b60a92046c0b500da0444046807d1662252c176912d167d02d60aa901900f901b6088806d011a055403e806516862e4c14b80cb197a4c3405a82591655032e03e829702222d640aa8fe9048a09645958d6b13c501b6024808d0222055403e80cb00da01945a18297016a32f4303874b15da1a0c7f487350bde0b8205ac07d052e04445ac83630446129487b930d17220da44f1872b048a4e940a5816f10021e5c3f581d3273e01c417c83bb0326) (ReplayFast.packedGroup 6 0x150c29f849916dd02be00a811309b6309a00ac01504b6150c29f849916de02bc2a1853f1f9e2dba057c161197e43aa00ac015006e1f548648160802b096c24c8147002a00dc66d80af04b60444278821702c502be12d81110a2a02bc2a38545035602b423b81d6835700dc05785e50a2a0eec32a87190a8608040fd87130a7214dc5b58a3b16762dd41e487a48223074c12d401584b600dc948811122ba005424c80af08ce17942b284692269044601b825b1f664a448ae80150c8e06ac25d8693022200dc7d9864704b64a440d593bf097506ae8e884990355076e94886471f661624862804526de10148d4838b0496471a0d5c5430a7e15047d38b988223119c3ea8110822701e421581db0226150c29f848903562dba089cc230a86122451d8b6b02a2044a0edc27d03a7150c2a0849916d906ae29c81ab045e07b205ac4d700c101e601b80790169058e022854703a501e603c844304b9044e2a18b0880f300dc03c90c319a902d68618cdc80f301e405a8aad02260064675411399ce30343ac886d0b26339c01b92bb041a31fa05ac44d00f3430c01b4069981a080c5e9402f806e01a45ef802f21862fca017c02f03fa2ff40f4806917be00dc29f85410b1249bc5f38be3108a212442688110a02300c35188b517d629ac5d7402f80f22fd45fc81b9016a058c017811282c707a40ed40b5816a2ffc0f4853f0a5d02d60f4807917ea01a45ef8bf90a8614fc022816102c6077c05a847d0a722e520fec06913d62f7a0f4c06917be00dc26984c117fe2ff47e7899480f301a45ef803703d2206c41381fd09a613045ff8bfd0c8a307c5fb845500f107f60f4875910162074424806917be14fc2a0804523e62ff425384a90aae001421341e9981a300a0f2c5530922212a0f0c63f026212ba0edcc0303b315e421340c98af230cc9e8406981922ffc5fc854109ae01a45f98035180615e4213814310222fd442885030316044e2238bae80d303245ff84d700d10326064842b17e5032626d806917e603245d7811317ea300c0a1c21b25e5044e2238bf8819301a45f980370a82302c0c58bfd0a0619144288811219615f403ccbdd180d01a65fc844908862ebc0308bf4806f10ac01b406788863092030c541031611e410140478886096a01bc1fd006e011c41d826f008f01840338037008e00bc03c81d5006e011c030802f03fa090410781fd185a01a461a404780ce00dc023820f03fa14fc5f98ceb19c61b7c68d8cd90152032442c85310372010406840c983fa1d6412d820f19d600dc6718d1b19b21b7c03085430a7e080c66a8475172a133c5cb406180ce00dc12d8047041e07f429f806117e633ac6718bc90dbe032468d8cd9088e0f9c66a81b90a6221643ac82652122311a064c061006e0322030c1fd09b2044a02fc06100be076a089c14300ce00dc0898bd103b2075461641d9806e096c0fe8035088e33dc1118d128227083c0fe8113006a01a468b81fd006a09b2089c0670286083c08981d51869044e0fe857f0225073e0ea8c30828707f42bf8037008e083c6038bff09be044e296885d08ad032641d81fc80d315fc034407983fa15fc023820f180e2ffc034c85b0a59019e251825a806f096c0fe8079006e032461184dd00ce045c5e4818b0a86127c4f2406783fa00dc0648c2309ba01a4033820f19d601e402082a9056203446318cc3012602a406785af105a32743e285b0819f02a40538260819301a44e5807880d301e401b806918461a8412d406983fa00dc1158ce12786210c449820f19d63f8c66182b100f1019e01b81fd041e33ac2bd80790a7e07940f48c2319861374370832d00ce33844d687e080cf00dc0fe807903d2330c0f28c23041e33ac19681b90552318c0e78c9d019e032406681d903c2096c024814319b2009c050806700d220946238cd51faa0992001cbb1184e000c1014037806e01e412d86a10226057601780351761044e0fe84d904264b94408885104e62ec40fe84d9006a084c5e940ff8a861504281884b10a21d644088248806f096c03c803701fe0794089815c81ff03fc0fe84d904b6111c61285c5186103fe0fe84d904b601e4107803518aa084c68b8d0f02be01246814079808e07f45f9807917be00d427280fe848313942a093e320c9057e22a8823085103fe1098c0280f3011c03c8bfd008e07f424a8c0280f3057c0fe8047041e301c5f786e10a7e09bc5bc8d1116fd011e07f81fd041e343413a8d0500f2341c36f824119ba0944023830284a31b7c271853510ba21f49288c6704a20cb41538cc684a3138c36f853510ba21f442f88971246157445c407981fe07f41078d0d00f2337426c82511a1501e613a8d050a86150403c8cff0b7e11644148fd310a221dc8198cc702be0c0c26e85010a061a740c58cb714aa2f320afc13902bd09d613a827d8856337213ac033187109962a18541086d03fe10780ff04ca33ac019820f03fa09b468b4265841e07f42218cfb1a2e30342c985770d321d6443685e281ff10ac0fe80ff20de04fe24c827081ff07f407f803304d903fe0fe857b0a8203fc5e48447155a33546068699103a1d64428886d0a02323426e84d504d604fa07fc0ff04ea335207fc1fd04fa150434c80ff1966063c28288550ee63acc63f40ff8d3209f42a080ff188e166c7178c2310e6)) (q (ReplayFast.packedGroup 6 0x46fc4ff4039931e03dc5228a3d1736286400e837b022628fc815848b208e240c01c807b24a628ec80187850f021e5c4178c3d03ce4b2a089c98f022313ec51e40c394860e0c39c86d90226030c27e8a3e8187089c00e897b100a20cc3c4861509ce122451d81111206077496580db0d9a042c669809b00ee480c8ba80c282232ab4867823309460442089c227003a0e0c4bd880311161b6427e8a3f091228ec2fc927d1f9a240c2458aad219e08cc088c485130e04749b88723021f05246cb40ff943203fc4ff9063208a0e1c1ea813281ff290c27e85a3147e122451d40f7a08a0ef41ea8a191452468435e852301ee416432e8a3c81ef22a43c4936713fe40ac2459253208e28ec48180db13a2263a06fc2770b350346022936f21b20592067c45f0c8a4cfa064c73f03e9031e6fb84d71bdd02d6141900e81632b0c7ce40af8ade17d2056c6511b9102a654888fc814f052c1e58006814319c4344838b023d005e32383db062e005c778864707b60c4c37e86f501424ed42c486708143191c1ed831700423f6438180df25220f8497c801d02ce07c2043c993131a0de44c44003800612da03cc00307d50136001804c80d3000c0dd406780060702030c0030681017e00187a08093000c3d34047800631f2021c003114500fe00191e2806f000c103402f80061d92013c0030f5500660018864802b03dc226400d8e862512002c5950269000e00a80370a820014006803509b6000c00c802717a6062c02092c10052140c627885500a24902013c0190006001400684db002a15045e98cb91912062c15882790a06333442a83270f261dcc0ab85cc8033000c002800d09b600d40ec80191016062c0c68bc3002a00dc02092c105520ad45da8bbf177202c45eb4003800a00dc0018d0b054200640c68cb68033001400684db006a150494181d88007111c0018cf3002a009c5e58117000a003426d8035006e15041508cb5031a140c4288811084e15f400c8cfa804f000c002800d09b600d42a0818b0a06214440884270afa083c67d400d8006005401b800d14423352006c0370b12011c0028cdd088e2f240a38015001a033c0138cd908ea408c251804105622c04068400d806e00146058ce10c8a062c2a0882910a20034282402781420052006c6950ce100160018005001a0c0c0338c22801b01e4002c003002a00dc0028645001a00fc25d802f004e029402184eb198a078c8604027802a00fc09c922d004d010e00a80370c8a12ec01f80030a8602a4053915d014a13ac64f8c65115e33c2017c22f2181003618184a3060600140068bb1003230d40248523008600ba024c3030932057c1384043945a208c22a400d800630942238302800b000c0028303184a111c0028c31000a2ec40ae8c2b09820034021818f1839010e01b853f0a8222d44058fc3108612a40f0812518323ec419c834d015d00362a084c10a0614fc2a0884b10a2210c40884a70aae109a002c005002a00dc0ea90c5018e021a002c41f002a0754066864f08a1000e01b8541000a003402180690eb2202c0018bcf1a1e018445a85b724e630aa001c04300d21d64405800d002a000c6858bcd00c222d418184d302724834683400380c2012402f8043001a30c42bc800280c3010c00684db00c2050c5e9405f808600340ae80690eb2202c02f857902be109a02fc04318622f4c05a8d128093017c00a4043802a01240218d0b022e073a024c043000a012468291f50605012600a8117001a30343ac886d0b26010c02480ad183a1a8c838827b182902b60ea801480930a8401b4043801a00dc2a1854109b6050c1508cb9031a140c0f280fe801b0034002801519c233746738c0d1036209c021804919b2028605082a918c5010e006800519c200546718043179202d4611805f807e47ca021c00d19ba339c606881b104e0054067800519c2045c9f480431846017c0874043801a339c606881d10a200dc2a084d70a0606341508cb2805f005461380491859000e00a80491396000a006c0370b0e010c00a4005800a005401b80ad097e1314006811103c200bc86186a119c502b600280ad108a3f5406480ad108a3f54089844900d1044e05688451faa30346854111908a3f540028037218603266068ce6815b001429f854127a212a409280ac815f323c60740ad802a099c006c015006e288461140058a8614fc2a084c1015a12a42538005001902b62a18541108a21247ea8811085e10c42a992be805f005465082bf1a0d005600a813f019200bc08980330a8614fc2a084c1015a12a4253800d801a155c50e8430815b044c09f80c9002a130401780330a86150442288491faa2044934842e802b04fc064803704b602bc0888547015a00540898c2b09b6050c687413f806e096c05781110a8e02b400a854308ea111c09f8c2b179e062c4eb413f84b602bc23a81130a8613045b540c9806e096c05781110a8e02b400a802f022600cc6128cf509b6032467c40ad8a1e02b40d34111822204fc12d4111802a057c08940af802a044c08880af02bf136c2698c2c815f00bc05793d51fa6202c6c781128223044429b8523002a044c01780af27aa00747e9880b216a057c26d8c1482bf00bc089801d04b600cc01b86550e3a1c642a1815f16d62dfc311849d16f502be12d8543015e12645b5411184b6) (ReplayFast.packedGroup 6 0x433c4b040cd819a1d446db8b7b14f600743aa8b4f003e0a042fc818b16d503363a8872316fa122c3a3804b003e13f45bb8b7b14f612245b585a312c2121448d823326e2261c066810e8317126400041858e9e00748e2817f83de058469540c79bee031c77a40ef8b122102068c0d101dd02a637b80a9092d034618880d1030905e6025828920c505de96388150efe070c511800f099502c68bb82990161004e12f8013174d034e1c58aa080d7034c035416989ea2b2a0b2c8a722de0b1a0b1cb11166e2c444ab8b6882bf122c033415d865a37a202cc059103d055e34584c882731b4c09c411d8e82047209ec0170cd9049e10f81f282131d042b140d1894a034206bc239051d025e04b812681ab0ec40bf408386ee0f02008d12f079e455c2064009a20204240ff80d701aa00241d691c905260bfc008401f803e0d84831801f06c2020c08ccaa101d103c680f89788107180c00fc01d003e278c03280390106273489788010fca0f3c4da89d901e203ce32e83368107411404190470a22007c4f189df00ca00e44da93730e720f544e4834313b1020e0328039003e02aa03cd0470cdd0196032919d1399019603288f3155a256a032c01f13c626d4114806513c219641fa8603003a14444ef8739079a49dc3ff889513b219bc27c85251db6276c4ee83930a72464c41e844315b1019600f89e3079a00743a691cd11da276429189dd0cba02ca00fd3d3003e01941c2839921b2013e01c816102ad007e9e980650c0601e486c8039136a020c13583c711e6144400e8ed9003e06f4459401fa7a6273436c851113be0074000842b09323b2c4eb857d003e116c0278a0c810701949e9860301e64f4c03c90d9007209ac4e6801d155a3544041876d0ef226d41e58ec905620a9c6ce88671d1d01e6889806527a60e4c479806513c24f4c4e6851113be0d8400e90d9007218bc3fe901f10021f944da83cb13b203c432d84f90666276c17c8c9b223222ac4d44065a1b2411c08c89c900ca0f1c10a406580724dcc4798119139226d40b080f102ba001c1e589cd22a626a406c8119139226d401c816101e2001c1e589cd22a626a41d2899b0cd619a428889df078e34444ee819b08120e244df806500f204f40b481770832276a0aec11907b6272208cc3c702ba133c4ee8039208e4dcc4da89d9007200740bc88852706058403f89bf063e04643ce89cc82bb411c479803903321d0c28889df003a26d44ec816101e20f14003870323423c542a689cd13ae08243a0927711c62014293883313ba131c366401f81b608a400e9003003e1e1c4f1880321b20fe41e5803882af03c40834147803a3b5a099c4db020d03ae2bc813281d327cc07480ea8287264c1bb8a36827f469c54d40dd81ba058209cc29f076904d686c860881ff191428c40e380720584078800680d701ac25e40d3a696034a068c6070c0a4d2a05dd0d90071013631c8033081e0c94446812907a63f6c42b80ff1c4a202c0df87370306048c026883881671cec2408ac0811f062c6fd4089803a3ba2011c089016500062158451000237cc779803501c6008c7858f070af216249468ed102664aec72440238caa00046f98023209e023c6ab80bb05063c1c06f8e48817700046f986551da21a741958a70811f000452a80ba804700046f984dd1de600d4228803b1e0e1a640ec80ff101a3b04437808f04be39240148e2e8003467c2288f07168a3b4401190c504d60a1472480d11de649844368fc3026a0004472833906763ecc7604135968a3b4401190c5050a392478380d11de649844398813052240dc78440d1804643141428e4904d62d1476881db088a3b040688efd06760d3a011cb451da204d47838f0b063e3b04011904f050a39241488f0906523b8c1538e950b8208e413586990aea11147178efd244e21b431a8410826b3c1c785869906c229c2068c1390c8a0342021c5910085008e76886551de615e40478df322422ab40ea8da30066109c406886f00461754724408f9da2195404740bb8d6202ea099d0c722d60762092cf170d323c6a08fc66f26ae01fa08ec73f0e762eaa08bcb1509f22c62089c07517b50446046848e820f00746f540ff8c720c944d240f78de61bec03e40c3894a090a04fc07b043e200440287970f1200dc0838c3c80cf12943184039807207244c7806721f2290404f8903007208d434a88df01fd019e033809f0881019e00e8a2f013e211c01c873f131e0e0c1ff8803111620144198903091228ec06d84e71182230c52081dd022217e431290e924fa4b2c0fa85bf0b4e16a421692030136464c40d8fd5144a209c2b086bf00cd027e4c784a5148200e434a90cf22261d5452280c3145d00e62888a43131e290401c8a2f013e0dfc823890300f603dc088c90314821d0400e8a3b03ba334a04fca43208e27fc5208a43007228bc3a0898f1182230c00e890302220d841c5854b144a2004402880302de1fac419888b013e462c1a48345147e166433e84891476077493e86cd2596189466985bf0fde15d40fc409f9486263c5208039145e007408883610a96201441988010f2e27fc1c58a2502de2864481822707ca230446182fd147a2e6c27d8191147e01dc2448a3b01b649f436692cb006e027c10240f7891203da088ca43131e1d348c080f7822228fa01cc2350072)))) (q (q (q (ReplayFast.packedGroup 6 0x14dc03e872f0e0619a433590d9161a03b499f80ad0a26162c09c40bb8012059c05d83cb0a6e007c27d807d0e5e1c0c33490d901da2d4405684f30b1608420b3c703208901f638186f301f601f43a1840680fb1bcc3a1870302ce19ac03e4167a1b203b203ed3b500fa148414f8dc082b70efc1e58377131505264b981ce810700d40b3406780ce020a002c277000901a62bd806882071384081409782f60522018c031012d0346068815a80af015c0e541579d620d62048ce27012237e2046c08d083608f40ab4091812200020c2c2b1030a010415490d903c606c20c2d0d927b20ac40c2418d85e637e2041c18d010501ae0c6806a83eb06349a541f3831a22ca054c18d015107c60c682ac83df06344ae41ed831a29420f4c18d1605079e0c6937283cb063448841e3831a30fa0f0c18d11d1077e0c6891283bb063448f41db831a24ba0ecc18d1249075e0c688fa83ab06344b441d3831a24da0e7c18d1309072e0c68952839306344b541c7831a25920e0c14b14990636215818c82bf057c00441bf89fe007a0a9c03502a61e3c40892f308523c5a0dec42b000e39147748ec91dba136c01a80ea8377103c3d790a4836700746a941ad8a5607420d5c16f0cfa006431e8348834f186c94e41a580663ea20cbc3c70571064e8ad81c680270a0c009419189b2141a058c23d047e0964058418d955a128c228418b87c61bfc003418581da038a0bfc01d02db218400f416b9ce609a20b3c3210695057e5cd801e818314a406041438bf217ec56b413b85d20e02098c01f029600e2097cf5d1daa18747af40cf8d0e033a090c01d16aa2b3c5b88b8f044e0c1a047c08f1abd047e0988e628223011473e40f19f8a4ba2034c32500d1028e9c480a3126503862ea8a8881af059c00440c3852e3d4a05cc13d277219b2043c62b010e0df40a140858cda168442789b080f317e403c4083913e000203cc73d0c4d01865498e7480b706cc233403f8db2047a004c0e100c2016c0418acb001205644a84009810603845a78079045201841b0801d07f22014419800916fa00fc515866f072600741e38f1b159601e402d826b04b214cc00f81111ca62dac27e8f030fde4b2c5bb8f9716f63bec6148066807f00240418acb00f2016c86c803f164a14cc05c80db16d500fe004806101c24cc2004c00900c20d840708b4f003a01e411483f91616016c1c5801f164a05bc01f90d907b600e47b68b3c807f020c565806100b62dfc0ac806100b60e2c592801f06c203845a7801d00f208a41fc87fd0fe220043f5808315962c2c59e82fb232e4d549cf8b791766091404281111d7d0026030836101c22d3c00e807904520fe43fe87f1100a1e240418acb16160f1c02d88db11ba3bac06b8b2501e2030c7748b7b01c615d43a086170c3643640ac8b7f167a1af42ee82fb007e0ea433f800881e3016c03080d701c20e4a06bc38b01e24364071408380f203845a7806106c20f1c04180d707b206a40908a53076e0a3488791a716f50486070808321b2098c00e83c701ae0f64775805b01e23ba42ba806107162c9434a8b4f00f208a4585836116fe479440288010fd603641f2826b05f2007c802816f23164e7c1a48ee5006e093433e812f23dd03c600e8a2b0cde3bb206bc0e1169e01e41148b0b00c20d8404190d916fe47943fe87f110021fac3f28263167a035c17c900b16f202145158330810b2cf4585806106c2016c1c58b2506220c4c9c38021027615b40428b77089e119a06bc0e1169e01e41148b0b00c20d8404190d916fe47943fe87f110021fac13183c700b609ac46d88dd003a035c34a838b003e2c940b782fb06923b149aa8ec30b2219f42e0857522f5035e04190d916fe1af40708b4f00f208a4585806106c247943fe901f04c6036446e801d16fa28ac337836707fa01545928301003e13f45bb9119048a0b2481082c511d617f406b408380f2036404180b980c20d840708b4f003a01e41148b0b00720f2c1fc88050f460f9446d88dd003e07bc0b080e301560f6c59e8199006e072c0b6816b016e02e43ab880b084610ac6f7408380c20d840708b4f003a01e41148b0b00720f2c1fc880501b20f941e3805b04d6236c46e86950716007c0f78161164a37ec6fc816f006e020c0cc8197032a01dc03987570ebe21b43e085b5052a469a03cc05b12c201e486c803900c22ab40d6801d01c22d3c1b0801f094a2dec2a588010fca19542f98b0a80f3018402d8aad00f206b2070d19d00c2016c1c6803927a602aa030d063003e2d3c11383e500b600742888b7b0e8203c4592836b02de0ffc40088050ffa1fac80f80e1208e1d348c0846120ba25845bb91c32316091417c8121159617ec06c904100c200da090cac3047e3702070d01f106605bc02d851116f609ac5be845d09fa19e41b991bb09122dac2fc80190d6e038409087ef25962582070c2f9003a038489d8c5100c30a34030819307762cf2078c22700b600745508b7d08ba0e0c5838489034a226c3fe8b6b01e22b2a087c23520290336246900280b7043c0668a7b0096007c0c29047169e25841bf805b09160d4c0af405b803a0004250849900b62dea0afc01d02fd043e0668a7b003e01ec8238960819b0334087801d09420002087c15f019b033453d8b7d003e2dec27e8b77021e12245b5410f8b46) (ReplayFast.packedGroup 6 0x4a46d580231db64294405882b008e358415380231b564294405840f1d36044c16a404d80523c642158efb00260a6c76d82b1056609fc6d580231ac242940d7880b054e0aec4158ab4808f004c0d782a705764ba474d8c5700d23a32020c81f00b2057402a403782fa0d5a016c01d001207ac016842b018d00b60f582b1005a288401b9045055211442a38545093214442c4804103d647ac0628047258201341c980ad26de30dc05e864502890136288838b061a4f82023cfbd056e4c844f889b10302029201bd0450b122d142ea8fbd0faa031499089b122b61dec0ab402d801210ac0f5801d1415008e0118d5f0baa39440118d5f085600b40f58da91df200cc5a28ed9019e10ac77c802d098227ac7874023805a011c861802d008e16240118f17006e482c3518ed8808f049401140378052394401681eb1b523c5c77c8f73006e4c9a011c02d004638ac76240238046011c78d40239e2e10ac77c804d1db2281c72892eb101a21bc13f91ff1dfe01bc01681eb1b5200ac8b6858f0b2215642da880b024620ac0228c8b13d63c3c1aa80af0202008c1538eeb00be3b1409b8fc12521017e18d8b11023e28e41cf8afd0e82017a011c02d0b1207ac6d480451d320264149906905760e6c134816b252211d4011404d88563be401681eb1b5200ac0228f17009a3c6c86292c104d63ea4728404d88563c5c77c92eb101a21bc1278e5100263b14023c6391e2e10ac77c92eb101a21bc12788111106202c4158f73005a07ac6d4802b09b2198c32f83231dd60a9c74c82d501320404026807b008d01368b685b50ab21ce43e38292805b3c5c05f842b1ee603ac77c840f01fa37ec6af802d258e202c7e180750d4a013476280131ca200a411b80511f52323c94f803723a60ce406c8da9030e041415480490eae027474c404d885603ac77c8dfb1abe01d478d8c8b009a020c6d482b11dd501d62158f7301d63be46fd92c710161d6405f840f01fa357c016808104d600a403a80ef002636a40578ec5047604a43ab8bdb01363a647808c3b019502062158f7301d63be46fd92c7102a1dcc6af808127ba3942040c0fd08563dcc0758ef91bf64b1c40a877f0ee6202c4158d5f005a0a0c9618da9011e48dc04081031dfe002c78980b514460aec77582a70e063a6484d84e90fb63f4478040bf88563be407e8dfb0216004c1418ec5017e36a407782b11e36020c77540bf81d6357c2158f731df237ec96388150efe02fc04c8e99054e03040e18eea809b020c02640bf9bf603ac6af802d017d042e2158f7301d63be46af8e5100524c9a082c12b02523c3c8028ec4811f03ac04740fd81d637ec6af8ed90312007a075c42b1bf63be426d8dfb006a012c5a28ed9050a3944067c0eb1e2d032e04d8f0108663bfa01bc59501ea03f4080802b00a208dc6458f731df2103c8b68899253a283439e880b1f86323c129816f20c2222444787eb006e0dcc0968d18818b039c0c980ad26dd016e9b2915b00b5030e0998056816f282c004409780fa025a035c2f71ff1019603e905a80af10ac00e8eca808f1a648329281032100f63a088e2805f01f4358400380062d4400f802789f60022001c01f001200bc004803d000606040e5801d045e007c11280270e9a464c1a986e711da10b424586510e5a0e2c02b93bf20ce2d346108b548007011c03280030189018627f80088007000c55e8489169a011c117906703e2436400e874d0d0e11844768cef00d6033c08280bd026a162c21693910bfe04541ec883514a61f3c8b14047804e00f4004400380061d34013cb57037e0022001c1670746000c5aa826b163e235446b81cb003a01840618b5309122d340f880db0d9a20d4013803900ca089402380cd021606840cf802b00e649e2013c1cb01b60fa446a88d7003a049c0cd80cd0216009c023802b016e05d409c40c3818623b401c40c3803e00240dc84ff02f50186229817301862d4c0308009007200f405540c382ce05cc01c8127163e002406180cb0305030e01c80090336049c1d18b5906d2030a0c1cb3127062bf20b9c4890396019411283a30372000c5aa8b1f11aa235c00e8b4d03e2036c066810b00ee01cc04d88ed16a6031467780cf085a4b2c93c8835033e011a017c4ff16ad000e3c3878102ce2c7c1f481cb16aa060c86c806516b208940b781730d7612245a680db0bf200bc00181a316ae2cc40ac91b682e7060c5aa8781105e072c5a98cd108a61b340b9418380120aec00f8b550f0220bc3c287eb02ce09ac58f84e7039612245a692cb0fde46ec0bdc03d16ad05ce2448b4c82cf002400f84ff16ae0e3c8db4165833a373406c8164806305340c1814b006200ba0b2c199032a059209cc1730a3d030e35d841d15f9025e1e387b6807b007c1828511027200e457e815102ce122434381610e9a025c9738581042e0864355807d0c122a8c067818b0c263d4c01e81b4812f12240f88b55169a1a1c0b081cb0072088400e874d085a3084355805700fa1824069818b0a7a025c061900682cf12240f8801d0a8e000209cc3c7007204e457e8151003a221a09cc5270a562d4c5ac807d099d030e4a38fb10185003603e800c815b01f41e3913c80fb10ac86c816100fa02b400440bb871a012a056c01d018d01f603e90d90e06038a03ec01f0e06411400484fb0176)) (q (ReplayFast.packedGroup 6 0x9c586403582c21a540af803e803708d43aa90152342243c05d925300120e2411a800d233a14f400d80e311ce06d493585e50459006e29e801f071a00741ea904f141623d4551936f1bea1134258801a806733bc31940218bf229e2006c21d004200bc00684090066180c0834033a1b2057a006c021001a1c0c017853721b2057c01c8009009e079c01b807f0c062c441eb80348043003401e8009003a00843818a0a804300840c2800d003e002486c803906c200ec24c85370a8e148c12388df032e00cc001828d02b2029c026813f01b100f601d800d0042151c22e8c2911be0e4a010c42b001a14dc3a3806500fa33bc0aa89bb001100360068747015a0f1c3844017805a0ae2006c3c7012e46840068a0f012e4684006803b0e8e126410e83930a9a082c00b87050d9613bc22e4017951a1bd400b911906be31bc3978587007a118c2f2846700b60b64010806c807b03fc06b400d801a1d1c01e90d9009e043c4d8403d8e8e4c9401e835b002e133c32891cf1f4e117201ed0970b12425c344868d0ce100ee3a390d920562b6c68f85510a46082401d803d00fa161c38186710c8e420c019403da1b2058468f852315b640ac01283c700720074001800902be007c026803d015a1c1c019404d803a074c0e383770f3900f600083bd0a4634ac080818f03a2455c0f4403b804a114201ac65b063e2e2c4428b408067002400f8039029a007400180ed09fe017c0ea8b49007900960198035004a0a8403b8089007647cc9d7810721b204c201ac03513d600ce00e802523da09ac95d83c700ee02141508057005a008c75c8d9d1c863b5c7698033034e13040008e1d088e3b3201ac08916220f1c01282a100ee015c3c591ed04d64aec042802d0b12041c061807110162034415884310de022c09480e5099613f48fc804d006a3b4c3228670809b1e2c6da8e611ec63d646f281c326324ebc09787031e7d00d601a878b005a013472f8db319ca01541538e9e81173c8472a8f1f1d7216541064089804a0a8403b8057257600b434a801d010f00a476b8e43034a3672042c08500ee00b40128589054210ac01d83c70c8e4aec7d98933020e030c1cd82550112021c82e808d0462412c1ec808a811b009404382a123da417434a83c700ee02147d98071101a21bc7d8826b1266015c2c482a7061e16348388146810b00942c480850c8e02848f6408b813602a40a58092810b009415080e1004a0a842c485d522b6213a03bc08500ee1a54043c0250b1246a203bc02d004a1624150803b078e02148f692bb011602240469389162201dc4d8813d21b20ae49378087061206f40ad8a66811b023401282a11541023601282a101d202262c48b85017229640514085804a00ec8f58179050a0094042807d0c05021601285890542021454480e880ef023c05889b080e3015c3c58107018642fa01bc1070d3a01fa012c179006e009421585d500962d1411f86b100e2023422e4071818e02da01bc037054e2d142044037854e0094215804b168a1ac43b080c7016226c40db8008804b1754715842b00762d144f5894d0d62037401b89b1004a0022026c61d009901566d98177011101360758a46800b0a0c0028dca808f02fc86c8b93003e011c86c84fd170d011e02680bf233a007486c8489008e01544ea81d713f227a4060874118c2334c216836d23262712023c489003a436402680bf00ee032c03881cf008e02d45d08c6119a610b41b59193165d01de8ce800280e3122486c804d0392436405f80cb003a0e0c0578cd316e9013605f919d003a43640dc8071078e008c5c98003003e072402680ef044e0e0c03d8a2700ee2dd405788010ffa036c0fb8b6500021fac80f80c90b5224d489d84fd170e1fbc61491bb165501c603880bf233a43645c98003003e0724026838301de2dd48eb81f681df12243e540bfa33a43641a98499017e10ac0388003003e07240268b7500f62a14069844d12de10b40fb40bf86a61264245919d003a436400181c9017e2dd46698361154225ba075c5591d0903961e380c3020e015c3c58b2280db144403640d98a220482067c5111501032e288811c818f144407240c58a22045a060c51103e502f628880bc8153144405440bf8a220da205ac511029102be2888d66814b14440f7409d8a2207b204dc51103c902562889390812714440f0408f8a221bc2041c5110c2502062888b1880eb144457040698a222b3a02fc511171d01662888b0e80ab14444fb404d8a222e42023c5111755010e0b090d90cde1a9c354922d168a4dbc02180e72186105a021c04513d625f2007c42b00160cb41de829b1bf201040098dcb0b2a00a454f818d22da37ba005c42b008e010c14d80411dda0f1c00982f91ca600b40118f1900fe3bec01a85950af236ac85281c31d023ea4405880f06ba185c7e18a330016003c049809b012a4b5474d88e51e060b1c2eb85b90f9235240a9404380860f1c011404380860be415383bd08563bec78c857900fe00b474d85c11df600d46d5804d01323a4c523835d0d7a07148e58fbb20b1010e1538e9b047210ac77d8f190af201fc01a8055078e008c2e0802d1b56013404c8e93148e0c041ae87390c2e06ec0e28042809b3bec01a8dab0f7a0544870404788563bec78c857900fe00d4014804d0082015415882b3063a) (ReplayFast.packedGroup 5 0xf1c008403b819e231c11390df0a9229cc245803b14f1004600e80cf03be231c00c8003003e089c86f87fd203e410401185c104720a3440287a3009617ec004815f0a56004402781ad11c229fc01e8a6d1a5638ac7a9401b803e018454140198032466c00d40198006006456888f9003d00ee026897e8033007c0ec806900560ddc6c288010fca2b2c27d814f007602b400c8adf079a03ca00cc05514ae034c3a681d900d200ac1bb8d851006222c402883310021fac3fe8acb029e0bb401d80ad0e820f948db848919de02f432a8573012a03ec35b8053119a232c5578ad70286189496586cd035600642cb8ff280a700ac1e6921b000e148c8e68160807707640068acb077a01a43a082ed24ee1ffc44a8ad300760f64559802b0d7a197482c8523239900ee006805514ae2b2c569803b00d20bb406983bd154e00ac1b1874124ee20043f28169066d012602680528037007c55980570036003457281db044a015452b919d1422418c0158199070e2abc17d804901b640ac24c8ad680af2acc02c801b00ea1cdc02b405980362b4439c8ab300af015452b919d20c600ac1c3836703ba2814112834315950156135805514ae006c568801f00d2076427e85a3159a122456440558096007c00e805500d2000c0ec822914ae042403d88050f12033452b81d900f6000c00e837f001a0f94569803915920f3c24c84890366019c56682b102e2348c07c809e80ab01a400181d90452295c00e801f021201ec4028789019a2b2424c848906a62b3427e8ad080a717e47e6405189863b6a027d12f100a1fec3d183cf0a561aec05981cd09a2143201dc65d005500de1e6802a806b006c006825680570024006803700562bf400d8b11006a2c4a01bc02b233a2bf2015c02b007200dc00680aa806f00345898059006e007c004804f1612122427d8b0c805700ac24c8353162212240e983f500760bb405284f9010100ee015849906a62c44244803b018900ae0238b0900aa2c4439d80510372074c11480db00b200dc17685f9116249dc09d880510061e24419888b019a43a496580790056014c4108af30b261dd43ac930680ab0d4c2458b0900b2013e34a83f5009e0d8408c40519612011c1de83f5001a147411780630d2a1d341a9848b00a20d84027805880a306a48b4905d12ee4ecc8d784cd01064ed427b81f501a9013e0e982ed0e76361493e8cd3119e234400f807b009b036c2fc874105da08a41f288050ffa200c3c4883311160334238862500e6164c2ef85dd22f616cc35c886d00321d6433d8434807f0094145403d914e014404c802b02c900ee000803783a6123400f8b090912))) (q (q (ReplayFast.packedGroup 4 0x1e42013c42b016d000600080231bba0244695806b1afd00863018020802300fc0084021803a009c015803102c201148f990d91da619bc0288020806300ac013801b020d009e215839307320094507823d004e47cc9168da11f4e1a443194027801a00ac1cc8a0f005a009421583c7004619bc475800b000a00d40dc800b11d62a7c135802700622c846ae8fa91a6d00160128d2b1bf235fc6f78005214900d64f68659136e196c0e040318d3220644db40279aaa391c77b80df1bdd00860168025078e10ac6b68ecb089a021c0378021002e046c7648111053a058a010c02d054e252402e904a803f0aec0684019859a006200dc009029e007a008c0290007000c8ce80348007007c0678003044e006c00e81df0022008401390df1006222c00e8695019e0d4c46288c7091612640248a78804f000c01b8021808e00460068a85003e0044010848b013a46b421c802714f90086001801f044e00740ef803d0072231c46280cf21be20143d188010fca1ff400883e50042404c01d807301ea00c40e688e114fe29b414b8f5300560dd417c832e8077000c00f8227003a077c06790df100a1e243a0810d03fe157c47140218006007c00d801d03be00f401c874d0d2a148c41b88c5019e1264010803a807b003421f4011801a10fc0068a850072) (ReplayFast.packedGroup 3 0x35fc0038d2b1bf2372c153929f01e23772004c005004a413c00480110899002600283c7005600241ef874900060e5400b870900520d341a8801901ee0102004c3c70056413c011866f11d6002c54580290026282c0044011871a0e2400186290051002601683c700462a7c02082f10a36002c21382a7101620ac97488ef1bb90016010842b000a01140048011005e1ac485691f309062a8c0a080250c650026002842b0042010c9168025229a1d3400a8032800b0074002802502d9001600e842b005600841e38025005a009c354807d26de1134228864501ce11ec01880290006008c00492291ee6006c00240318506)) (q (ReplayFast.packedGroup 2 0x940bf8005233a00740029045000a000c1c68387078e008c015800707aa0f7c20084030cde23ac0058025005a0a9c14180351afe37e46e58ddd000208dc2ca85c1003e37a431c81bb08560bc2001c0070006012c01492332571001e00e800d001200141e3838d00560a0c0168025004619bc005800f006a) (ReplayFast.packedGroup 0 0x24674002400182c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27599 : (runProg 6 (evenMask 217) (s27599,get4 s27599 0) p27599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h106 h108 h112 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z734 15),Z5072,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1644,(R Z6090 u116 116),Z1644,Z1644⟩,⟨(R u127 Z2834 127),Z7107,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z165 u36 36),Z3817,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z994 u18 18),(R (R Z5282 u38 38) u102 102),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2015,(R Z6375 u88 88),Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z7387,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z366,Z4757,Z366,Z366⟩,⟨Z1242,(R Z5536 u90 90),Z1242,Z1242⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6618 u116 116),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3220,(R Z7544 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),Z4901,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R (R Z5802 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2572 113),Z6889,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R Z7756 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z5114 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6130,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2878,Z7136,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),(R Z5430 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6423,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3089,(R Z7441 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R Z404 u88 88),Z4801,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1294,Z5605,Z1294,Z1294⟩,⟨(R Z2347 u111 111),Z6715,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3248 127),Z7576,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4952 u76 76) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1455,Z5837,Z1455,Z1455⟩,⟨(R u113 Z2634 113),(R Z6949 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3696,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z5162 u38 38) u102 102),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z1817,Z6246,Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z7307 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4153 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1136,Z5458,Z1136,Z1136⟩,⟨(R u44 Z2138 44),Z6494,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3139 63),(R Z7494 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4829 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z5678 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6773,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z7642,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z685,(R Z4988 u76 76),Z685,Z685⟩,⟨Z1503,Z5978,Z1503,Z1503⟩,⟨(R u49 Z2707 49),Z6999,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R (R Z5226 u38 38) u90 90) u102 102),Z961,Z961⟩,⟨Z1913,Z6310,Z1913,Z1913⟩,⟨Z2987,Z7341,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4600 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1190,Z5506,Z1190,Z1190⟩,⟨Z2154,Z6547,Z2154,Z2154⟩,⟨Z3195,(R Z7514 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z4869 u38 38) u102 102) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1394,(R Z5737 u106 106),Z1394,Z1394⟩,⟨(R u49 Z2524 49),(R Z6805 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,Z7684,Z3322,Z3322⟩⟩,⟨⟨Z712,(R (R (R Z5027 u38 38) u76 76) u102 102),Z712,Z712⟩,⟨(R u86 Z1546 86),Z6038,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2775 u22 22),Z7075,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z742 79),Z5091,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1655,Z6098,Z1655,Z1655⟩,⟨(R u127 Z2846 127),Z7114,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3828,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u82 Z1010 82),(R Z5295 u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2028 u111 111),(R (R Z6391 u88 88) u116 116),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z3051 127),(R Z7396 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z376,Z4766,Z376,Z376⟩,⟨Z1273,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1273,Z1273⟩,⟨Z2295,(R Z6642 u116 116),Z2295,Z2295⟩,⟨Z3227,(R Z7550 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z579,(R (R Z4907 u76 76) u90 90),Z579,Z579⟩,⟨Z1427,(R (R Z5808 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6900,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3397,(R Z7767 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨(R u15 Z766 15),(R (R Z5129 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1737 u38 38),Z6143,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2888,Z7157,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5436 u106 106),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2105,Z6446,Z2105,Z2105⟩,⟨Z3110,Z7451,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),Z4807,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R (R Z5623 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2358,Z6732,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z7604,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1469,Z5860,Z1469,Z1469⟩,⟨Z2658,(R Z6957 u88 88),Z2658,Z2658⟩,Z3462⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3703,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z924,(R Z5175 u106 106),Z924,Z924⟩,⟨(R u100 Z1857 100),Z6262,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2952 113),(R Z7313 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4364,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1154,(R (R Z5473 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2142,Z6510,Z2142,Z2142⟩,⟨(R u127 Z3153 127),(R Z7501 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,Z4838,Z460,Z460⟩,⟨Z1364,Z5700,Z1364,Z1364⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6778,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u127 Z3294 127),Z7650,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,(R (R (R Z4993 u38 38) u76 76) u102 102),Z691,Z691⟩,⟨Z1510,Z5991,Z1510,Z1510⟩,⟨(R u113 Z2731 113),(R Z7035 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z969 u81 81),(R (R Z5238 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1922 u102 102),Z6326,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2992,Z7352,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),(R Z4736 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1200,(R Z5510 u90 90),Z1200,Z1200⟩,⟨(R u44 Z2191 44),Z6562,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3199,(R (R Z7519 u88 88) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z512,(R (R Z4874 u38 38) u102 102),Z512,Z512⟩,⟨Z1399,Z5752,Z1399,Z1399⟩,⟨(R u113 Z2530 113),Z6822,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z7696,Z3351,Z3351⟩⟩,⟨⟨Z717,(R Z5035 u76 76),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7082 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z5101,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6110,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2852 127),Z7118,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3832,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1045 u22 22),Z5311,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6399 u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3062 127),(R Z7400 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z380,Z4773,Z380,Z380⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2327,Z6670,Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R Z7556 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z586,(R Z4918 u76 76),Z586,Z586⟩,⟨(R Z1442 u90 90),(R (R Z5815 u38 38) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2596 49),(R Z6929 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R Z7831 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R Z5141 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R Z6159 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7170 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5443,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2121,Z6454,Z2121,Z2121⟩,⟨(R (R Z3121 u108 108) u116 116),Z7472,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4813 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1310 u18 18),(R (R Z5654 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2371 u48 48),(R Z6745 u116 116),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3259 127),(R Z7631 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4966 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5959,Z1490,Z1490⟩,⟨(R Z2670 u36 36),Z6975,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z939,(R Z5208 u90 90),Z939,Z939⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6286,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u113 Z2958 113),(R Z7318 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4387 u38 38) u90 90) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5479 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6530,Z2146,Z2146⟩,⟨(R u127 Z3164 127),(R Z7505 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z478,Z4847,Z478,Z478⟩,⟨Z1376,(R (R Z5719 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6794 u88 88),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7671,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z696,(R Z5009 u76 76),Z696,Z696⟩,⟨Z1519,Z6015,Z1519,Z1519⟩,⟨(R u113 Z2739 113),Z7058,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨Z977,(R Z5261 u106 106),Z977,Z977⟩,⟨Z2002,Z6347,Z2002,Z2002⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7359 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z349,(R Z4740 u76 76),Z349,Z349⟩,⟨(R Z1204 u22 22),(R Z5520 u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6571,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3208,(R Z7523 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),(R Z4886 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,(R (R Z5793 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6845 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3357,(R Z7720 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z721,(R Z5044 u76 76),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6062,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2794 86),(R Z7087 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6119,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2870,Z7127,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R Z5420 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6407,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u44 Z3085 44),(R Z7409 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z394,Z4782,Z394,Z394⟩,⟨(R Z1287 u81 81),(R Z5574 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2342 u111 111),(R Z6706 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3239 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4926 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5823,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2609 49),(R Z6943 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R Z7841 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5147,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1796 100),Z6167,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2921 49),Z7297,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,⟨(R (R u86 Z1126 86) u88 88),Z5452,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2130 u106 106),(R Z6483 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3125 63),(R Z7489 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4819 u90 90) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5662,Z1341,Z1341⟩,⟨(R u112 Z2378 112),Z6767,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3266 63),Z7637,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R (R Z4976 u76 76) u90 90),Z671,Z671⟩,⟨Z1497,Z5971,Z1497,Z1497⟩,⟨Z2700,(R Z6989 u116 116),Z2700,Z2700⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3742,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z948,Z5219,Z948,Z948⟩,⟨(R Z1894 u38 38),(R Z6294 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2978,Z7331,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z4548,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5491 u106 106),Z1181,Z1181⟩,⟨(R u44 Z2150 44),Z6539,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3177,(R Z7510 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z484,Z4856,Z484,Z484⟩,⟨Z1389,(R (R Z5724 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2514 49),(R Z6800 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7676,Z3318,Z3318⟩⟩,⟨⟨Z706,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z706,Z706⟩,⟨(R u86 Z1534 86),Z6026,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2750,Z7066,Z2750,Z2750⟩,Z3551⟩⟩,⟨⟨⟨Z153,Z3811,Z153,Z153⟩,⟨Z987,(R (R Z5277 u38 38) u102 102),Z987,Z987⟩,⟨Z2007,(R Z6355 u88 88),Z2007,Z2007⟩,⟨(R u63 Z3025 63),(R Z7380 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z357,(R Z4749 u76 76),Z357,Z357⟩,⟨Z1235,(R Z5529 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2245 44),(R Z6591 u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3214,(R Z7529 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4892,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2544 49),(R Z6881 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7746,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),(R Z5056 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1627,Z6075,Z1627,Z1627⟩,⟨(R u63 Z2814 63),(R (R Z7092 u88 88) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z5088 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1645,(R Z6091 u116 116),Z1645,Z1645⟩,⟨(R u127 Z2837 127),Z7108,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z166 u36 36),Z3823,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z998 82),(R (R Z5283 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2024 u111 111),(R Z6378 u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3045 127),(R Z7392 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z369,(R (R Z4759 u38 38) u102 102),Z369,Z369⟩,⟨Z1257,(R Z5539 u90 90),Z1257,Z1257⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6619 u116 116),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3222,(R Z7545 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z567,Z4902,Z567,Z567⟩,⟨Z1413,(R (R Z5804 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2573 113),Z6890,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,Z7758,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z5116,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6131,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2881,Z7144,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z5431,Z1063,Z1063⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6438 u116 116),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R u44 Z3091 44),Z7445,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z405 u88 88),Z4802,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1295,Z5606,Z1295,Z1295⟩,⟨Z2348,(R Z6717 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7577,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4953 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,(R Z5840 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z6952 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5163 u38 38) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u100 Z1845 100),Z6250,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2943 113),(R Z7308 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4155 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1142,Z5461,Z1142,Z1142⟩,⟨(R u44 Z2139 44),Z6495,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3140 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4831 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z5679 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6775,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7646,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R Z4989 u76 76),Z688,Z688⟩,⟨Z1504,Z5983,Z1504,Z1504⟩,⟨(R u49 Z2713 49),(R Z7019 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z964 u81 81),(R Z5232 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1918 u102 102),Z6311,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2989,Z7342,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4616 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1191,Z5507,Z1191,Z1191⟩,⟨Z2155,Z6555,Z2155,Z2155⟩,⟨Z3196,(R Z7515 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4870 u38 38) u102 102),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1395,Z5740,Z1395,Z1395⟩,⟨(R u113 Z2525 113),(R Z6815 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z7685 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z714,(R (R (R Z5028 u38 38) u76 76) u102 102),Z714,Z714⟩,⟨(R Z1549 u90 90),Z6042,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7079 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R Z5095 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z6099,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2847 127),(R Z7115 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z177 100),Z3829,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5296 u106 106),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2030,(R Z6393 u88 88),Z2030,Z2030⟩,⟨(R u127 Z3056 127),Z7397,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z377,Z4767,Z377,Z377⟩,⟨Z1274,(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),Z1274,Z1274⟩,⟨Z2300,(R Z6643 u116 116),Z2300,Z2300⟩,⟨Z3228,(R Z7551 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u44 Z580 44),(R Z4909 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1429,(R (R Z5809 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6918 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3399,Z7801,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z5135,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6147,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2899,Z7159,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5440,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2107,Z6447,Z2107,Z2107⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7465 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4810,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,(R (R Z5624 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2367,(R Z6734 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z7615 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4963 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,Z5872,Z1470,Z1470⟩,⟨Z2665,(R Z6958 u88 88),Z2665,Z2665⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨Z934,(R Z5176 u106 106),Z934,Z934⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6278,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u113 Z2953 113),(R Z7314 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4365,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1167,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1167,Z1167⟩,⟨Z2143,(R Z6522 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3154 127),(R Z7502 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z471,(R (R Z4840 u38 38) u102 102),Z471,Z471⟩,⟨Z1366,Z5707,Z1366,Z1366⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6779 u88 88),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u127 Z3295 127),Z7651,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z692,(R Z4999 u76 76),Z692,Z692⟩,⟨Z1512,Z5995,Z1512,Z1512⟩,⟨(R u113 Z2732 113),(R Z7054 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z5245,Z970,Z970⟩,⟨Z1923,(R Z6338 u116 116),Z1923,Z1923⟩,⟨Z3002,Z7354,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4737 u76 76) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1201,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1201,Z1201⟩,⟨Z2230,Z6563,Z2230,Z2230⟩,⟨Z3200,(R Z7520 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4875 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1400,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z6826 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z7709 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z718,(R (R Z5039 u76 76) u106 106),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6055,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2783 86),(R Z7083 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z5102 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6114 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2855,Z7119,Z2855,Z2855⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨(R Z1046 u22 22),Z5312,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6402,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3063 127),(R Z7401 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z383,(R (R Z4775 u38 38) u102 102),Z383,Z383⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5558 u38 38) u90 90) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2328,(R Z6691 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R Z7562 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R Z4919 u76 76),Z618,Z618⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5816 u38 38) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2597 49),Z6930,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7832,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z5142,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1788 u36 36),Z6162,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7171 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5445 u38 38) u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2122,Z6455,Z2122,Z2122⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7476 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4814 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,(R Z5656 u106 106),Z1311,Z1311⟩,⟨(R Z2373 u38 38),Z6747,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3261 127),Z7632,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4968 u76 76) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,Z5966,Z1494,Z1494⟩,⟨(R Z2671 u36 36),(R Z6979 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z940,Z5209,Z940,Z940⟩,⟨Z1871,Z6290,Z1871,Z1871⟩,⟨Z2961,(R Z7319 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z300,(R Z4419 u90 90),Z300,Z300⟩,⟨(R Z1177 u88 88),(R (R Z5480 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2147 44),Z6534,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3165 127),(R Z7506 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z481,(R (R Z4850 u38 38) u102 102),Z481,Z481⟩,⟨Z1381,(R (R Z5720 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u49 Z2509 49),(R Z6795 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z7672,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,(R Z5010 u76 76),Z697,Z697⟩,⟨(R Z1525 u22 22),(R Z6019 u116 116),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2743 113),Z7060,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3546⟩⟩,⟨⟨⟨Z146,Z3799,Z146,Z146⟩,⟨Z978,Z5265,Z978,Z978⟩,⟨Z2003,(R Z6350 u88 88),Z2003,Z2003⟩,⟨(R (R Z3016 u90 90) u106 106),Z7360,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z353,(R (R (R Z4742 u38 38) u76 76) u102 102),Z353,Z353⟩,⟨(R Z1205 u22 22),(R Z5521 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6575,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3209,(R Z7524 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z524 15),(R Z4887 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1404,(R (R Z5794 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2541,(R Z6866 u116 116),Z2541,Z2541⟩,⟨Z3359,(R Z7730 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z5046 u76 76),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6063,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2797 86),(R Z7088 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R (R Z5108 u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2871,Z7131,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u100 Z2062 100),Z6410,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3086,(R Z7410 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z400 u88 88),Z4783,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1289,(R Z5585 u90 90),Z1289,Z1289⟩,⟨(R Z2343 u111 111),(R Z6707 u116 116),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3242 63),(R Z7566 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,Z5827,Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R Z6946 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z7849 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3691,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5157 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),Z6234,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2927 49),(R Z7304 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4044,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1129,Z5453,Z1129,Z1129⟩,⟨(R Z2133 u106 106),Z6486,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7490 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4823 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5672 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u112 Z2390 112),Z6768,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3268 63),Z7639,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,(R (R Z4977 u76 76) u90 90),Z676,Z676⟩,⟨Z1499,(R Z5973 u88 88),Z1499,Z1499⟩,⟨(R u49 Z2701 49),Z6993,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z949,Z5220,Z949,Z949⟩,⟨(R Z1896 u38 38),Z6298,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2981,Z7333,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1187,(R Z5493 u106 106),Z1187,Z1187⟩,⟨(R u44 Z2151 44),Z6542,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3182,(R Z7511 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z485,Z4857,Z485,Z485⟩,⟨Z1390,Z5730,Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R Z6802 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7677,Z3319,Z3319⟩⟩,⟨⟨Z708,(R (R (R Z5023 u38 38) u76 76) u102 102),Z708,Z708⟩,⟨(R u86 Z1535 86),Z6027,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2753,Z7067,Z2753,Z2753⟩,Z3553⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨Z988,(R (R (R Z5278 u38 38) u102 102) u106 106),Z988,Z988⟩,⟨Z2009,(R Z6358 u88 88),Z2009,Z2009⟩,⟨(R u63 Z3030 63),Z7381,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z359,(R Z4750 u76 76),Z359,Z359⟩,⟨Z1236,(R Z5531 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2246 44),Z6595,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3215,(R Z7530 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4893,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1408,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1408,Z1408⟩,⟨(R u49 Z2546 49),(R Z6882 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,(R Z7751 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z730 15),(R Z5059 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,Z6078,Z1629,Z1629⟩,⟨(R u63 Z2815 63),(R Z7093 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z5089,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),Z6094,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2840 127),Z7110,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z167 u36 36),Z3826,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u82 Z999 82),(R (R Z5284 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2025 u111 111),(R (R Z6389 u88 88) u116 116),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z3049 127),Z7393,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z372,(R Z4761 u106 106),Z372,Z372⟩,⟨Z1259,(R Z5540 u90 90),Z1259,Z1259⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6631,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3224,(R Z7546 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u44 Z569 44),Z4903,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1414,(R (R Z5805 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6894,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3394,Z7765,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R (R Z5118 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6135,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2883,(R Z7155 u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z5432,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u100 Z2075 100),Z6442,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3093,Z7446,Z3093,Z3093⟩⟩,⟨⟨Z406,(R (R Z4804 u38 38) u102 102),Z406,Z406⟩,⟨Z1298,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1298,Z1298⟩,⟨Z2354,Z6719,Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z7587,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4954 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R Z5842 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2636 113),(R Z6955 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3699,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,(R (R Z5164 u38 38) u102 102),Z917,Z917⟩,⟨(R u100 Z1848 100),Z6254,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2946 113),(R Z7309 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4217 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1150,Z5462,Z1150,Z1150⟩,⟨(R u44 Z2140 44),Z6499,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3151 127),(R Z7499 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,Z4835,Z455,Z455⟩,⟨Z1362,(R Z5690 u106 106),Z1362,Z1362⟩,⟨(R u112 Z2494 112),(R Z6776 u116 116),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 Z3292 127),Z7648,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,(R Z4990 u76 76),Z689,Z689⟩,⟨Z1506,Z5986,Z1506,Z1506⟩,⟨(R u49 Z2719 49),Z7020,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z966 u81 81),(R Z5234 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1919 u102 102),Z6315,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2990,(R Z7350 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z331 79),(R Z4733 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1192,Z5508,Z1192,Z1192⟩,⟨Z2156,(R Z6558 u116 116),Z2156,Z2156⟩,⟨Z3197,(R Z7516 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4871 u38 38) u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1397,Z5750,Z1397,Z1397⟩,⟨(R u113 Z2526 113),Z6817,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7687,Z3325,Z3325⟩⟩,⟨⟨Z715,(R (R Z5029 u76 76) u106 106),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7080,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z5099,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),Z6106,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2849 127),Z7116,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z179,Z3830,Z179,Z179⟩,⟨Z1023,(R Z5297 u106 106),Z1023,Z1023⟩,⟨Z2040,(R Z6394 u88 88),Z2040,Z2040⟩,⟨(R u127 Z3057 127),(R Z7398 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z378,Z4769,Z378,Z378⟩,⟨Z1277,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1277,Z1277⟩,⟨Z2318,Z6647,Z2318,Z2318⟩,⟨Z3229,(R (R Z7554 u88 88) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u44 Z581 44),(R Z4910 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1438,(R (R Z5810 u38 38) u102 102),Z1438,Z1438⟩,⟨Z2594,Z6920,Z2594,Z2594⟩,⟨Z3412,(R Z7820 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z5137,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R (R Z2907 u88 88) u116 116),Z7162,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1110 86),Z5441,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2108,Z6450,Z2108,Z2108⟩,⟨(R Z3119 u116 116),Z7470,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4811,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1307,Z5650,Z1307,Z1307⟩,⟨(R (R Z2369 u38 38) u48 48),Z6736,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3256 127),Z7617,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4964 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,Z5954,Z1471,Z1471⟩,⟨(R Z2668 u36 36),Z6970,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z935,(R Z5177 u106 106),Z935,Z935⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6282 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7316 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4367,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1168,(R (R Z5475 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2144,(R Z6523 u116 116),Z2144,Z2144⟩,⟨(R u127 Z3162 127),(R Z7503 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4842 u106 106),Z472,Z472⟩,⟨Z1369,(R (R Z5717 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6790 u116 116),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7666,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z694,(R (R (R Z5003 u38 38) u76 76) u102 102),Z694,Z694⟩,⟨Z1513,Z6003,Z1513,Z1513⟩,⟨(R u113 Z2733 113),Z7056,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z975,(R (R Z5249 u38 38) u102 102),Z975,Z975⟩,⟨Z1977,Z6342,Z1977,Z1977⟩,⟨(R Z3013 u90 90),Z7355,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4738 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1202,(R Z5518 u90 90),Z1202,Z1202⟩,⟨Z2235,Z6566,Z2235,Z2235⟩,⟨Z3201,(R Z7521 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z517 15),Z4881,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1401,(R (R Z5790 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2534 113),Z6828,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z7715 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z719,(R (R Z5040 u76 76) u106 106),Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6058,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2788 86),(R Z7084 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z5103 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6115 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2859,(R Z7125 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),(R Z5418 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6403,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3071,(R Z7404 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z390,(R Z4777 u106 106),Z390,Z390⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5569 u90 90) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2329,(R Z6702 u116 116),Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R Z7563 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4923 u76 76) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5818 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),Z6931,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z7839,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z5145,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1789 u36 36),Z6163,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,Z7172,Z2912,Z2912⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5447 u106 106),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2125,Z6459,Z2125,Z2125⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7486 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4815 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1313 u18 18),Z5660,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6764,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7633,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,Z5967,Z1495,Z1495⟩,⟨(R Z2672 u36 36),Z6980,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3732,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z941,Z5211,Z941,Z941⟩,⟨(R Z1892 u38 38),Z6291,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,Z7320,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4517 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),Z5486,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2148 44),Z6535,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3166 127),(R Z7508 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z482,(R Z4852 u106 106),Z482,Z482⟩,⟨Z1382,(R (R Z5722 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2510 49),(R Z6796 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7674,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z702,(R Z5011 u76 76),Z702,Z702⟩,⟨(R u86 Z1528 86),Z6022,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2744 113),Z7061,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3547⟩⟩,⟨⟨⟨Z147,Z3800,Z147,Z147⟩,⟨Z979,Z5266,Z979,Z979⟩,⟨Z2004,(R Z6353 u88 88),Z2004,Z2004⟩,⟨(R (R Z3017 u90 90) u106 106),Z7361,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z354,(R (R Z4744 u76 76) u106 106),Z354,Z354⟩,⟨Z1207,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1207,Z1207⟩,⟨(R (R Z2240 u108 108) u111 111),Z6579,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3210,(R Z7527 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z529 15),(R Z4888 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1405,(R (R Z5795 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u49 Z2542 49),Z6867,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z7731 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z723,(R Z5054 u76 76),Z723,Z723⟩,⟨Z1606,Z6067,Z1606,Z1606⟩,⟨(R Z2800 u102 102),(R Z7089 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z5109 u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6123,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2872,Z7133,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1057 86),(R (R Z5424 u90 90) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u112 Z2064 112),Z6411,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u44 Z3087 44),Z7422,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4799 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1291,(R (R Z5589 u38 38) u102 102),Z1291,Z1291⟩,⟨(R Z2344 u111 111),Z6710,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3244 63),Z7567,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4934 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1452,Z5830,Z1452,Z1452⟩,⟨(R u113 Z2632 113),(R Z6947 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7852 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u100 Z1800 100),(R Z6238 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2930 49),Z7305,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4048,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1130,(R (R Z5455 u38 38) u102 102),Z1130,Z1130⟩,⟨(R Z2134 u106 106),Z6490,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7491 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4825 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1349,Z1349⟩,⟨(R (R Z2399 u102 102) u106 106),Z6769,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R Z7640 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z679,(R Z4980 u76 76),Z679,Z679⟩,⟨Z1500,(R Z5974 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2705 49),Z6994,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z950,(R Z5222 u90 90),Z950,Z950⟩,⟨Z1897,Z6302,Z1897,Z1897⟩,⟨Z2984,Z7336,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4595 u38 38) u102 102) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1188,Z5496,Z1188,Z1188⟩,⟨(R u44 Z2152 44),Z6543,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3188,(R Z7512 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4858,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R Z5735 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2518 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7682 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z709,(R (R (R Z5024 u38 38) u76 76) u102 102),Z709,Z709⟩,⟨(R u86 Z1540 86),Z6030,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2755,(R Z7068 u88 88),Z2755,Z2755⟩,Z3557⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3814,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z989,(R (R Z5279 u38 38) u102 102),Z989,Z989⟩,⟨Z2010,(R Z6362 u88 88),Z2010,Z2010⟩,⟨(R u63 Z3031 63),Z7382,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z364,Z4753,Z364,Z364⟩,⟨Z1238,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1238,Z1238⟩,⟨(R u44 Z2252 44),Z6599,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3216,(R Z7532 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),Z4896,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1410,Z1410⟩,⟨(R u49 Z2547 49),Z6885,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z7752,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),Z5062,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1630,Z6079,Z1630,Z1630⟩,⟨(R u63 Z2824 63),(R Z7094 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),Z5090,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),Z6095,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2841 127),Z7112,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z173,Z3827,Z173,Z173⟩,⟨Z1004,Z5290,Z1004,Z1004⟩,⟨(R Z2027 u111 111),(R (R Z6390 u88 88) u116 116),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3050 127),(R Z7395 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z374,Z4765,Z374,Z374⟩,⟨Z1260,(R Z5541 u90 90),Z1260,Z1260⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6639,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3225,(R (R Z7549 u88 88) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z576,(R Z4906 u76 76),Z576,Z576⟩,⟨Z1425,(R (R Z5806 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u113 Z2575 113),Z6899,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7766 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3665,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z764 15),Z5127,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1736 u36 36),Z6139,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2884,Z7156,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5434 u38 38) u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2104,Z6445,Z2104,Z2104⟩,⟨Z3101,(R Z7450 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),(R Z4806 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1300,(R (R Z5622 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2355,(R Z6728 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z7596,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4955 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1468,(R Z5850 u106 106),Z1468,Z1468⟩,⟨Z2652,(R (R Z6956 u88 88) u116 116),Z2652,Z2652⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R Z5165 u106 106),Z922,Z922⟩,⟨(R u100 Z1851 100),Z6255,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2947 113),(R Z7310 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4219 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1153,Z5463,Z1153,Z1153⟩,⟨Z2141,Z6507,Z2141,Z2141⟩,⟨(R u127 Z3152 127),(R Z7500 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,Z4836,Z459,Z459⟩,⟨Z1363,(R Z5692 u106 106),Z1363,Z1363⟩,⟨(R u112 Z2495 112),Z6777,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7649 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z690,(R Z4991 u76 76),Z690,Z690⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨(R u113 Z2727 113),(R Z7034 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z967 u81 81),Z5236,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1920 u102 102),Z6323,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2991,Z7351,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z334 79),(R Z4734 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1199,(R Z5509 u90 90),Z1199,Z1199⟩,⟨Z2189,(R Z6559 u116 116),Z2189,Z2189⟩,⟨Z3198,(R Z7518 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4873 u38 38) u102 102),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1398,Z5751,Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6818,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7694 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z716,(R Z5031 u76 76),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6051,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7081,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z5100,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6107,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),Z7117,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3831,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1044 u22 22),Z5310,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6398 u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3061 127),(R Z7399 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z379,(R Z4770 u90 90),Z379,Z379⟩,⟨Z1280,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1280,Z1280⟩,⟨Z2326,(R Z6663 u116 116),Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R Z7555 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5814 u38 38) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2595 49),Z6925,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R Z7830 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z5139 u38 38) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1786 u36 36),(R Z6158 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7169,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1111 86),Z5442,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2109,Z6451,Z2109,Z2109⟩,⟨(R Z3120 u108 108),(R Z7471 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4812,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1309 u18 18),Z5652,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6737,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3257 127),(R Z7630 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4965 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,Z5955,Z1478,Z1478⟩,⟨Z2669,Z6971,Z2669,Z2669⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3727,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z937,Z5191,Z937,Z937⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6283 u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2956 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4385 u38 38) u90 90) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1174,(R (R Z5478 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2145,Z6526,Z2145,Z2145⟩,⟨(R u127 Z3163 127),(R Z7504 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z475,Z4846,Z475,Z475⟩,⟨Z1375,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1375,Z1375⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6793 u88 88),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3297 127),(R Z7670 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,(R (R Z5005 u76 76) u106 106),Z695,Z695⟩,⟨Z1516,Z6007,Z1516,Z1516⟩,⟨(R u113 Z2738 113),Z7057,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z976,(R (R Z5259 u38 38) u102 102),Z976,Z976⟩,⟨Z2001,Z6346,Z2001,Z2001⟩,⟨(R (R Z3014 u90 90) u106 106),Z7356,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4739 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1203 u22 22),(R Z5519 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6567,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3203,(R Z7522 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),(R Z4883 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,(R (R Z5791 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2537 113),(R Z6836 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3355,Z7716,Z3355,Z3355⟩⟩,⟨⟨Z720,(R (R Z5041 u76 76) u106 106),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6059,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2792 86),(R Z7085 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z5104 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2860,Z7126,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1051 86),(R Z5419 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6406,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u44 Z3079 44),(R (R Z7408 u88 88) u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z392,Z4781,Z392,Z392⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5571 u90 90) u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2330,(R Z6703 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R (R Z7564 u88 88) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4924 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1445 u76 76),(R Z5822 u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2608 49),Z6936,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,(R Z7840 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5146,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z6166,Z1791,Z1791⟩,⟨(R u49 Z2920 49),(R Z7293 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,Z3885,Z249,Z249⟩,⟨(R u86 Z1122 86),Z5451,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2128,Z6467,Z2128,Z2128⟩,⟨Z3124,(R Z7487 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1314 u18 18),Z5661,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u112 Z2377 112),(R Z6765 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3265 63),Z7635,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,(R (R (R Z4972 u76 76) u90 90) u106 106),Z669,Z669⟩,⟨Z1496,Z5970,Z1496,Z1496⟩,⟨(R Z2673 u36 36),Z6981,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z943,(R (R Z5213 u38 38) u102 102),Z943,Z943⟩,⟨(R Z1893 u38 38),(R Z6293 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2977,(R Z7329 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4519 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),Z5487,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2149 44),Z6538,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3175,(R (R Z7509 u88 88) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z483,Z4853,Z483,Z483⟩,⟨Z1388,(R (R Z5723 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u49 Z2511 49),(R Z6799 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z7675 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z704,(R (R (R Z5021 u38 38) u76 76) u102 102),Z704,Z704⟩,⟨Z1530,Z6023,Z1530,Z1530⟩,⟨(R u113 Z2745 113),(R Z7065 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3550⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨Z980,Z5267,Z980,Z980⟩,⟨Z2006,(R Z6354 u88 88),Z2006,Z2006⟩,⟨Z3018,Z7379,Z3018,Z3018⟩⟩,⟨⟨Z356,(R Z4748 u76 76),Z356,Z356⟩,⟨(R Z1208 u22 22),(R (R Z5525 u90 90) u106 106),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2241 u111 111),Z6587,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3211,(R (R Z7528 u88 88) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),Z4891,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1406,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2543 49),(R Z6878 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3373,Z7741,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z726 15),(R Z5055 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1617,Z6071,Z1617,Z1617⟩,⟨Z2806,(R Z7091 u88 88),Z2806,Z2806⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z5112 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨Z2875,(R Z7134 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z212 1),Z3866,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u86 Z1058 86),(R Z5428 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u112 Z2065 112),Z6415,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u44 Z3088 44),(R Z7431 u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z403 u88 88),Z4800,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1292,(R (R Z5599 u38 38) u102 102),Z1292,Z1292⟩,⟨(R Z2345 u111 111),Z6711,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3247 63),(R Z7575 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4935 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1454,Z5831,Z1454,Z1454⟩,⟨(R u113 Z2633 113),(R Z6948 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z5159 u38 38) u102 102),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z1808,Z6242,Z1808,Z1808⟩,⟨(R u49 Z2932 49),Z7306,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1135,(R Z5457 u106 106),Z1135,Z1135⟩,⟨(R u44 Z2137 44),Z6491,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3136 63),(R Z7493 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1350,(R (R Z5677 u38 38) u102 102),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6771,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7641,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,(R (R (R Z4982 u38 38) u76 76) u102 102),Z682,Z682⟩,⟨Z1501,(R Z5975 u88 88),Z1501,Z1501⟩,⟨(R u49 Z2706 49),(R Z6998 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z951,(R Z5224 u90 90),Z951,Z951⟩,⟨Z1911,Z6306,Z1911,Z1911⟩,⟨Z2986,(R Z7340 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1189,Z5498,Z1189,Z1189⟩,⟨Z2153,Z6546,Z2153,Z2153⟩,⟨Z3194,(R Z7513 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4868 u38 38) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R Z5736 u106 106),Z1393,Z1393⟩,⟨(R u49 Z2520 49),(R Z6804 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3321,Z7683,Z3321,Z3321⟩⟩,⟨⟨Z710,(R (R (R Z5026 u38 38) u76 76) u102 102),Z710,Z710⟩,⟨(R u86 Z1541 86),Z6031,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2764,Z7071,Z2764,Z2764⟩,Z3560⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z990,(R (R Z5280 u38 38) u102 102),Z990,Z990⟩,⟨Z2013,(R Z6363 u88 88),Z2013,Z2013⟩,⟨(R u63 Z3036 63),Z7386,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z365,(R Z4754 u90 90),Z365,Z365⟩,⟨Z1241,(R (R Z5535 u90 90) u106 106),Z1241,Z1241⟩,⟨(R u44 Z2258 44),Z6603,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3217,(R Z7537 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),Z4897,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1411,Z1411⟩,⟨(R u49 Z2549 49),(R Z6887 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z7755,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5064 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1631,Z6087,Z1631,Z1631⟩,⟨(R u63 Z2826 63),Z7095,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27599 ok27599)
