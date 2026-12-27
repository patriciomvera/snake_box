import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s30128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 1062963872678117418) (lf 57349)) (node (lf 15503581351) (lf 954842291477118992) (lf 15503581351) (lf 15503581351)) (node (lf 12322920488879339945998) (lf 7379517380278345973806) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 9002956938666584981512) (lf 7584211051) (lf 7584211051))) (node (node (lf 13490004101) (lf 3473791) (lf 114361557811256) (lf 13490004101)) (node (lf 130853629116558) (lf 117653515763736) (lf 130853629116558) (lf 130853629116558)) (node (lf 134704470204565) (lf 9298113878533520130106) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 107761535320076) (lf 16712130775) (lf 16712130775))) (node (node (lf 114908697059469) (lf 107214866432028) (lf 134153572876356) (lf 114908697059469)) (node (lf 1515703) (lf 1135023662652096536) (lf 1515703) (lf 1515703)) (node (lf 139103322218715) (lf 9298167939321234718810) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 8560117993903508357140) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107127819) (lf 1116999922454822970) (lf 6107127819) (lf 6107127819)) (node (lf 98531217821735768159698950) (lf 1135023662652096540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 1044950569250971730) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 491556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3473751) (lf 129749620326448) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 9297933711458680799248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123709085573265) (lf 8265042160611307880494) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577380161132323242088) (lf 76969035464716) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 107212048007184) (lf 1044949475108126776) (lf 13624369291)) (node (lf 837769598262853778) (lf 94565516541976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 9150539933640156676168) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710125199416) (lf 990906276626792460) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10403094675) (lf 837764099630121004) (lf 129755660517446) (lf 10403094675)) (node (lf 8389107771) (lf 954857684640038940) (lf 8389107771) (lf 8389107771)) (node (lf 1585337444088922204) (lf 909808494965243924) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105591) (lf 9002902902068126203924) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 138551552344140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 783720900679024684) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 666607514057605128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195173) (lf 1062960569982205988) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 1098993765584617520) (lf 10000375941)) (node (lf 26941055131661) (lf 9150404794865009737744) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438020455122562727954) (lf 1116988373153480750) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 936842190377009164) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174300680324) (lf 95660598911000) (lf 1098986069003108412) (lf 79174300680324)) (node (lf 4094107669) (lf 900819985864507416) (lf 4094107669) (lf 4094107669)) (node (lf 121510733373595) (lf 116555749425228) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 828743699055018004) (lf 8389615675) (lf 8389615675))) (node (node (lf 10000416900) (lf 1135014320024813612) (lf 16376266868) (lf 10000416900)) (node (lf 565315) (lf 900819985864507420) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 115455096930352) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 9003056024455457079316) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 1117012567442522202) (lf 1319063) (lf 1319063)) (node (lf 1044949476249747592) (lf 837764096207568940) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8255266891) (lf 909801896485978120) (lf 8255266891) (lf 8255266891)) (node (lf 3211569) (lf 1099008059235991588) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 11945869362) (lf 13355901063)) (node (lf 130303739125901) (lf 1116971880478769168) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158293) (lf 1135007169977614390) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 8560090967907697573900) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892722831) (lf 119859854393368) (lf 1099008059235991612) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1117002666804314136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 8265105228598277226574) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 1062930883168043028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 14429642887) (lf 14429642887)) (node (lf 117111478853765) (lf 109958679560220) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 13154115652) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 97860561813540) (lf 3178761) (lf 3178761))) (node (node (lf 15100813457) (lf 837748699420622864) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 8265096202707324796972) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 7748515291257270468616) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 101159096746032) (lf 1106053)) (node (lf 12416508041) (lf 6420241635954756255760) (lf 12416508041) (lf 12416508041)) (node (lf 114912858300559) (lf 8264961095818015064110) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 134149546344456) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 107212047581200) (lf 936856486981173304) (lf 2885787659)) (node (lf 62125695672337) (lf 136347495137304) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 9298167921729048674362) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 9002893890470824935436) (lf 16577781975) (lf 16577781975))) (node (node (lf 114909770817677) (lf 116561319460892) (lf 9003056050843736145988) (lf 114909770817677)) (node (lf 1531963) (lf 1117012562409111576) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 1135043453861691504) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056891) (lf 9932603412) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 954873085252239432) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 119854284357660) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 15838576735) (lf 16577798375) (lf 16577798375)) (node (lf 3244315) (lf 909834881834975268) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 990899676335603760) (lf 1409359877)) (node (lf 102815948431499) (lf 783705505100316688) (lf 102815948431499) (lf 102815948431499)) (node (lf 123159329751184) (lf 1116988373153185838) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577380161132188991536) (lf 882782497342259212) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 42332338626571) (lf 1008913528579162128) (lf 9002956965054864048184) (lf 42332338626571)) (node (lf 8929061901273685835922) (lf 837765192095219736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1008916275210747976) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 115458116829196) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 927848737165393964) (lf 1044949476316086346) (lf 14161207443)) (node (lf 8389107757) (lf 1116987273641295900) (lf 8389107757) (lf 8389107757)) (node (lf 1585337444088922144) (lf 107758515421220) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 13959856148) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 1117005970372755534) (lf 270363) (lf 270363)) (node (lf 110514274869385) (lf 7379517379178834346028) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 7748299118475156291592) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162407) (lf 127557308317732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3309929) (lf 16375513136) (lf 1105927)) (node (lf 59926403964965) (lf 9150422809263519252496) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211795902611) (lf 837769591349788726) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 801717702841729036) (lf 2007157) (lf 2007157))) (node (node (lf 94567664820356) (lf 100060054863896) (lf 1062960569982206012) (lf 94567664820356)) (node (lf 7852204053) (lf 100063074762776) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029675210) (lf 1117010363385823308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 9932406804) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558232961156) (lf 95668450983982) (lf 1099005866386817128) (lf 116558232961156)) (node (lf 1614019) (lf 100063074762780) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 11946156082) (lf 1876131) (lf 1876131)) (node (lf 2105569) (lf 93462515236900) (lf 2105569) (lf 2105569))) (node (node (lf 1269903) (lf 1117015865977405536) (lf 1269903) (lf 1269903)) (node (lf 58829174317131) (lf 900814490990870572) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846266603) (lf 936846588155150344) (lf 16846266603) (lf 16846266603)) (node (lf 3391797) (lf 882796790993616934) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 107764085456946) (lf 13745036271623)) (node (lf 129753983303820) (lf 1008885488885170192) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135043605) (lf 9298167919530025418806) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 936849886958518284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706439) (lf 7516741656) (lf 111063828348996) (lf 13892706439)) (node (lf 135801968418983) (lf 123151745384472) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 1117005965339525198) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 7231925398996240449556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84626873552489231146975240) (lf 107214598438966) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8412670170696942895236) (lf 116553870311452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 13288333382) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 1044932977064558628) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 954842291477086224) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 8265105209906579554348) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630956) (lf 108860778528776) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 11408900138) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 12348489776) (lf 1597573)) (node (lf 12349390984) (lf 774698305845559312) (lf 12349390984) (lf 12349390984)) (node (lf 113813078204559) (lf 7896044228741662457902) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 783715955024183312) (lf 9002893914660080746552) (lf 5033517067)) (node (lf 1369155862660481040) (lf 837764092583575576) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 47834326425623) (lf 954873077803089992) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 8707754992490189996044) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155233932) (lf 123156241842204) (lf 945870284245319750) (lf 936836693155233932)) (node (lf 94905178124558541550665754) (lf 136347495825432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 9127583752) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 7453367392674450538516) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 1135017070347386952) (lf 15944730714125) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 1117015860944044060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 1062977062656868447) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 1044942872669356068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 13288128560) (lf 2483134469)) (node (lf 129204361715851) (lf 9297942718657935556624) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 954858786031042606) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 1062926485121433612) (lf 8255332403) (lf 8255332403))) (node (node (lf 42334217707533) (lf 1135014318145765392) (lf 134152767569976) (lf 42334217707533)) (node (lf 7852204083) (lf 954858784151683096) (lf 7852204083) (lf 7852204083)) (node (lf 67626072629275) (lf 1135017065582559304) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410315284712) (lf 129751768203276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7748434236364146507923) (lf 1008900880973979692) (lf 127556905664586) (lf 7748434236364146507923)) (node (lf 516151) (lf 900815587817930780) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 120952655151140) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 115458653700116) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 1008922877850550356) (lf 221207) (lf 221207)) (node (lf 128107132035269) (lf 7896026213243641315372) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 882780298319003656) (lf 15638257865) (lf 15638257865)) (node (lf 3326247) (lf 14764703780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 1099005860212703280) (lf 4765048839)) (node (lf 26941055082509) (lf 8265042144118633463824) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929206034056162730178) (lf 900819988549009462) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389599349) (lf 909804095509233676) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301739535) (lf 10939367448) (lf 129756331606076) (lf 5301739535)) (node (lf 7852040213) (lf 102259682131992) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956382669815962) (lf 1135026961187029068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 936842190913880084) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 1008901984982138926) (lf 127558113624156) (lf 1677910023)) (node (lf 1613893) (lf 102259682131996) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 111057050353724) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 4026925092) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 136352529055856) (lf 1318945) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 981879282807177260) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 936849886690082824) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 8560172046994641551398) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 1098992670234017842) (lf 9739988966106397196292)) (node (lf 91277957943850287122169870) (lf 1134986279256981520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206611) (lf 900822187572265018) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 882782497342455820) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 26939175854089) (lf 138549404860440) (lf 990906280384888900) (lf 26939175854089)) (node (lf 1107986675685277846) (lf 1008919572671741976) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057693) (lf 1117009263874408532) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 8560090972305744085012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345598984) (lf 900827140340645946) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 56630151028807) (lf 7516815388) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 990902975072010314) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 114361557778468) (lf 3293453) (lf 3293453))) (node (node (lf 1466531) (lf 79172353589264) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 9150566939844758159404) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127590573) (lf 8560199052099731406856) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211591) (lf 101166478721066) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 107756703416368) (lf 1204363)) (node (lf 127555698213000) (lf 8043555114444149587984) (lf 127555698213000) (lf 127555698213000)) (node (lf 8781650092566125265038) (lf 9150422825756193669166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 81373255860236) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624254603) (lf 819734301515366416) (lf 111063023042616) (lf 13624254603)) (node (lf 102816619585683) (lf 954857684640038936) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 109958679593032) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 8560199054298754662412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1812111379) (lf 136352529055772) (lf 1062963874557165638) (lf 1812111379)) (node (lf 137451504287898) (lf 819749693805658140) (lf 137451504287898) (lf 137451504287898)) (node (lf 1827035) (lf 114358605045772) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 8707745989688981749780) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 123156241842252) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646665) (lf 6715398563727063498796) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 936825697433911304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 13288128548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1703984) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 7822239221555506102288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 9150566940944269787182) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662547) (lf 8707610877302113878028) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017453136196747268) (lf 94560953065496) (lf 909834881834975292) (lf 81000834017453136196747268)) (node (lf 3422855189) (lf 95665028186136) (lf 3422855189) (lf 3422855189)) (node (lf 121510733439179) (lf 981897974504865868) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 9003056020057410568204) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46731190542357) (lf 94565516730412) (lf 14094565458) (lf 46731190542357)) (node (lf 2097336) (lf 95665028186140) (lf 2097336) (lf 2097336)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 134150351650836) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 117660831318102) (lf 778263) (lf 778263)) (node (lf 1044949476249747652) (lf 9150404810258172526636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 91268592222216) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359023) (lf 1062970465587003428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8560118010396182773810) (lf 13355786375)) (node (lf 59926672416781) (lf 954842291477512208) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 981884780365316150) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 1062926485121531916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 116559171977240) (lf 15838576700) (lf 5301985295)) (node (lf 31339772796967) (lf 1116994970222805016) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 136347495825484) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 909808493555744788) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 1116999921649516590) (lf 134155988795496) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 109956263641116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 909834883244310596) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 127550328537124) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 79166716444688) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 1135001672419475500) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 114358336585736) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 8560199068592405823526) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143287027277828) (lf 3539325) (lf 134152364916786) (lf 9740205143287027277828)) (node (lf 131403384971431) (lf 102258473926680) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 1008908577555447866) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 1062926485121630220) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035244958226898321416) (lf 94562496643100) (lf 115461874925636) (lf 10035244958226898321416)) (node (lf 3825655833) (lf 981901273039798296) (lf 3825655833) (lf 3825655833)) (node (lf 68725718491165) (lf 9150593984532266614870) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653533) (lf 7231952420594004721684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378251) (lf 963877535123947578) (lf 1946378251) (lf 1946378251)) (node (lf 98531217821735768226848834) (lf 981901273039798300) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 129756331606079) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 1098979471933243428) (lf 3457297) (lf 3457297))) (node (node (lf 10847144907794593103878) (lf 783705503086903312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1116987273641852972) (lf 1695823) (lf 1695823)) (node (lf 138554371817644) (lf 990906276358357000) (lf 138554371817644) (lf 138554371817644)) (node (lf 3342663) (lf 936856486041649194) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 129753781469226) (lf 90117)) (node (lf 12282290311) (lf 1008885487810871312) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339913230) (lf 819750794793762862) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 120955406614536) (lf 7584211047) (lf 7584211047))) (node (node (lf 13490069641) (lf 3506559) (lf 12348522552) (lf 13490069641)) (node (lf 26941189365777) (lf 119852807454744) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269653364932) (lf 963872582355566650) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130743) (lf 8117450174931155845132) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697059465) (lf 109964249595932) (lf 8560280149878373056580) (lf 114908697059465)) (node (lf 16711622839) (lf 117655261069336) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766869) (lf 1117015860944175200) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606910172) (lf 9002839851673342902292) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107389979) (lf 1135014320964337722) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 1008923970718318620) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274535) (lf 1062964968028889170) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 120952453562404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 134148203708464) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 6715398548333900709904) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085524113) (lf 9150485876150976970798) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510992432) (lf 801717702841630732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624500363) (lf 927848735286345744) (lf 1062963873617641528) (lf 13624500363)) (node (lf 1089973376620322978) (lf 1116987273641295896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 9298113886230101524552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 1044949472155336716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 878304193461829676) (lf 134153707094086) (lf 12013707411)) (node (lf 33539064438813) (lf 963864884028997660) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401457348640) (lf 9932890132) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105583) (lf 111060607123476) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 954876383787122766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477237857281687560) (lf 9150368781461153497132) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66528037642313) (lf 666607514862911496) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 1098989367538040868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 14764703792) (lf 13221601413)) (node (lf 59926672416811) (lf 9297978747454954586128) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438020456222074355730) (lf 1135002771931398190) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 93467883945996) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 95668450738200) (lf 114362497417276) (lf 774698310208405636)) (node (lf 7852236857) (lf 100060658843672) (lf 7852236857) (lf 7852236857)) (node (lf 138003542139035) (lf 1117009263874179148) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332443) (lf 81367887282196) (lf 8255332443) (lf 8255332443))) (node (node (lf 116558232961156) (lf 819750800632234030) (lf 1062970472298020956) (lf 116558232961156)) (node (lf 581699) (lf 100060658843676) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 778288) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 9003074038853966594068) (lf 2105597) (lf 2105597))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 1044949476249731208) (lf 900814488574951468) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8255266859) (lf 9127198728) (lf 8255266859) (lf 8255266859)) (node (lf 3244337) (lf 936842192121839654) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 990889780730888242) (lf 13356032135)) (node (lf 11611226252) (lf 1134986279256686608) (lf 11611226252) (lf 11611226252)) (node (lf 64327672045637) (lf 8265069186607118663734) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 828739301277106188) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222795) (lf 123158389325848) (lf 108864805060676) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 1135017065582231576) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398229021) (lf 8265123242996786741326) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 1098959680723877908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 954870335600754742) (lf 14429905047) (lf 14429905047)) (node (lf 1026937276696404162) (lf 1117002666804314140) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258181) (lf 990899676537126980) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 114361155076132) (lf 3211529) (lf 3211529))) (node (node (lf 1843361) (lf 900799095143333904) (lf 1843361) (lf 1843361)) (node (lf 42336231399437) (lf 954857686519414828) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 107761266884616) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 828755793683021866) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 882806686598234160) (lf 1138821)) (node (lf 15637880999) (lf 6715389541134645952528) (lf 15637880999) (lf 15637880999)) (node (lf 131405666967751) (lf 819750797209681966) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 8707908112678497615880) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 107212047613968) (lf 7748515317645549535288) (lf 5033271307)) (node (lf 1369121227842879504) (lf 138546786828312) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098999269653250196) (lf 1116994970223247418) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 936857583540027404) (lf 16577781943) (lf 16577781943))) (node (node (lf 114909770817673) (lf 117660831105052) (lf 9003074065242245660740) (lf 114909770817673)) (node (lf 33539064487979) (lf 123152819290136) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944788) (lf 666607518017028104) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056887) (lf 1062930883168141332) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 963880284506996808) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 1117012562409111580) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 16375513183) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 114362363183140) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 1062957271447273520) (lf 2483101701)) (node (lf 129205167038635) (lf 8264925050528321617936) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229322158224) (lf 1135002771931103278) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1990771) (lf 909804095509135372) (lf 1990771) (lf 1990771))) (node (node (lf 42333143932939) (lf 107212048302096) (lf 120958627840056) (lf 42333143932939)) (node (lf 4094107699) (lf 900815587817930776) (lf 4094107699) (lf 4094107699)) (node (lf 67626206978131) (lf 9150593976835685220424) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956283577) (lf 9002956940865608237068) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013756563) (lf 981891932693938220) (lf 1062963874825601098) (lf 12013756563)) (node (lf 8389107741) (lf 1135001672419213340) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474257) (lf 111057050353700) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023663) (lf 990906277163663380) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 128107132035271) (lf 819749695282135084) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860044872) (lf 81372987424776) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3211559) (lf 129756331606052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1062970465587003440) (lf 1006706695)) (node (lf 59927477723179) (lf 900799095412162576) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361361107) (lf 837769593765707830) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131123) (lf 828739301008605196) (lf 8121131123) (lf 8121131123))) (node (node (lf 1140973579) (lf 107214597963800) (lf 1703996) (lf 1140973579)) (node (lf 4093943829) (lf 1116992771199516696) (lf 4093943829) (lf 4093943829)) (node (lf 8191345281055680184474) (lf 1008926169741606988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1044916484390027284) (lf 16980599019) (lf 16980599019))) (node (node (lf 14228299908) (lf 107214061273134) (lf 1099008065410072684) (lf 14228299908)) (node (lf 1630403) (lf 1116992771199516700) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 12348809272) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 114360618139684) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1135030262339436640) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 9150485875051465343020) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726091) (lf 97865662087176) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 11140562982) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 108863597101106) (lf 13745036271621)) (node (lf 15839109260) (lf 9150593946049359642640) (lf 15839109260) (lf 15839109260)) (node (lf 12544308438262509879316) (lf 1116992771199991862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863572) (lf 101164465455116) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892968591) (lf 13087146008) (lf 8117477227315245695044) (lf 13892968591)) (node (lf 135801968320663) (lf 7516815384) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 8265105231896812109908) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 7305712375291212873748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330320810210796666888) (lf 1116999922186387510) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1026937276495052932) (lf 117653516156956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 1062958370959122502) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 1062947375842476068) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 963849490866044944) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 963864885774172204) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016382146554406048989228) (lf 8707754990291166740488) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293509) (lf 1062942977795948586) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 990893079265738800) (lf 1138823)) (node (lf 15570763942) (lf 7600833256674315042832) (lf 15570763942) (lf 15570763942)) (node (lf 8781650092566125297862) (lf 8043618181331607306286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 7453151215494289850380) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 878297594512916496) (lf 936857586492817464) (lf 9597722763)) (node (lf 1466419) (lf 900814488306286616) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 963880277192048712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440295481) (lf 936859782563315724) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 936836693155233928) (lf 123158389325852) (lf 13960265798) (lf 936836693155233928)) (node (lf 94905178124558541550600218) (lf 138546787516440) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 990866691188293640) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 107762072190996) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069837) (lf 113262784528460) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486430125394151096454) (lf 1135030259721961500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 1062957271447273508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 1098987168514752560) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 7379517363785671557136) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63228026200147) (lf 9150539919346505515054) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 1098955282677268492) (lf 7718199347) (lf 7718199347))) (node (node (lf 42333143932933) (lf 2349039640) (lf 9003056044246666379320) (lf 42333143932933)) (node (lf 4094058533) (lf 963865983540641816) (lf 4094058533) (lf 4094058533)) (node (lf 104575551798932480008470554) (lf 9298276015816687157320) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360888) (lf 134149814779916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 129755928952906) (lf 1220629)) (node (lf 516143) (lf 95662612267036) (lf 516143) (lf 516143)) (node (lf 1153045214564843680) (lf 882796792805621798) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067577) (lf 120956211920916) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 1117009268907638868) (lf 221199) (lf 221199)) (node (lf 114912455598217) (lf 8043600165833586163756) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 114358336389128) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 15570108452) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 1099008059235991600) (lf 9597689991)) (node (lf 59926672416805) (lf 900799097828081680) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929188018558074372242) (lf 9150485880549023481910) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131109) (lf 114358604922892) (lf 8121131109) (lf 8121131109))) (node (node (lf 3154239499) (lf 5100822552) (lf 134154378182716) (lf 3154239499)) (node (lf 11363464596172407341076) (lf 954865381221548056) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1810525) (lf 123152819290188) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 801722100888240148) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 129757136912476) (lf 3691192343)) (node (lf 46734412161093) (lf 1008908577555300380) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 778300) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 107756703318052) (lf 3227907) (lf 3227907))) (node (node (lf 2214830105) (lf 138551552344176) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 1008900880974053420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 101164197019656) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 936857585284857894) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 120958225186866) (lf 9740205138888510980100)) (node (lf 91277957943850287122137102) (lf 94560953008152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 9150485882748046737466) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 909804095509331980) (lf 2023543) (lf 2023543))) (node (node (lf 26939175837705) (lf 138551552344088) (lf 1044949475913433156) (lf 26939175837705)) (node (lf 1107986675685179542) (lf 113257214492696) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718556749) (lf 1135023662652325972) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067180253) (lf 8707664924895688933396) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345582600) (lf 107214866579514) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 43435608825863) (lf 136347495530524) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906709733) (lf 1062960569982378058) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 12348489764) (lf 3326221) (lf 3326221))) (node (node (lf 10773348923200854310916) (lf 1116971880478343184) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249052438445024641036) (lf 1008900882047959084) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554371817700) (lf 8707773004689676255240) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227975) (lf 114360618287146) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 108856349261872) (lf 1335435)) (node (lf 15570763912) (lf 8264916043329066860560) (lf 15570763912) (lf 15570763912)) (node (lf 8781650092016033906830) (lf 9297996778346138517550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 8559955859918876213260) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 878301992559493136) (lf 8707773031077955321912) (lf 11476787339)) (node (lf 133603213631667) (lf 963864884028997656) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 1117002666804346952) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 8707773006888699510796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 138551552344092) (lf 1098992671576195142) (lf 5570207763)) (node (lf 137451504222362) (lf 900814488306286620) (lf 137451504222362) (lf 137451504222362)) (node (lf 1827031) (lf 9395757068) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 9002893894868871446548) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 123158389325900) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259987013) (lf 7379481350381815316524) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1098987168514752548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 120960238452784) (lf 9463472261)) (node (lf 1417261) (lf 7896026197850478526480) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 1008901981559586862) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 765688905688498188) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743115) (lf 94568939094040) (lf 114362363183164) (lf 95117487743115)) (node (lf 7852154917) (lf 1116988373152940056) (lf 7852154917) (lf 7852154917)) (node (lf 138003542139091) (lf 1008919572671742028) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968632) (lf 9003074034455920082956) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677893637) (lf 107213927350316) (lf 14765654108) (lf 1677893637)) (node (lf 17181376672) (lf 1116988373152940060) (lf 17181376672) (lf 17181376672)) (node (lf 876647) (lf 945849386612178986) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 8707854076080038838292) (lf 8658034785) (lf 8658034785))) (node (node (lf 778255) (lf 1135024766928781398) (lf 778255) (lf 778255)) (node (lf 936859236700815496) (lf 9297978762848117375020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925227) (lf 936842190108573704) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 1098999263142838308) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 9002839868166017318962) (lf 11208351879)) (node (lf 33538124849165) (lf 963849490866470928) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 1008906378532192310) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 1098955282677366796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731956875) (lf 116561319460888) (lf 16375513148) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 109956263641112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 138546787516492) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 9932505108) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 134156257230956) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 927851479636181020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 114362363404356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 129749620228132) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 774698303697911824) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 8265069181109560524844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 9127297032) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 13960003622) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731907719) (lf 3359103) (lf 9003001997752602951730) (lf 9731907719)) (node (lf 96218677297294) (lf 109955994845208) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206597) (lf 102262098198586) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035244966473436872716) (lf 95668450738204) (lf 120959433146436) (lf 10035244966473436872716)) (node (lf 8120639543) (lf 1008922871206674456) (lf 8120639543) (lf 8120639543)) (node (lf 105180088500219139439820828) (lf 1117010363386036310) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527069) (lf 936849887495389204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 981891933633462330) (lf 3959660571) (lf 3959660571)) (node (lf 98530627489893313900199942) (lf 1008922871206674460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 129756331606111) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 107756703416356) (lf 3490065) (lf 3490065))) (node (node (lf 10847144912192639614982) (lf 819734300642738192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 1135001672419770412) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 1044949471886901256) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375433) (lf 936857585553293354) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 97860561813552) (lf 155653)) (node (lf 15503646887) (lf 79172353622032) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300615) (lf 7822239238048180518958) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 127552476479496) (lf 7584211023) (lf 7584211023))) (node (node (lf 900799099506311300) (lf 3539327) (lf 1098979471933276216) (lf 900799099506311300)) (node (lf 62125695688749) (lf 123151744991256) (lf 62125695688749) (lf 62125695688749)) (node (lf 990909030104334484) (lf 1008908578629353530) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 8560172032700990390284) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 13086851100) (lf 8707854102468317904964) (lf 88520417976457)) (node (lf 16711622839) (lf 1135024762163740696) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 1135030259722092640) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703836) (lf 882786895388966932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85232590957988797898440714) (lf 109964249628744) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127007486189767) (lf 117655261069340) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 14764728412) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 129749620326436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3359067) (lf 909834881834975280) (lf 1089541)) (node (lf 96218878664843) (lf 6862972500923845558288) (lf 96218878664843) (lf 96218878664843)) (node (lf 123159329751240) (lf 9298059828740921819182) (lf 123159329751240) (lf 123159329751240)) (node (lf 13577380161132323242032) (lf 828739301008506892) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 1098992670636671032) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 1135001672419213336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 8265105225299742343240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 1062963870664851468) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 107213927055404) (lf 13960298570) (lf 14161191059)) (node (lf 68723570860061) (lf 1008900880973791260) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 990873288258060308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 8117477200926966628372) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 1008919579315667022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912455614661) (lf 9297942734051098345516) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044900) (lf 6567707497755597504520) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 1703972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 15570108464) (lf 13221666949)) (node (lf 33538124898341) (lf 7379535378184181071888) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 9298276001523035996206) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 8560054939110678544396) (lf 16309182643) (lf 16309182643))) (node (node (lf 94567664820362) (lf 95662008287256) (lf 13288128572) (lf 94567664820362)) (node (lf 3825508373) (lf 954863182198259736) (lf 3825508373) (lf 3825508373)) (node (lf 138003407855819) (lf 1135023662652096588) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 882786895388770324) (lf 8255135803) (lf 8255135803))) (node (node (lf 14228299922) (lf 837765199141748782) (lf 1098999269317050460) (lf 14228299922)) (node (lf 614467) (lf 954863182198259740) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 120952655151152) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 93461709930532) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 123156241973344) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 7600959372857044434988) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 990866690986606600) (lf 7181262891) (lf 7181262891)) (node (lf 3309873) (lf 11140464678) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1062947375842558002) (lf 7305658333200028598407)) (node (lf 15839109290) (lf 8265105194513416765456) (lf 15839109290) (lf 15839109290)) (node (lf 51132995510293) (lf 963870383332311094) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 7231952416195958210572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706443) (lf 7516479512) (lf 8560181070686570725444) (lf 13892706443)) (node (lf 101717107957927) (lf 116553870311448) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 1008919573745631310) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 6789203541226405904404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 31337759301641) (lf 31337759301641)) (node (lf 954873085387358340) (lf 1135017065582231580) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258149) (lf 1044942872669577284) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 11945787428) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 79169937670160) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 9150539918246993887276) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 8707745983091911983112) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195205) (lf 93462515286058) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 891813885987192880) (lf 1204357)) (node (lf 15637733513) (lf 6862963493724590800912) (lf 15637733513) (lf 15637733513)) (node (lf 114912858267791) (lf 9150404811357684154414) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 666609713080860684) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 774708755769425936) (lf 107764488110136) (lf 2885902347)) (node (lf 1369155862660497452) (lf 783720896249823256) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1761367) (lf 9298276008120105762874) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 108861046964236) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 119859854393372) (lf 936859786455629894) (lf 720655664502898824)) (node (lf 67623924949019) (lf 1117015860944044056) (lf 67623924949019) (lf 67623924949019)) (node (lf 138553499295956) (lf 882780300131205128) (lf 138553499295956) (lf 138553499295956)) (node (lf 1056879) (lf 1098959680723976212) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 981894683016511560) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 1135026961187029020) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 1062970465587003455) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 13153894436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 1098986069003108400) (lf 4630585349)) (node (lf 102816082649227) (lf 783705507516235792) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159329702032) (lf 9298086850338686091310) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852679251) (lf 114358604824588) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740957921293) (lf 1116982327450206224) (lf 127555697705016) (lf 24740957921293)) (node (lf 3825623077) (lf 95662612267032) (lf 3825623077) (lf 3825623077)) (node (lf 67626206978075) (lf 9298167929425630068808) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905641238713) (lf 120955675049996) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 1008900880973791267) (lf 115462277578826) (lf 14161240211)) (node (lf 68723570745373) (lf 819750793317302300) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890896033) (lf 516132) (lf 123709890896033) (lf 123709890896033)) (node (lf 1958111) (lf 1062963871201722388) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 963886881576763476) (lf 270351) (lf 270351)) (node (lf 114912455614601) (lf 7600878308063751618604) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860028488) (lf 9002677715489687502856) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3227943) (lf 134154378182692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 1098999263142838320) (lf 2617319431)) (node (lf 59926403964941) (lf 7600959357463881646096) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410819158163) (lf 900819986133090358) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566579) (lf 76969840869388) (lf 8389566579) (lf 8389566579))) (node (node (lf 1140973575) (lf 107214866432024) (lf 120960238452796) (lf 1140973575)) (node (lf 7852236837) (lf 1135007169977434136) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029675162) (lf 119854284357708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1062930883167944724) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 927848737299611694) (lf 120960372670546) (lf 1237015)) (node (lf 1663171) (lf 1135007169977434140) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 14966784056) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 11408850980) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 954857684640301100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726059) (lf 9002812823478508863496) (lf 15906726059) (lf 15906726059)) (node (lf 3408183) (lf 7305793449980110340134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 9002902918560800620594) (lf 40133852209157)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 900822185156345914) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1117027414004498644) (lf 8707691942095406694412) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1187857) (lf 136350381572120) (lf 8707773037675025088580) (lf 1187857)) (node (lf 828762948696850582) (lf 136347495530520) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057741) (lf 8265123246295321624660) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792886373586534460) (lf 936846588960456724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345598996) (lf 1135007172595253302) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 119852807847964) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 945866978798223434) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 1098976173398310948) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 981863889643962384) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 9150548925446248644652) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824868412175078228012) (lf 936859782294880264) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342661) (lf 801734196187250730) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 1062950674377408560) (lf 1204359)) (node (lf 15570616456) (lf 7822194185559232315408) (lf 15570616456) (lf 15570616456)) (node (lf 8191291231262545068174) (lf 8264979110216524578862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1076488969238724782) (lf 936830095748923404) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403029131) (lf 819734300642795536) (lf 108863999754296) (lf 10403029131)) (node (lf 3959873587) (lf 94563100622872) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 981894675969966152) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 111060070252556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936836693155217544) (lf 13087146012) (lf 990906280519106630) (lf 936836693155217544)) (node (lf 102816283967642) (lf 1135043453861691416) (lf 102816283967642) (lf 102816283967642)) (node (lf 778319) (lf 1044909887320743944) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 8117450179329202356244) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 116561319460940) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 136347495825436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 630578717038575624) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 1098986069003108388) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 13556596784) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 819734302119346192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033483997203) (lf 9298113871936450363438) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577896691) (lf 936839991353720844) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 4496523288) (lf 9003074058645175894072) (lf 42334217805837)) (node (lf 4094058517) (lf 981880382318559256) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357961242) (lf 954876376337989708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 8707854071681992327180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946329107) (lf 94565516541987) (lf 134153975529546) (lf 1946329107)) (node (lf 17248493729) (lf 954858784151683100) (lf 17248493729) (lf 17248493729)) (node (lf 843877) (lf 945847187588923430) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 127553281785876) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 1135023667417153620) (lf 778267) (lf 778267)) (node (lf 128106595131529) (lf 8264961094718503436332) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 9127100424) (lf 15638241481) (lf 15638241481)) (node (lf 3244331) (lf 15838576676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 828760191998033970) (lf 10134560903)) (node (lf 33538393350157) (lf 9150485859658302554128) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206032956583854226) (lf 9298059833138968330294) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131093) (lf 9395634188) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301723147) (lf 13086851096) (lf 14764703804) (lf 5301723147)) (node (lf 11363716799950966112276) (lf 1008908577555300376) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53332555817045) (lf 1117015860944044108) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 882786895388868628) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 95668451278894) (lf 134155183489116) (lf 5838675991)) (node (lf 97926681115943860034904130) (lf 102262098051100) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 120952655151164) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 13959036964) (lf 3252619) (lf 3252619))) (node (node (lf 2214830097) (lf 1135043456478969976) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 94565516804140) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 9002839845076273135624) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 108862791794726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 127555295051826) (lf 9740205143286557491204)) (node (lf 91277957943849737030778894) (lf 95660598853656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319301) (lf 954865381221695546) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 114358605021196) (lf 8121147479) (lf 8121147479))) (node (node (lf 26940249612297) (lf 94560953065500) (lf 1062963874422947908) (lf 26940249612297)) (node (lf 1107986125593821334) (lf 1117005965339246616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51132995575837) (lf 8265123247394833252438) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719085) (lf 9002812830075578630164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 927848738104918074) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 138546787221532) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 115462680338514) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 1044936275599491108) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 1134986279256260624) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 9150593961442522431532) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135037413930598572) (lf 9002920909869565952008) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3260743) (lf 11408998442) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 491568) (lf 1597579)) (node (lf 1400875) (lf 774698308261478416) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 900815588086579246) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084186161) (lf 8707529812508821061644) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624270987) (lf 878304191582781456) (lf 9002920936257845018680) (lf 13624270987)) (node (lf 133602945163411) (lf 981879282806915096) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951430) (lf 1135017065582264392) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466164280) (lf 945870280353005580) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570453523) (lf 819749701120606252) (lf 120959567364166) (lf 5570453523)) (node (lf 4094124077) (lf 94563100622876) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 9396019212) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 108861583835156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 13087146060) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 40136939708425) (lf 783720898263105580) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 8559919828922833928200) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 13556596772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 129756331606064) (lf 10000343173)) (node (lf 26941055131685) (lf 8264961079325340647440) (lf 26941055131685) (lf 26941055131685)) (node (lf 102157552558725185994768402) (lf 9150593962542034059310) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 6789167508031340363788) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743109) (lf 94562496643096) (lf 13153894460) (lf 95117487743109)) (node (lf 7852154901) (lf 1135002771930857496) (lf 7852154901) (lf 7852154901)) (node (lf 121510733439131) (lf 981901273039798348) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 81367081975828) (lf 2056315) (lf 2056315))) (node (node (lf 5704458261) (lf 1116987276527599660) (lf 15570960488) (lf 5704458261)) (node (lf 2097312) (lf 1135002771930857500) (lf 2097312) (lf 2097312)) (node (lf 942115) (lf 11409285162) (lf 942115) (lf 942115)) (node (lf 8657969249) (lf 9003001981259928535060) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8560226109437932765320) (lf 837764093791649836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 8560054936911655288840) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 1062977062656868388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 882803388063383602) (lf 13355835527)) (node (lf 59927477723173) (lf 1008885487811264528) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158341) (lf 100063074943030) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 7231925394598193938444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956871) (lf 117658683621400) (lf 1062970465587003452) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 1008916274136809496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294605) (lf 1135043453861691468) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366109) (lf 990873288056373268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 878304194132918326) (lf 9003074078436385194076) (lf 14429642899)) (node (lf 97926681115943859833552900) (lf 963880277192015900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 945863680263340100) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 134148203610148) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 783705503086870544) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 927836088755142700) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 7453367386077380771848) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522875) (lf 1044949473900167206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490004103) (lf 3383707) (lf 9003056040948131495986) (lf 13490004103)) (node (lf 130853629149350) (lf 5100503064) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510330671253) (lf 1116994970222952506) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 936856484028383244) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035244966473436872712) (lf 107214597963804) (lf 127556503011396) (lf 10035244966473436872712)) (node (lf 66524279136281) (lf 116555749425176) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726983196) (lf 1008926170815397978) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513900345131228) (lf 7748461254658811691028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 116555749425180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 14093639762) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 111055640952868) (lf 3522833) (lf 3522833))) (node (node (lf 12282355879) (lf 900799095143366672) (lf 12282355879) (lf 12282355879)) (node (lf 43435743043599) (lf 9298276000423524368428) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554371768492) (lf 1062963870396416008) (lf 138554371768492) (lf 138554371768492)) (node (lf 3490121) (lf 8560199070791429079082) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 11945787440) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1116971880478375952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 8043600166933097791534) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 129751499767816) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 89619861536784) (lf 7453367412465659838520) (lf 1138699)) (node (lf 62125695688721) (lf 7516422168) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098995421161226388) (lf 9150593969139103825978) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 8707745985290935238668) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697043081) (lf 113262784528412) (lf 8707908145663846449220) (lf 114908697043081)) (node (lf 2039993) (lf 119854284357656) (lf 2039993) (lf 2039993)) (node (lf 123160135155924) (lf 9298276029010826690656) (lf 123160135155924) (lf 123160135155924)) (node (lf 1153060609204256988) (lf 114359141892116) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550627475) (lf 927851487487967304) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 1008926169741606940) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040927463) (lf 15570108511) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 134148203708452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3391835) (lf 13153894448) (lf 872488965)) (node (lf 129204361732267) (lf 7379481334988652527632) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912791167120) (lf 1008901980485681198) (lf 114912791167120) (lf 114912791167120)) (node (lf 13577380161132323209264) (lf 76969840771084) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1155085) (lf 981891930814890000) (lf 115461069619256) (lf 1155085)) (node (lf 1089973376418857106) (lf 819750793317302296) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 8265123239698251857992) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 1098992667683880972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 927836092177694764) (lf 990906280787542090) (lf 12013723795)) (node (lf 4094009373) (lf 94565516541980) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695200) (lf 1062930883168428052) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 8707773011286746021908) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 113262784806990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128106595147973) (lf 6863008545114027376684) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 7231790284410349322248) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 120960238452772) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882786900221427845) (lf 3211625) (lf 15838576688) (lf 882786900221427845)) (node (lf 24741897609229) (lf 8264979093723850162192) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092925651) (lf 7379535399074901999670) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 8707628891700623392780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 94567463469188) (lf 100059182293016) (lf 13556596796) (lf 94567463469188)) (node (lf 7852204069) (lf 1008906378532012056) (lf 7852204069) (lf 7852204069)) (node (lf 120410684874907) (lf 1008923970718318668) (lf 120410684874907) (lf 120410684874907)) (node (lf 114248065300118170422165562) (lf 114359141695508) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 116558232961156) (lf 900827139535339566) (lf 1062977069367787624) (lf 116558232961156)) (node (lf 680003) (lf 1008906378532012060) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 882803389875388466) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 828755793682972708) (lf 2105593) (lf 2105593))) (node (node (lf 1269911) (lf 123158389456992) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 8265042159511796252716) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 1062924286098276360) (lf 16040960235) (lf 16040960235)) (node (lf 3326257) (lf 801731997163995174) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1098976173398392882) (lf 1122313)) (node (lf 129753983303820) (lf 8265123208911926280208) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045589) (lf 1008906379606097974) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 7453313345080875483148) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222791) (lf 10939662360) (lf 936859786321412164) (lf 11745222791)) (node (lf 135802102669479) (lf 117653516156952) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767885) (lf 9150593980134220103758) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658419772) (lf 801722101559345172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759285257) (lf 100066497790006) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 113254932774940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 1062957271447494724) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 990889780730806308) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 927820693310210064) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 9298113870836938735660) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792233005) (lf 9002893888271801679880) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227973) (lf 114360618188842) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 114361557778480) (lf 1335429)) (node (lf 15637880969) (lf 7379472327789397770256) (lf 15637880969) (lf 15637880969)) (node (lf 131405532717255) (lf 9297978763947629002798) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 666609713886167052) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033385995) (lf 878296495001272336) (lf 8707746009480191049784) (lf 5033385995)) (node (lf 11216124826914795126800) (lf 819749693805658136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426781003847) (lf 927851479636213832) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 8560181039900245147660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7674566190327676371080) (lf 123151745048604) (lf 111063962566726) (lf 7674566190327676371080)) (node (lf 94902964506261946789871642) (lf 1135030259721961496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 945830694914506760) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 7305793440084505690132) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 109964249923656) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 123152819290140) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 1062970465587028060) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 990899676335603748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 945864778902454320) (lf 1409392645)) (node (lf 129205167055019) (lf 9150368766067990708240) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 8265096203806836424750) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 9395535884) (lf 8255332435) (lf 8255332435))) (node (node (lf 42333143965709) (lf 1116999919636250640) (lf 129754720993336) (lf 42333143965709)) (node (lf 3825623061) (lf 927837185984806936) (lf 3825623061) (lf 3825623061)) (node (lf 67626072694859) (lf 1117002666804641864) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185273) (lf 127552744914956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161436819) (lf 1008900885470511148) (lf 120959835799626) (lf 14161436819)) (node (lf 516155) (lf 837765192095219740) (lf 516155) (lf 516155)) (node (lf 1013431976714698912) (lf 778276) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1153058960071049438) (lf 1098992668220751892) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 778273) (lf 981901280086278228) (lf 778273) (lf 778273)) (node (lf 128106595147913) (lf 7822239236948668891180) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 801715503818375176) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 14093533220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 1062977062656868400) (lf 4764803079)) (node (lf 33538393350181) (lf 7896107262643771342864) (lf 33538393350181) (lf 33538393350181)) (node (lf 133605092909203) (lf 8265042165009354391606) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 882782497342357516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 5100560408) (lf 127557308317756) (lf 3154255887)) (node (lf 7852236821) (lf 900822184887795736) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956933029609626) (lf 1117012562409111628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 1098959680723779604) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 963877534318641198) (lf 134154512400466) (lf 1677910035)) (node (lf 1728707) (lf 900822184887795740) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 107758515421244) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 101158828245028) (lf 3195139) (lf 3195139))) (node (node (lf 999887088542466190) (lf 136350381572208) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 99740291179273090748661770) (lf 963864884029259820) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 828737102253850632) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 936856485773213734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3244411) (lf 13960101938) (lf 40133852274697)) (node (lf 26941189349415) (lf 1116971880479064080) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785989) (lf 8265042167208377647162) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041812513980628) (lf 9002839847275296391180) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175854093) (lf 136352529055768) (lf 13960249412) (lf 26939175854093)) (node (lf 1107986675685277862) (lf 138546787221528) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555702301) (lf 9298167936022699835476) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245805) (lf 97866467393556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428896601853558792) (lf 1135014320695902262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 47834058006599) (lf 123151745384476) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 13556768842) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 101159096746020) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 1008885487810838544) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 981879284283686956) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 111059801817096) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162439) (lf 936849888971784234) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 1098979471933243440) (lf 1597575)) (node (lf 127555698213000) (lf 7895981161854204739600) (lf 127555698213000) (lf 127555698213000)) (node (lf 8781650092566125297806) (lf 837765195719196718) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 7748299120674179547148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 819744752043212816) (lf 9002902921859335503928) (lf 11476770955)) (node (lf 3691405331) (lf 927836086473162776) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164807) (lf 1008916274136842312) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 8117477196528920117260) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 136350381572124) (lf 1044949476047650886) (lf 1204243)) (node (lf 137451504287914) (lf 783720896249823260) (lf 137451504287914) (lf 137451504287914)) (node (lf 1843423) (lf 1062924286098661384) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 8560172037099036901396) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 117660831105100) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 1135043453861691420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 114362497417252) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 1062960569982206000) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 7600878292670588829712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227757748243) (lf 8265105211006091182126) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846332147) (lf 8560036924712169029644) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017446539126980612) (lf 13086457880) (lf 891820483057057852) (lf 81000834017446539126980612)) (node (lf 7852236851) (lf 1008901980485435416) (lf 7852236851) (lf 7852236851)) (node (lf 104576584825608357357895706) (lf 963883575726948428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 8707908114877520871436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946361877) (lf 94568939651116) (lf 8707854105766852788298) (lf 1946361877)) (node (lf 1507488) (lf 1008901980485435420) (lf 1507488) (lf 1507488)) (node (lf 876645) (lf 11140849702) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 129752305074196) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 981902379597906006) (lf 188431) (lf 188431)) (node (lf 128107132035209) (lf 819749697698054188) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 1098953083654012936) (lf 16712016073) (lf 16712016073)) (node (lf 3309867) (lf 16375513124) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 936849889508655154) (lf 11208302727)) (node (lf 59927477755949) (lf 9298059812248247402512) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 954863182198439990) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 990868890009862156) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301723143) (lf 113262784528408) (lf 15570108476) (lf 5301723143)) (node (lf 1499191) (lf 102262098051096) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 1135030259721961548) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 891794094777827348) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 107214061568046) (lf 129757942218856) (lf 3691175955)) (node (lf 97926090784102505085681668) (lf 1116994970222805020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 891820484734795844) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 393252) (lf 3260675) (lf 3260675))) (node (node (lf 6509830173) (lf 1135043458626453624) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 1116987273641558060) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 882780298319200264) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 936859784308146214) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143287027277830) (lf 3506557) (lf 129754318340146) (lf 9740205143287027277830)) (node (lf 96218744414351) (lf 100059182235672) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 981886979388571706) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 9395732492) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 94568939094044) (lf 1098992671441977412) (lf 10035172900632860393480)) (node (lf 1515577) (lf 963886874261880856) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 1008923971792142422) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 828743699323617300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378259) (lf 954870335869190202) (lf 1946378259) (lf 1946378259)) (node (lf 47834057990151) (lf 1008919572671741980) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 1704031) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 1062950674377408548) (lf 3440913) (lf 3440913))) (node (node (lf 10847144912193109418018) (lf 774698303697944592) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12249124504285601103884) (lf 9298167914032467279916) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307833233580) (lf 13959757832) (lf 130307833233580) (lf 130307833233580)) (node (lf 3293511) (lf 1062942977796046890) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 120952453562416) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9150359758868735950864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858284177) (lf 7822320302841473335342) (lf 114912858284177) (lf 114912858284177)) (node (lf 70926084153393) (lf 9002677717688710758412) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11476885643) (lf 900827137522073616) (lf 13960151096) (lf 11476885643)) (node (lf 133603213598867) (lf 1008900880973791256) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 8265069196502723313736) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259417144) (lf 13959790604) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 878301994438541356) (lf 127556637229126) (lf 10134659219)) (node (lf 4094124061) (lf 927836086473162780) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 81370236190740) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 8707754996888236507156) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 136352529055820) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 8707493781512778776584) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 990902974870536228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 14093533232) (lf 13221568645)) (node (lf 33538393350187) (lf 819734304535265296) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438002440724053245970) (lf 9298167915131978907694) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 765688906493804556) (lf 16577880243) (lf 16577880243))) (node (node (lf 774698310208405636) (lf 107213926793240) (lf 1062957271447273532) (lf 774698310208405636)) (node (lf 4094107685) (lf 837769590141796376) (lf 4094107685) (lf 4094107685)) (node (lf 138003542139083) (lf 1008922871206674508) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 801722100888141844) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704491029) (lf 1116999921515298860) (lf 15839395948) (lf 5704491029)) (node (lf 17181376672) (lf 837769590141796380) (lf 17181376672) (lf 17181376672)) (node (lf 106994141370981130044981282) (lf 107758515421232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 8707908119275567382548) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 119859854573658) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 8264979109117012951084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 828737101985349640) (lf 7315742763) (lf 7315742763)) (node (lf 3178801) (lf 1099005860212703268) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 114361155158066) (lf 11208417415)) (node (lf 59926403915789) (lf 79172354015248) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 1116992771199696950) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 936846588423585804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745239183) (lf 117660831105048) (lf 1098999263142838332) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 109958679560216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 8265096221399022469198) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 1044916484390125588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 107214598144054) (lf 9003074085033454960744) (lf 12282159239)) (node (lf 125908377215173) (lf 1008916274136809500) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 13153894463) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 828760191729549348) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 819734300642705424) (lf 1319057) (lf 1319057)) (node (lf 51132458688581) (lf 9150512896649229615148) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722662989) (lf 936856483759947784) (lf 62129722662989) (lf 62129722662989)) (node (lf 3350935) (lf 1062963872409681958) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 9003074055346641010738) (lf 9731907717)) (node (lf 130853629149326) (lf 116553869918232) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705007206549) (lf 1135009369000869946) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 7748515293456293724172) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035244966473436856328) (lf 102265520603164) (lf 129755526299716) (lf 10035244966473436856328)) (node (lf 8120639513) (lf 1117009263874179096) (lf 8120639513) (lf 8120639513)) (node (lf 123709890978005) (lf 9150593986731289870426) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606975724) (lf 101165002326036) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3959644179) (lf 107214866874426) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 1117009263874179100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099008067021611204) (lf 990907373118521426) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375385) (lf 13959135268) (lf 3375385) (lf 3375385))) (node (node (lf 11745419399) (lf 79169937702928) (lf 11745419399) (lf 11745419399)) (node (lf 12322920488879339946054) (lf 6863008546213539004462) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 1098992667415445512) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 1044949474168602666) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p30128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c299410f81c2043a7cacf950ade15ac8854f959f26159c7ca51f78ab619642f942df86620b7a8fac7630fc947ce0168358a2cf0d2c02e80eb072d0a760119167053a0bc28f8d0ef07de3a7a8f7c87d0f7147b62878527033e47ae41891e990e61e328f3c6cb0d92156a8f2c1df0193037c08940c5818a002c06451e381320f6a8f0d1e121ea475c87351e1a3c20f8c1f08ea4a3c344ac1f78e92a3bf174c1ed83d700361b442ad51dd836603ea8edc34b03be044c02e80e1072d04560ef8114a3b305f425b51d787d20f8473e517d8a3a03ac8be51d581320f728e9c6d1089613328e8cddf1bfa0fbc6cc51cfa39e43d41f68ea4a39f0fac1f88e7ca39b3a848a183ef21e1472e2b985cb0bed20de41c8836a393077c08951c7808245fc01151c58d8a060c18851c3808a0d9a8e0c1e3067d46fe322812f054946f606f91bb83be04328dcc6350ab619fc33651b78b0a01441bf51b3a02e46b603991a58f421d8e4368762a34301040a041f383e642b42ba91ae8d7707843a48423230d07ce0f98f728d6f1aec39086b69a9b08ec063484f903a21f43bf4847a2e21f8a3ffc5470a820eb41c9475d87c642623a8c107213d1d361ac864d8bda1f9c206c85f109d07ce8d0855d0af215f48578f73211a0d0401c864d03e61d343d087a5081a1d443ae853b108e1fac1ac85dd0b4d1d367b9857d211a00e42ae90171ee615e43a690ae83e719347b9857d211a00e40f28579215e15742a3854107320e6c1d0909f212a374c02c8393080a42642de840d03e61d3612e90828c9b3dcc2be908d00720d042bc90af0aba1d343ff8359073219323ffcf730af242bc8d6857d211a00e42ae87ef8fd61d743d290168e9b0f841f79099013239aa206c7a50eba1fac3cf874d0fde3dcc2be908d00720d042ba90ad0aba151c2a187ff1dfe10341ac83e107de4264735909f008203040838dd307b60fe420290950b02013c1be440d8afa42342ba90ad0a92151c2a08d4d07320e6c1d0909f212a374c02c8393007a1034011917f021602123ffc7a50eba1fac3cf874d0ffe3dcc2be908d00720d042ba90ad0aba151c2a091b321320f841ac839907360e8484f90951ba601641c983f9079e022c735803b234946ce2be908d0a8e150c8db91b307b946de7b9857d211a00e41a08575215a15742a3854106b60e641cd83a1213e42546e9840500b20e4a8d9c45f08ca42ac25c90a6a35f3dcc8d0d0b1059a420a3aac68d02c60bc2326c64d2132028c04c8ff11cd61d541238f728eab193484c91b70fd61d743d2855d235d19368dc83410aba1504043801d002646843f187e70e9a1d543ff883d109e46cc85685730aea3dcc85790b103ca46b42de85ed079e19341fc853f07260dc484a51b3a37246843f1874d0ffe0d042a08087003a004c1cd909507260fe41e785c51fe2025c7358f732366094480851b38aba46ca8dcc033005a46e28d0c3410aba1504043801d0026468485885790aea42bc8568f730b7a0e6c8d6909507260fe41e787ff0e9a1e7c80b51a1868215741ae8457234146e684f8dd3234e39aa8dbc3410aba151400e8019013239ac019835d08ae46dc84a839b215a15d4858846308ba42ac85384b908a946de2a0801d00260e4c202909ea36b1ffc43587e2a3671fac3ae87a5202e3dca8d8cdd301e640428d7c0991cd600cc0518ff103d207cc7b951ad8492097c7f880971cd546ae009800b010946a63ff886b0f3d469e009800b234b041c04251a1a3423bfc8d1c0190016050a8d0c56d006e11a41ae519f8d1a058c250519d83ae06f4292879510fa20ba8cdc2d1216146663ff886b0ed5465e35186a90e5d46560218366a327055433a817123231a7c8c7c787107221a28c6c1c303820a0439582f2a3170cc40a9867705c21a7c8c4c7cb10fa21820a5c6cd099905160a5800d0289461e28b8532a3070d348c15185a2fe05028c1c5d701460f6a8c0c53b0b4d45fe090811f039d45f630984168e0f1474309841a8e0b1c1438f8706a10f07c484347b18a3a105a3afc75f0f6145ee3d787f7905a1fda8bcc86b0ffd45c63a687ee902f0d248b847b390d61eca3acc759102d45de3a88846a2eb15dc8ba47f18ea21fc2426c5ed0ffe21ac42647ab90da1eaa8bac34907620d9a8b9c5750aee3e528b8c57d09020daa401c75d100545be39c869a8f5321ac3d4516d81fe45ae41a916990b21de22fec15d02c2008a2fcc5fd0a8617e28b3c15f02b6008a723c123054919c603d807f004519ae33885450cd538ee7238e3b04be3faa723c25304a208f472350b99f6a3d5c12c8e2ea1373f047ae82591c65423e12f82531cb5421e091863b0549417e82f909b07de421a82fc3e907c6423a82dc3ef217141561cd83a11bd1405e0f281f2853707b42a6829b040d0ac680b82b120a90aae8b3905b05560afc7b1505ba0be0ab47bf42b185623e1c1569066a02f416c16182ab057e3db27b0d01705860afc7ae42b185620b1c7b05055a0aa416e82d82b7059a3d7a82dcf790566416a80bcf4f059a405a82acf6f20aa0aec8425167a0ae3dc41599080a2cb016c02f81cea2c71c9438f818f09993d16021836a9b2b01040a44d939b2a364c013802b1c19364e6ca8da10062364a6cac029005e00d46ca424b8496095c12e8f44a2c3458475883ed22a545861f783eb1d59) (ReplayFast.packedGroup 6 0x3f274dc75b105d01560ee80b122da49ba029c05300aa073a003c0070f29217607d86250efb1df442e48858706128a441cf530ada3d72440c0e304f521fe42886248fbb1f7441d487d825e1914153487b801200540a448738af247da438c50f23391d361a0874c90df075c8f6486d805646ca292c73b0a4921ae17e918a90cb473c8e645178a2e493a42fc3e9242921661f7921290af00b474d4839866648aa3dcc1ed0f7120b61a0920e901f0d048f947e18b8a47ea1e9c51123b10dfe1a691de844307a4110421f83d2087a1a2c34507a50de61a1837885c30d0c1bf41fb86620b820f3c1e703f507de0f381f683f3079c0fc4273866609ca1e7c345079d0b8e19882e285bb0cc416e42db86620b6a13ac33304e90d661a0835886ab0d041aa435d86820d7221fc347087d0dee1a1837a86fb0d0c1be438186860e0221dc3470875110e1a38442887b0d1c21e44b38a2212ca25bc511096d100628a84008f1b1f843c647dd8fc21f723e9c7e10fa51df63f0877c837b20e40de479190721e423fec839101d1dee41c877a8fbf20e43fe478790721e1a3e3c7df0f8d1e9e3ef87a68ee71f7c3b947698fbe1da2003c82d000d1dc6416877090a3216442b480d90b220323ddc8590f75206e432881a903f219440f484390e621c2413c873104d20664398818900f21cc40347d790e61f5a3e4c8730f911e7643e879c8eb721f43ad482590fa209240ec87d1039202643e88088fab21f43ea47cb90fa1f2a415c85110551b1e42f86c6830b217c0c2480190be20023e1c85f0f851dbe42f876e8f8321b43e0479990d61e623a5c86b0e95204e43588128e3b220438e4841910a1c7241fc8830e3920f643f871c8f3b21ec38e46c790de1b1a29fc8410a7d1e6e41f853e8f3320f429f4795908614fa0dec79b03791e363ce81bc8f131e640de475b8f2a06f20c2c7890309001e3ad80068eaf1d5c00347538ea6001a3a7c74f000d1d2e3a580068a4f075c2878527106221cc3c6817b034221c436086e9105e21f43ea82bd062149c6022847d06d50c3e197830e86230cbc1884313865e0c4a25ac5110969124e2898492892b144c24a43ff8a2a0ffa201c51508050f361a283cc87a30d141e843cb868a0f2a220c347088149be28785248a43143c29045238a1e148a92cc34924b1495e28c9256829714640a54f4586923d1291ac34f246949b60ee9204a4231714908520983be48228eac34d23a91ffe02c87fea38b0cbc8e251e3869a478a8dbc343236d470e1a491c2a32b0d248ca51d38a32474a20dc51d083508d60f78234846707bc119526b869a3d121b4c34906d10d9e1a4836689931464264436586920d921b5c34906d50d8e1a4836287b30d341ec43d7869a0f5a723c1f11c8d105628e84148827147420944198a3a1062228c34f08a1081e0f68206846f07bc11b42a183e20a82152c1f105490e561a58394894b146c25244a38a36128a250c51b09410aa60f882a8854707c415142a783e20a9a11cc1ef04710e5e1a5839687270d2c1c9438f86960e3a1c8c34b07210f6e1a683da87bb0d341ee4455869e115224ec51b0939127e28d849e8a63145c29844d18a321342266c5190999132e28c84ca899f1464267452f8a2e14ba929c34b24a5489e0f79226a33f146c8cf51bf83e246fa8bac04322e9205e0228816a4d315d4334526783be0cfa932c16d24c720cc3c1c8650f0549860928148a4bf191417a47978f2e06f292ec03706b5496e2a68668904720e441147cf90ca1f3a92cc57b06d5495e0c6814aa4ab015c03183bea4a7018c2cb8396a4a3039c071802286b70d041ad524f8a0a14c2926d24d08c21174789524d9e6211a487c4453869e114a925c17b0341492639d84eb247a491e0eb883b03421e4e3f08792a48b1b3c18b5243a3ba067a294c50f0a514906287873b0a4a1a5c91fc83310c72194431523d8a1e075c275852488a71914229523b869e0d2424352398a361a241c484a2a08340b4771845f2081114e0978452a46f2bb405789f2a46b049422a45959f5e11647c645918b2a16443975233869e049422952318d9e0c62917c743067548b61a78452909321243b3c82d0ecd48ae0678272a4531b3c18d52278bae028c11b52258e66194437452238ac616a2910c27d243f1844306855a86af0d041ab521d83d20224110521b87860efc2058396a433292c5ac80ad17853ad675a90fd073e438a75ac3a1073a447a74bce6b02ce3862741c2fb15d939ee73d8e971d060f8475a4e979cf63a5c1ef8e869d370e842b1835a9d2f0f9473dce9b1d2e0fac73d52178e4e1c7c35c521587ce0f8c88252138066483a908c1e901220882907c56906b91fae41687eaa38304fc0d047b98ae616348f344178a2e108407084168f6b1d248e047798e861c0a33cc1dd0e7a143c3038333019e0c24417883510fa21643ca87b910f61de442b827104e603ec07e86250c4e08742c1804d0112009c2df855f04421edc3da882d10be1d6c42087ad000e14fc0fd81570cf206f438e81750d7a0c6a906c7492417078c19e42718c0e0ccc14380cf04e1482606f8110a40f1d0c19e52058a1e1cf4293520383be0cf2900c7b30f3d47fe8f3873f0e5d47f60f080c88a671d2429946a78d4e1abc39751fb8122087a8fcd1f90bc6179466b51f997a617845fb45338a2e)) (q (ReplayFast.packedGroup 6 0x47562e591d4a7af15dc1d891c2a7ab02149e9c01301814f462bb9270a79f10148c153cd8b020de29e5c4b923a94f2602c8394a78f022c05c53c58afa11ec7a253c38b9617ca9e0c03f06cd4efe2bb8f448bd310342f453bd8c760a8a9ddc47f02891dbe3b787a2a77315d433653b78c721bec33742e1873e160402782e0a76b162c1ca443f8c66047421f53b388f249821dac03f076a0d9a9d8c03f06d54ebe31c9234a657181c99553ad865e1b043ce53ab83de07b413e4643889e129231fc6430c7d0b7633b829505f60b729d4c6c10dd54e9e77d90a505a23dc29d2c57d23294e8e32e8665243d4e8613f8281044e08042ad539f83861ec29cec5cd0be54c7e0ee80d1263e14a2386c0d110422074406882f08061c349c1539b83b64e660b68783106614a29cbc18f0db213329cac73f0cc21ad29c9c7450d694e460ed806f25a54e3e06d80dd004505e6055817903454e360bd86c106214e2e0f1852ea713135c1e39126a30f109c8c3538783aa20bc41a875b22d2064407b538583ba4ad29c1c1dd0a514e0633d815903f54dfe0ef9375860e4dd29bec32d064a2f029bdc1550cea124a3ecc7cf0fb14de627c8878a6ef473437653758e8e0cfa43cc32510f14dce419883510c6214434f87170c411f4e294936d0fa620ea8e3c09703de471a9b8c097018d4da69b491f917e54dbe17e90eaa6db0bf40a9867703f54dae9b58e4b04a638929b5c25f04b23d3a7bbce6d04a23dda9b4d1f91a0a179c6695367978e2a7c5f98bb50b4621aa70cc1990336386285cd0b926cb4d9412f82531ca94d9682382511d614d8e2f186eca6c3058c252535f8d7e47629aec6750d354d5e1b7911ea26f054c0aa8bb0a1d7054c9ab412d9cf6217c87583ef226d04a60968129039d44ce8998eb107c643fa9adc5e50bc22ff25c6c4ed09de135c5c65161a2c243ea9acc4ed09de139c5c053578e764a9e0ed92a6a6ab03b406252d780de4b5a9a9c61301d610629a8cf511c9a091c7f2530982b24c229a7c3a9074e086a9a6d31905614d2e04b9346a693020c08953478b9a08d2941c6c525054d16240866ca68718ec33652bb81a2075495d9341a2d603ea8b1c71f22c54a7e0ee929f01f94cfe01d80bea67b11142504e9b8a1e055474d8528a67705ec19781d52676067407780f30f121e0c0b4533b8f1e1e2c3c1875b01e205a2991d32303120a8299cc5790cd14cde02681e6a617184c9855323a37e4c8c15153358e9214c2999c1a1036205a2998c13703a60682997c1d725754cb635f86eaa6570a1c312532982e24c9e3c387d0a50f4a1c0d35301a6020682992d325172213e466a532589e213b45b953238c861332990c03d01094c7e200931d901a20d298dc29523894b0614392c0a633048c150531782c6128a98ad1cd0dd1476639b91d8a62707fc1405311a4a20a02987c34f069a132a986c29520094c2e0758280a61319ec16f5307802a050279ec657027e3cf23c0c78103394ab6956880aa60b0c0419f87210e464ac2981c79303454c063c887daa5ff181c0fa883890f305ec360887903454bf60b992a58eee03da43fc5e305121cdc93692a5106a1c4c43f452789e2149a958c1fd050207341795163831e4ac48b152fb888a467a8f9c22302ef03ac8f94135826a05da97cc2f92551086603381f50b36086297bc04324b14bd686d8f0908d242f2979d1cd24dd4bc60e48112a5df00fc1b252ed8b260e52968c1d702724b4491e52eb86a643ba974c123028d4b9e2a185510cd90a661148298a5cb207c41952e388f2052a413c82710614ad606880faa5134a24111833d037e070c95a52e183860cf296fc1c3066d4b7640e92db905e14a214cc29900454b6641b926e862705ec1928312a5af054c0b852d583be481a969c52925a3498c0b952c78c0e033c417883523de45a44288271258e03ea967c7210e4e1c0a966c3e320554b2e342872e8c130f1c3048400a5931b4c18c863f8c7e1cba963c24d0c494b168bb87a0a5871b5c18d52c18c0e20bc41a91ef10a209c4312821d0bb609a295fc6cd0a021c0a42ec0cf0c0e217295ec26101894aee27892b98e6e49ba944c2230e3e1c8c18d81c925114ade0a591bf246119e61438678a56b4a24959c72906350c4e3608312a56346fc18c42338b9a08ca957c7fd107d4ab640f8494a55701bc07e476da2ee1db290ad2150c494aa60ee806f254f14a49318170a54b1cf48e7926ca547019c0fa82148eef1e0c3bb52a1834647a44188522a53f45ac294529d8d8a0f1c25b529b844e17623bec77d01f54a662789294a52f1b64268417782ee068294ac1d7051202b49369279106a06cc8b480faa52702f405d8022a5230dbc33d8159092949de3029276a51f0104060528d81ba044a945c3db23c14a26111827ea50f1e3c3c1816c8f2f47a43cb48798dd61e4e3c98878a50b060c3628312a507060c25b52818af60d8a93fc597072949e60eb92788c531cac25146238c521c34311527d83ae49ba93dc0df04fd49e693691eb034549de0688400a4eb05ec0d15273834647ac9374781a3d21e02927c423245707848c35215a3f614a2909c36f0745483e93791fb906e216a8fbc77d01f947ce309827ea083493482051ed8aee0d8a8efc7590fd1476693791cf8dd647364218830a33b49b48b580fca3171e74417516d819e) (ReplayFast.packedGroup 6 0x534e3588bf8a91b021c05b537d8e7219dc42ac6210d3e218c42a4fa381be09ea7bec8351ce7214431040c38e460ce42cd85431f6a030c12b824329b23d2404b823504f20854a708f7e9c5739cc1f08e708187186c2cd854317aa4df47d1857d1efa534c04f821501865234a6f8e299c563e241f48e289c570fbc1f08e2aa91b3e2c1f78e2c81871ca401d94e5012e4b540614fa3a6fa2f542cd85430e521c8c37f857f17f63e0436f8fad29be3e8c1f48e3300865394a46809729c208529becbd50a864df42be94e31efb3dec1f783e11c4e3df4a6e8f7ea6fb1ca439186ff26fa3e02a74c3e31cf1027e2a285430a821ca404f82e5054a00540c3820704f20c6aa71d4e3178152363948043291a5392a73c1bf03920432440c61511020f6aa72c31b0316031aa71c31f164d5386083933ea9bf1ca4203942f07b5537620391e2a9b701641c954d3a9a62feaa6cd4d904ae095471854d99c4e09647c247ff88161ffaa6bc5bd0e99523613c948ca9a70cac593409f8e520c5c18c8279013e08d29becb2726fa2fea9d0d21f27414b4e0ed92d29d37076c74d531381ce4c4a42ec28710b94b1e14492c6853b155c14e474d8ad21d321c5c68507154f8e2af93e2a6bf13649af53638e6a4d8a96bc1d925ad3cf627b8f3c8a4f0c8429354b58b0e52d246fc1d711bd4d060ee9340a93b136ca4e541580625052a4ac5632929518e01994628bdb15a42f6460981b2182294ec18325394a6619692988a4b143c29254d18ae2534aa57c24d29a14ede23893b682bf057ca5754d5805651f26cbc0391b2d190e3428642a71b0c949c645178e82145a42cc34110b1215e1a088568fc307a43f0534b84c24d2a9d7c479275d534e01c83589faf16042c18fd29f9f0e642d385810b063f5c7e983a91f9e0f8c1ac4ff3849e08f47f954818ac65202a68c0890b7e087aa67c4b907b90e2e2ac85570bfa008c1c584a2a99b45fc0a453178d1a4c5aa65c5870b121cba1dac577076953262bb9194a98f19dc16f54c584465162a61c097012609faa60d26f263a100aa5fc73d0bc24ddc99754bd8032003408480c0a977455ca079120a973153c2a385b8a96f01841c854b58b8e15cc2ad54b38b1e0e4aa58c05d039d52be10182f2a95b40e483ecdf701e63a7a838d0711dde0acc764507185960ad47b2506d87363e5a7a0c58303f13c8679082b905a241c2790cf2f05763bb2775ceeb05760ae47904eeb9dd60b448364ef19e8241f41688ef09e830aec15c8f408a3b147407081ce91bf136c93748dd91ba237c2ad4cf98a1e144c67c4b7f951204f45bf54ab83b2076c53542d5852a0b52a54c60b0ab54d0614380cf268249b2a53c0d10c0a100a99ac1e32669529605091a589820f72038c03101e650548d28070a947025c11b54a18e7e1ac2a4fc4d724d952760be9498a937075c0d0549983ae068aa4bc73b26b94b7639d81db25ba4deaa4ac39b24b9524e13080c2a92318ec334548f8fee1e929f8c02927e1523604b8234a9171da43fc544b88b20f7ca2554898af64652679c65519e5521e00c8140a90b0134436548382460502392c0310aca094480b41c58e4a071419e54818742203aa3fc583009a07e2a3ec565202d1f961d087e4a8f718ec23f941e88731d2c21c8798a8f32dcc26d8cd4a53f034494f5477808a4962a3ac63b28e7048c15354718df61422a37c0510b0a0df23abc7590ead51b691f869ea8d715ec938546987664f0206bc63b054d035606a80d70e95519e431869ea8cb00e43f7835ca8c70fb41ae4af78a362bdaa30c73d24da47ee8fd8626a8bf009c079825127ba01e2a2ec26f03f1516e2e583d6a8b31b640c7831aa4ff018c93f5457a47e1a6a14dc2e505360a92a2ac05103f1504e04583e72825514e3eb83109b5f36bc15d82bd1b4136be6d282d11b5d51462f9854b0b92171c3539416a89f162c1c95443a886513a9efd3df0875513e01f80451b55513636684c8a89712a465e54498b9a17daa23c5cb07b5510ea2182d1007e36d2a22c5d707b9510e01f8e08a883022c1f480b6a87f0aec77943cf811616f41e7543d8b020e7c027837ca43b16fc126921ca8771b3c37f54398b064cdaa1bc581073e16a2a1ac421072550ce3d59016879f0fa41e7543185ca0a928acd15905a23ecaa17c0a101460c6a9b0c68d26c150b62a18541080a0e4ca15c01307b550a61c7839700b20f0a426c08b0b7a0fa442683ce9b2f00c40158d968f5b1f0c3d654278032031a3d5c7ab0f41509600c80c2a84700ec0635421823a18cc220541f8df615e433745ed87c216f42f653b78af24edaa0ec8630d41506e1d585b8a7ab00ec9ea5419801a006406054178ae616e2a0ac25f202d504e25483d0a82301cc42485a6a81f16042d3540da2f20f3aa05c639245947d6016835b23ea01caa04c26b04c6173411c52238fee1e523f2c02d0fda1f943b4917700ea0bf491153f9804e4fe2a03c7cf0f1150162a585f2a80705549ae9401a31e05b29ffc28716694ff62e591e2a7f715e437d8666a7f303cc03953f78aa219a29fac639024a11e491653f38bba1e629f8c04f02ce01d29f7c2a3054215349f6c015040d4fae04b8238a7d3022405b53e78a96081a9f2c5d7014608e29f1c61b0b4d4f862a583daa7bf1d643fa53dda34a405a9edc59700c6081a9ecc013040d))) (q (q (ReplayFast.packedGroup 6 0x540ca778eb90c2618742cd8e988f5f109c069c55d00e215dc6cb90170f461f0c730861d0b66166c39185ff1ffa184ca8194ef1be21fdc10887b5067e07d40e887af0516286c294882f23de47c480b87a50ee21dbc05b80d304e91ebe14387af23a22e723fbc5330fed37c63098d991cfa1ebc1ce8df11d153ff62a185410c2a09b483e828a9cc301c42ba8e61041e3ae47ecd14b058e428a730c0710b66166c730928b0c26540ca7787391d723a6690687f69cc3157403885771b2e405c3d187c30a8615046fe94eb21ea283c145839d04da446430a8df1881e478450840718a86157403891ab1be2186c7308031282a1e7c3d287b30f5245e43b88e99084e0fe43098407079e08d47fe94af04de3f641048eb98f6a10b274cc61b2356150c7428613046a3ffc04494af050e09bc05b8fdd07de015c7d090f29d0b150c2a0861529b609b488b94af1ffe09e4a2a8fdc9cc3186c8d585450a861574751928b07f2184c20382351d3239140488e850afa00fc75c8085002a015c1098301054a0aec7304e858b7a55a4742879f07c25032945d20d085537c689f8d9da41a10b2435c5430aba43d4945835880e3150c2ae854104360854180830703ea558430e861b2aca1e7c3d187b322f21f0c6ce8dbd0c2a081ca8294ef07f201241e780712aae540a038c61b0c3a1574203886b00e237c26dec26d04f20a2ca5780f31b7936760fa8d9d1d465434ab586132aa9558610a81f504360c1c18095611c163adc07989db1416287cab6c73910d5558610d83072ada5434ab085a329dd55b6a759147141e168c50f554ba02e1e7c3d48399224255b4883954b27d155b67a08fe0aad7109c7515569a02e505401c8e84aacf00540425565a02e50540158d9ca9ff52bc3f0821f29fe3a62ab1c02b0062367a900d415240252baab0c613042a07fca5984271bfa451c1cf91189fef093c129823d1fed557e5508a1d176e2fe414681d926da054c3e087d10f421e1c80b802b006a05a2952caa100de076417b8301176e054c9528170a67f46ac99f555d852a28323fbc2f70602541433b87f7050e1ebcaadca8d26de2e7aaaccbad17620dbca535557843608546fd8301060e07d4aaac7af2a0a53bc43589da8e071ca43918702a7d300e49f445e98bd21e8aa19c039286545ae8b580f6a8ab1614a2a5553954201bc6fb55518f9607eaaa7c7230679553679a82b920e9552e8ab8eaf07de43f2a68c12908a94fa63f794d08edf00c49f4876f202d4c0e0be93032659373670390ff073a44826d7cdaf1b5a0ae46e655498e46480a0d3d541034b06940d481a6aa83194439a878f0f22218c43b92250dda1c44aa04785806a405a0c9c1d50662054c0b4877f0f0a1e0c3e5875b22d220cc0fd80f70e16064c937417382e606ac0b75547827e4922999c1d509e24cbc8f58833106203cc3c191e9266555160d881a0aa87093c12982511cf147ae278932f23d6069aaa0c61b0d3154fe32881371e19149e39b8526aa7b494c8b3827a81cf0e4c073827aaa7700041ac5535aa6a0a24a995539830e19c2a9bcc41050629baa9ad53505fe0bec4ef553594820be44f95533aa660bfc17d8ac8aa6731ac17c8b10a143428c30d90a09e8301447a0553189fe4cd27d0c03f010938c67c98e3107c63e82a97c107217109667d582591c5953f6a918c509f7330846118aab2a4630027c4cf891f423e4c1ef8fb8a9e73ed41218f4ca32319dc8c892d6a75b038ca7e4db79b5e36da7cbcfab04863d2a6d9cdb31f2e3e2a82ac7290e4653ca679c6550ea704f479c418582aa054c632413b8ca2515c29441198ca233ca047ce0520aa378a034c6510e66034428a81d90d3621a443087870ffa06f49d6879d02da05c42008119011e1afc09b813b00d206143a9552d93e20a0c55c552baa462d22a94ca3f2a47076ca915525850631046058ab92a4a30eaa93c15325f154960ee95238cee054c39d8529106654863c187cf10c6531c0b682bd0d35547e89e861b227d547639e85a329c9546e391872b0d71546639986510d35545e71680f31b65545639d951383b614a2a88c41f02253dae15e8f6aaa1f0f8440751b78a2e05123fbc9db1436076ca7247af850e01bc54647ad8f5e1fdc8db41f983f21eb4145550daa06184c213550b8816018c1c955099f6a186c7d9550793b60a1c546550597320a1c5055503941e0a1c5cd52139b6a3e341ce8f989f2f0e747cb47fb86de484c24a881d0ff536c60148db0aa031ceca7254ff810e0f6aa7ec09704f553ee09b9398a9f314a409e9264a9ef05b40d8819c9103101c8c188809ce70bfc55048679ce6219aa7ac1cd021953ce28286fca9e3184c214518b8d8a462aa77ca1f29db0a1c5d146c78b8214fe363853ea9d73a940798dfc97cf2f9c3288be4a50f074c9434f9b8e461cac35840c38e46030c7da8f9b06715396a368528a9c7058ca70c1fd05e5537e09e8b20a8cf101c8c151738ee251027cdcf9b0aea3eca7cdc7290e461bfc7c082571f362fec36f8fb69f371ca439186ff1f02095c17b861d060e483419e830103a2077c7cd8bfd17ee2eec7cfd4670a513e6e12b86df1f7e3eb48b9820f0b6a03146db842b1c66102c0798f9b073a283a7c7c6770d3d3e267cf8f8f07ca3e227cfc3e107d63e7aa33c8330cee519a1d7c3af00b2513aa6cd23f0a51) (ReplayFast.packedGroup 6 0x93c12a8e2e82e30dbc71c8171104206b440684029d233a447d44ecb852648c20b8c1551c72213c0b84eb983b636f275bcf131e3a0e6c79a4e999d2208f47fd839b1ff13a468368f8a9d1f168c89e4e3982aa38e2743c1b110dd3a160a994c69cdb01cc3a7c7630e9d0c8e0eb832324e9399e2778cd89ccb1cec3e94e6182a6391609b87809c730dbc33a84948fa7076c3e94e378e7a14a271ac73d0a41382e7788eca8f03074c3c0816c90ab1ce442a4df58caa1a6a047ceb5011d37ce2d1956c9be3168c6de4deba75a031a6f2c2b905b5377633b82fd0d3d36f639e8f7d0a51034e2948833105e1f3c404840301a62f7a6cfd18f02e101c6391920300e105be0b78bb917ea365e0a982df8e7a4a9a0b7c7390b46365c5da867702a61a7c43488610f0e1f2c0b782b905bd365e0ed852925a620cc168941c9af3417c7368e6507c2399a3ffc72324cd1c96889839d21dd1a4e2c283808c3f0f84416453b831e061c22a4387a90a3f8210fc2f7178e4dfc1808a931796548c5d440c3805653541cf804f235901c606180c526ca01c20fbc5430a82085410d8279046a0c049ec407183ee030c0628071143a087c1c343a98e760a360b8918f0d35087e5508723043e0ce417b8301060e2edc5fc952317e61074299421f9542076403385b50a861504391872b0c2a2f74136861f0d261ffc1d9828d04261ae40fe8bf9176e4dbc10f8bf2851b034403385b5073215742ff820907520a3407b94150f461e842069177281e169c29d85830bd60fbc7e6428d8eea2024201940f10961f1c14646938a86150430a826d17ba2a840ec85b50aba1a4c104827903fa2edc17c8e6924023fba349c067073215742ff83a90d2600c4a0a879f0f4a1e843d987eb22ee52bc7e785a70b06460c7e1469381a203dc71a87750b0620242d38403108a1ea4a2a461f84da16d41cc855d0c3e1ffc1d98693202e1e848bb94ba8d2700e40188e868c3f3a948a3861f0e490e1e06180c500e207dc2da8541042a086c17b86930c260c041838aa1176e081c5fc801300b60e1c02f8d792a462fca6bcc5430e5a10740f1938b082a46940e746938aba030c062807103ee16d410d821503ea150c2a0861504da07f417b83072abd169630f901683ef030c06281f72a8601c4391872b143a2f24550806f0b4a21ac3da833f17e6070434985b3041a2fe4179936f176d1a4e03886130e4621ac19f8b2715421ed40e085430b4a46ac11a855d0a821cac349821300ae081c04282f1001a009401e803f202e15fc3cf80d70f660c2409b842d1c2a487476846939792184c5508693081621ac1098057010a2c9c01e803f026e3cfc78f839b1e3121ae55082f706020c1c5db8bf92a461eae9068bf28d27150c5d091ab046a1a4c1098057010a00f485182c51e591a4e104900104de3f7a2d2c071143a184c5d08aa103b22f2403780cf07f215742d286930aea15dc2d98d9717f2405c3cf87a522f21faca5684071d722a8403792a5079e37746fa865510b11a4e10a821b03ea0bdc1808307176e2fe49b68153265116965e48aa100de1574ab18d9f202e1e84a7591770816101c6f58df30b4a15dc6f283e317a916960378e0b042a086c2c081f505ee0c042d28bb725ae4c9c9b641f7818a42e421381f68b87058c17941f78186031403881f70b662fe42ba85430a821854136855d0b86083c7ec86931ce639a22e1c0c3018a01c450e9553179107de21381f6843f08243da41f78186031410f8071143a2f245ee85430a821854136855d2aa6536c2e1821305ee3a7ca0a879f0f661ea47428a1d17923f5c2ff8aa103ee3d047ed41f781a23f4c0fb84028b871504a6d8bc90a861854136855d0412170c349d4150c3f1e8c3e1828c8b871c8c3958e8b1d4639a41cd8e7d0afa1acc753869517f1087e213913e83ef07dc405878325ad01c69b2872300e2087c19c86130b86019c1fc85b5073215741048301060e5414a77861f227e186c7ee8ea3282a1e7c8b8917928de0f3c88b840f2251187e20e955b050e276c9b78a1a8b870fe42da85450aba150410d82150602081c0048015070e0a941df835f0b86051c3fc8d930f4e405a2e1c57d06be051c6d78ef1287a3baa10fc0710b6a150c2ae85410c2a09b46de821f0c360ea410482790f6a170ca0a879f0f6652bc2148ffe8b8710a475143a9873215742e18031282a1e7c3d287b30f521faca5783a90ffe0ecc30f83ef27d1187e7e8945521c90ea61cc855d1fba3ffca2a9183222e44a41d491d706b243ca2e1c55d1d4638dc3ff83b31d1e55a43d59454843f36f42a185410c2a09b403885b507321c8c2ae85ff10d6084c3da833f04f207447588031202e1e7c3d187a10f661f0c8bb828b01de10a48a390a11af635e4800861f01121f8410f853b0b8616a4349883f106e1ff4294840117b521ae13685b50aba08246f8803110d61ffc1d9954a90d7157480b87a50fd61e7c3d4826d0732451c7ef8f4122320ea443590f501c64fa413d918323c137c62ae8eb71c723a943ff83b31d223a1ca198f409b7b150c2a0861504da01c42da855d042a09e46f8861b2aca1e7c3d187b30f8636f472285bf29fd37c62a185410c2a09b42ae9563202e1e8c3e1828b29d61fde906842881a74db45d6407180e2034c10787af8e460ce2069ce6100e216cc06987af0c26)) (q (ReplayFast.packedGroup 6 0xb3c7db549b857a3d92932c1db0272499491e52dd82aa4b749ae84612731060e36281830969522e033842523c951be33a881d903a218434f54338caa1a7275ac3631d6950760f781ed1f453fbe7f78a99027e29ca984c493261210bc14986468d4338dc91e81db14e51a76350870b0d395036391872b2803111c25093d983820cf2446c88f111a156a9d6c44709393eae223919e9f2f3eac7cb533f8e6e4cfa93ac73b0caa139c93a53778e7619dc34d886910c220dc3fe87cb0a5206b40d5840328aa07ea9b2c6771f1e0a54a72886103561f2ca63533f89da1482994c8331062218c421869b0e224892993c3f11d014c7604d8234994732cc32a8ca2a5fb195466e52f3a27a43bc1cd91129f57094c7d54ff79fee53ca775c1591dd54006374879303413eae800823d1f554ab697993a8a54b30a4a918c029dd70dbc33d8eeaa547054c39b92a6a5170c645df5275a8ae14827cfc1d71f3d491e43e8486a403500434d51d785fe076ca9189fb23ae28d28f5c2f706021a6c33b89dea3af02d48e8c4ef1ffd46b62f384f9034a1e4c37651a5826e38b28c7c1d9015a04dc97e5187826e04f459a51298e7614a2879c0af163543969068a9ea1430bdc19c507da4ca148a836c4eb03b20bfc39d8fff20bf03cc9684fff826e0bfc39d8e8727313ff60ec8137015e38b27f9c16305e93f8609b832b265e13c441988310f0647a40b581b1293538b619591ea813f1cec3288ff280e31c8c901809f00e22a84a968613241a27c45508fe1150d01c6391920300e20a24142809f13ba184c90689d9064e03144f28429016a39d2038c7232406027c03889db050e2a34309920d13b615e453980c5152a10a40578ea71c5a0b3473a4ff389e24cbc195937696fb04dc09e8b7c9fdf04dca6f409fa41a027a7efcbb726de2fe26d7cbf505fa2ed204fd54900e215cc2bc8daf013e3e6c7f795331fb63c847ef9523176d3fbe79f8fd91fae391617c9522813f027c722954914d2184c5f98fe1171d391603885730af21c8c39586b100e255246d78613013e3914a998ef114de2e547f0c327015a03142148e749de354a40fbc73b2a462d2419381f69c8b15cc2bc87230e562edc17c952329a5382e951936e8d8f019c10a409f8c261c8c04f833c8327076c2ff81928c63548c5058b1903ef076c294883123d204dc9cc92d3036203cc0ce409f80e215e42b98f9b1b5e55242ed855d03a2027c0fb82892a6a29ac51e87390cee054c501813702da1dfc3c387cb10d2531c34d82bb018a10a452e80b51c5907de2ff8bf5176a24c44968bdb14362c94034c13701a2145433b815306620bfc39c816d10aa01a43bf859d0f9620243ad879d298e1004186817d0c621b1a04fc1d100e215e42b98f9b1b5e55240fb83990bb6027c1449535146f1cf42ff8193140e382c520486ba48e49ba0c9c73d2a4627ec51b85291d7204dc193882f10624e64969880923d206dc0d8815508060674013886a813f1cf428780710af215cc7cd8daf2a92027c10d821300ce39140fa8bb9143e2ca45ef82f901a204dc0c9409f83a201c42bc85731f3636bcaa482f7013e2ee45948e0b82a653ea04fc2f70ae6548c5058b190a5204dc419883125a61e0c8f4806701e605b410a81b1013e067418f8ba69b5f552403885730af236bc70583011de239147edd53717f13c867ed8bf29de33f64722c2ff03e5382e0388573060236de0fe82129b5f1c8c39583030d651e060bd8780968b2deca918b449b2f3bc47058d971f7d289e7908fad1d8e0af47b1486b809e0b84a45807284ab36bc6db423f82f6055472241f7a41a1c8c19c8f4700e215cc51395490af23e6c43582f703ee184c7ef953683ef01c42b9842b1fc2093c11f82551e9607dc7164fe180e215cc7bf82511fe639d40fbd33f03ed3f7e7ed95252a513d1e3918e3d86020ce2712cf471c4a08f471e4f4784a209047a34fdb94d20a0c61d486b8e4621ac19c4fcf8ca21bb27b4c13716913d0609b92d29d47168c9be4e99a63a529a748c13702d9365e15e82d11ed1289e038857b0ae615e42a087231e82019caa4933f144e3f6c7cd8fd90c26536c6cb81e3230d365e7e78fd90c2610ac74882f71f860a245358d9714813a467e78fd90c26084c13c8e911fba3a641288ea29fbb52ac50f8bf517722f7c594850f0e7a14a4198815301a220cc9c3878302d53f6e391872b0602084c35981fd1fb353bc1428289145d289e2a080710bb615cc2bd8f412a9248345134f3faa0a0a141448a22944f019c5138f3f1fb20a245e3936f17513f66519936f14a13cfe5138691267e019c2ff85a31e7e3ae40fa8fd70426184c17b94db08563a44751825102dd289e39185ff0602084c19f81fd03a23f5c6f89503050a0a245134fd79fae0a241438b9e9faf28ac1428a1a8f5b1eb4a2a4fd19b2e2ee27e6c78710d23e3a7a0d20d2a9201c42b9821503ea086c183830105ee176c7a08fcd1f9f29541448bca9f9b01c42b9821b060e55242ed82f7060208540fa8f41295615ec2ff8fc3050a0a240fb8a2f14d6184c0ff8dbd296610ac74c4fc3943e2fd45dc806f1b2d3d062ff8f3f1e820a247c5ca512a4628ca7a0c73926ce1f4c5d44f3f9be63cfc1448a3d03b637c279fca0b176a07646f84b7f826e2dfa78fc73709d249ba78ec1bf09993bae95684029da3) (ReplayFast.packedGroup 6 0x2edc17e837481ab012c550804b17c601c430686110e561eac06a8bf886e751fca7240d58e76076c06a8bb702a60bf433b837480d3012c038806906e62a82385c529074620ca1b9ca1d126e24ec90f861317ba1844391872b0e162fcc1b98bf90cb624c49c986b117d60c142cd85b702aa2edc5e4867b00de1fea1b9c70b17e628740ec861317ba034428a89371276487c30685ff0fbe0dcc5f581550cea2c9c2fb8bd5018a194c0578d1b17f61ccc49384f9176e3ab41d184ff10161e2441e8bef096210021b9c61317ba145439185ff0e560dcc22384a1176e12740e083310cee0db4298851709fe2fec5f784030e661afc957470b943a076449b893b243e184c5ee86110e4617fc395888d0cb624c45f581550e1624b45e4470b81a20dbc3868403092a202438592da9263196c391872b05be24b62db86b0911b28740ec89371276487c5fc873b225220cc4468beb124e2edc17e83a2911b184c5ee8a1d01a217fc0ec8bf9225220bc404840306da24dc49d921f0e564eb2034d20d00d11eb643488610ffa1f2c20187ad03f51f7e17b87b480d3012c5f18071111a184c0348bc908561f7c5ea488d97e62f8c49b893b243e2a843098bdd143a03442ff8bf903ba1cec294882f1012100c41988630e5622345f58e7325b922365fc873b143a09b42468373176e3f7c3e9806f0f59207e86494e9217d2046008801d018d1f7e1b192ea8ecf3cdc30d8f348d43078c9ba404ba41a012a329d3a320a918c6211808323f918a6a378e38895b42bc84683ef1cd50e8e43193090c924d721bac13d0caa48021b9c1fd02c6497c8cf42f582a6076c17c94fa81ab07f406a42df888e0a5e250849d02c20e4a0b7c34f0696127206ac16305ea467c036c1f1069e19142ad404b8c22184c2ff872b124e012c1cc816f17b62ed4036937f26ea0c1c50d81c101a220442518eeb17d101b654f8bb502a624b4498826d17ea36bc2d187391be63e3c43488610f0e1f7c3fe87cb25ae531c14587bf0f52515414b8403074601b406a416f80960e6449386110c2617fc0b7937f26ea0c1c0e0881105be2a5c54789db01a218a47758a9a85bf4dd40e8937f0e7a14a4419882f103e202416f83731426282c9488a1686e744dc39e92a905f2556216fd375038218a20fcc2f9141505be02583990e46184430980710b7205bc1c781f9152e2a8c54d85a326ad07e61cc8927226e07e4933842b227a444c2d1839f1fb907e639e839905ee4aa416f948b06e905be308807100960e6439e89270e46184c13685ff0e560ddc17b816f152e2a8c54785a30cee3e3ca72886910c206b40d581dd0ffa1f2c20181fb06e60dc40fc4377867e0704446416f873216e449382f702de480c1baca1f2a46282a0b7c2f7073203b4037842b1f8605bc2d18fa88097012c10fc72301a70c1c19c4069860e12b2025c21f0c26249c391804b153e2f6c5da8be917ea36bc89b86a1153e17fc0ec8739125a24c45928137280605b4329878700d221a430d8f8e8097087c30989270e4609b42ff850f0e7a012c5f68aa317be2ee40aa81db066219ec2948833105e207c3e7879d09261254217837706ea034c50f81f924ce0bdc9c040d38a1e1ca42ff80d1263e1d6c1e284b102ea13445f8404b8e7a087c30989270e461834308826d00e217fc31880ed24ce0a2c17b87bf0f8a1ea43b3804b152e2a3c45d8a9b26ee192498488331c6e075c539404b83b644dc9539399005201cc025804f009a034a318c73d043e184c49386310a1e1ca42ff8a97151e276c54d833102b219dc0ee80d10a524c7c419882f078a207c3ce875b092612c40ba842f09a22a72318c21f0e460ce449382f72a461cf40ed9137273214a4419886317624d741678630924f0c0498281fd2319087e30986110e56087c9ba8307038212b4446c4a31023536c1c981ff042112b6391872b061b16dc35c421f861a1caca57872300e2087c5518bf517721cf4a00815305f22f940ed94f8861b1a4439594af0e46184c44684ad153e2f6c5da8daf061a1a869018a1a861b19dc0a983310a2a1ce439485ff01a20764a53880b102220343e7878d0e3a531c0ba830d05264a2a256c88d00e2087c39594af0e46184c901850f0e7217fc39586a1088e12840a681c7124e2a5c54789db066219dc0ee80d1294e5304408880d09a61e3438e91d3095a2a72350c739124e2a5c54c89db1d321a82493c73903b614a4419882f10c62024493893d05fa08663e9936f04323e3a49ec92705ee548a493ca0b294e2eb2446c73900e2087c39594af091a09b41b687ad111a2a7c5da8daf275a19dc9b68be10f9621846fa488d891a09b43d6836d00e2087c39593ad0e721caca57848d0e46184c13685ff111a03b4933828b05ee1efc8b887a9124e2a5c5478a990caa4dda493c7d303b644a45d788330caa04f4431869d05c24b4a446c72b295e1c8c19c873905ee22345478a990cee1a8432a9456911b1ce43e98a0b175e41b458c421f8e5652bc24687230c1a1844309826d125e249c39e8933117652ec0ed81f50f5a44a44178809294e2234933941d0ab6004410f8fa301064dc48de48bb917622fc2ad4933927a24fc2ad4927924e24a42ad492f925e24cc2ad54bba976487c48e87d3117552ee45f87d3123d52be18094e2a61319ec0ac87290e56207c3e79308a957)))) (q (q (q (ReplayFast.packedGroup 6 0x16441034bdf83ae38b2538c15914e124d60df92f080e3552403841138226085406e820687ff01b4243437183b60bfc1ff428385fa0dc20c9c4ed24dd03560e0893480e3012c03880d505060a144f840d5832601c44ee804b05122ae2038c0d5032601c47ed49cf89d641f2038d20d00e1194e09b81d30e66194449f4071939e012c329828301aa064c96a807097bb143c8c588de940b03840419510843313bc62e40719e421cec50281d300e21c8c71e8218942f1afc272817d142d273e4e780d503261c8c9018f20939f273c32980d517b90ffe328873b07fd2f76391920300960a0c50249cf8ca655244e74a7189b605f44384a39814e539a4e7c04b0506035439d81db14e20bfc2cf465381aa064c61d80d503262ce40c980d5139e3d1c39d81db00e254cc6058137127e19243294a3789de49ca4e7c2ff01aa064c59c8c3b101a310a4e2c5e51e6d03560c9872324063f6406a920d1fad035639180d491cf20c40d891e9033d18460b789b88a7f055433a82df85fe0dd20c9c72324060b7c0c9853f0b434834585453f85be064c0258289241a27ba16fc19305be14fc9068d028a7f1c8c901804b05120b7c0c984b1a41a29aa16fc72324060b7a1b8c73309610b7e1b88193124e14fc90682ff0c26012c03887290e46271c5c789c519ca29a4633921f026e0c9c28a81532676321419e81bf246218ec16f453f86e2064c906804b171e34145348137064e1ccc32880ad235a334a258c1d30272100e327893e86ef141499a43718e46480c02589272a6a064c906873900960a240388a3d1406074c09b893f0c9219443298a6c83271c8c90189cf0096064c588828913e5064e0c98613139e01c428786110e4617fc395873b146e23ac47389f115be23a457988e5243e0774068862b0a524c7c4938833105e20ec56487cf10c6202419886771dd6100c3ce8b0306da0dc42e0837709460bdc0a68f8f298e1a6c3c685a1052a1944258853e946f184c28f81930856273c038837300960a2474789e2939f273c0c98a370e46480c3098ce9195e184402587230bfe1cac537892700de03446358eeb19f60ddc17b918f172928de3919203139e249c02582890f59273eaa4804b139e249ca9a8ef0939f012c144892723ad259e9b58f76915b1cf417a488789de21ba3d7c1d724de20cc41887cf23d207ec0d894988ec349940d887ae8883110440987608f5f04e49244193aa92064a10cca3f05fa04dc456893e8327064c3d741f785fa08620c9c8870a1e012c038872305ee249c0c981f714de31ac5888153172a0c9c09b933b2666322c684833d037e48c431d865283ef064c49382f703ee54a44f848ad8c9219443298a708747054c33b952083ef064c49382f7110e184c0fb8ac915e6034433b873b0bfe1cac9c18833105e218c1d188090d362c0c201865506da4eb457e41f780960bdc0fb4193924e012c144819313e61eb6520873d05ea281a0c9c73d00960a2449382f7110e01c40c989df05ee1c8c3d689eb074620cc29481d106791eb64ef86770c26279c17b839904da17fc24687ad23d61924328865313e91eb643488370a5206b40d587ac83270e6445681db0e7a0a2430991292a4620cc51d88630cea1a7c30d8192915b0e64a0681db0512184c8949523106628e443186550d3a186c51b4887aa92221a44bd1290cea51b2443c04b00e21c8c4938887243e22b444b8967051225a417e88ea92cf226c17e8888912f225c02548ad93a20a244574897912e25a4a9188ea912f0a2444d95231111221e0f781ed04f6070c44b833f05ee221a44bc9cf051222b2443c88712ce548c47348878512225ca9188868913134c2444bdba8520ee210fc58f2a15012e10f804a976346247c74bad83da084254bc54d0aa2185250bc1a10f271e4c912404ba41a012a49fc1530cee480249ec18b0469012eaa4804a8f371cdc09b879a927707340894935839a044210cc1db225248fc10c404b926a012c5fc4937863e4cea49ac93500962fca49ac9350f5d086639d8218888f111c2504935926a24da49cc1bf067924de0258aa0926b012c59382f70e7604dc180893503b649bc41988310f0647a40b9816d0362054c0cf80f3141524d6025893189de2f52496c0f31fc1223627b900090cf051477f480d8e66203241ec7390ca2178443386989043071c0a5480d83ae167a405c17b063e47023fdc1451e11012eaa4804a8fbf04e490047bf9f9a05b23cdc4f10c511e262e385f48e1b48fc34e46538e521c8c16f459f8656167a314c1d324de20cc418878323d255140b6459f89e219441ffd32924dd0f269c6832502f64c021b9c5870b710b7e37f828f8b8e17da0b8c30124cd012e39180d3241a012c7ec87232a0e3f5c06ace451c7a3cfa034c60f2951012e038826d009601a4076828f0f7e1f043d480d526fe24dc49d921f0c56184c5ee860d0c2217fc3958bf902e22fcc3188bc90bee2f543298bfb0e660b7c5f58aa106de24e449a87df1c7218a441085a10b3e20343cd83c907fd05c65508bf90e7624dc49d921f03b605c45f58927176e0bf4385417183b62fe439d89371276487c1368fab176e054c17e8677254e0dcc3e940d580d24dfc025806900e203545508bf917c62fac3098bdd0c2217fc3868bf30fbe18c45e485b9071e3ad40b8470d82aa19d40ed873b124e) (ReplayFast.packedGroup 6 0x176c7e68c850c5f18bc4738a65172a02bc66c4c859f9a17fc5378eb914d5319e01d80c0942f025c13244b18656285a0d3c32b191106160c280a72a921c8c25881a70672483419e82f706022aac0e881bf250e29b69528b8f18ce04dc0a98a6d02da1c3c3bf89370f9632147658e84a54b1ce41438b3714da3022943c723067a07449068aab06720bdc0538a69140628f439c8a6d82a604dc3948723127e05b4324877f0e021f2c2698e85056e4a1a0d3c1a72a9206149068aaa834f0614aa484b105fe55240c284b114da50648d081a7241a2e3c68281370ca6319c1808efe834f029c9068287166e30fc0d38c26a3fb19ac79c41a7826e13e40d34a6daa920614258920d14d947460e983c9826e0f22536c0a7155629a45018a6d026e0bfc0d384f914b9069e19581a6a2d7171c2f944b1896248343174bdd83ba44a2520c21300ae33e251dc89b0fa6222210cc9eb0fa628ea0c2c723067201c48b582f70602086452081852a922f72557c72314ea1cac277926d105e202419e81c1094622141b694a7155d2f760ee873b014e3e7c294883522d22f7455c80cf01ee019c9398ef097bb077439d85291066218c39187290bfe0a1c30d8a75154e027c1988677157a1a6c3248655067a08fc3808ab1037e09842819229156a2f745544219948207740539523230e0a1c5a482191ffd461ea9181dd0a3e2cb47ff84ef070d45ae0389549148245ac8c351938bc2027a8c3c72313b2075c18089df0cee0cc417b873b0e5217fc2cf852913ea20cc431833d23d606fc3248655047e1c044f482610a0648a44f68bdd13c1290e0ed873b0b3e548c521516b86020bdc053913783b6548c4fd91d1146942862e390758be2156a733c21b0426015c5f64e0b90861b923e9c73b1c161f4a520d5491f9a290405387232142239e39183390602147c5328b95026e147c5328e6703b6148c473907c94831c8c19c954914de1cf4503813703b60bdc1808a4102a64e6282ad16b24dd061639181850671225e39d8896a00350648d04ff587064c5a7dcc6510d39375609784549a0737541ce90908d2701443494cf98076021267bc4d30ef1320e0ee9500986f19dc6044b85903a0a1c8fe481d903a2cda532c287187a2cec4568c0c9493074c09b94f690470a549c6481d9812194c61f47819f720a1ca7e462f987a0a1c6814441995e0a1c611429d94da27bc51e8653140508fe39487230dfd0616906820b05ee161c2cd80a72a9201c439487230bfe1cac14e85db04c2171c716861507320c0419e81d1037e070418d8885047e40043c0862f103a0a1c67b8185171e32142898440903b30dc59b8c150a260554220462f8a1e36f43178185170a1104641478199f21e041438dbd18791e060c28b951916110609b8936847f08fc4f089dd13b20c7c7fa423f8f0211045018a4714ca0c7c11f4441903a208c19984409047548c51d481daa46288a3c0ca41140e29240a98137063e1e02317c73b03b6225a220c73b03b6143c8c9867502aa207434f886910c220dc41187870f3a49bc24a816d095618bc22d804f0266046c2209074853b0a7417b859b2a920c04800caab1f9a3e7e39d8f9f03ba14a441988631f1e2b241438aa69f3f1cec4ec8f9f13bd3f365888abb050e27ca7c4d3dd00e92aae55b8b0b050e27ba2e8c9e315be0a1c555429daa9201c42e88f890602082c107829c9f135524a0c83010b0e01c439185b90a8a0a94132833d012e06fc89b45d184ca010c04b80c0853b0bdc038829d04c90ffe0928482870f4a94613429d8e46174404b8fcd067a06fc89b91bf0b6a1c8c396872929960e64aa480710476506406082a5004a01041ff863b0dfe14349cb83dd053a2df474c8399053a2dfc82a850d075640041c38287230d0e1e82a838720ea1d8c3d08f8914ba548c51a4f898bbe405c7c452a9801e006c06052a788520eea7c5cf8b14a93fd67fa826f1f954a4617f879a82cf37dc0b3909ea5173e9479482d1228149ce00493d2a4cb1dc405b525f8736503a924c52715b10f2614a83c8a48f13c49564eb5852a13c475a521b8af217ca8fecb8f1a0a194c63351d7831654e28e9c0d7248d0ea60ed83a8a38339dc86383e3217946b609b8f08a31f163c1cb518d87c63c627b5c5e126bd113622684d09d9b3dac7664dfb9bf6186c6fe518b8c760a928c4c0e10829207633a881d26f51136267844d0a1944e606e8064a26f1ca418c8fcc870f3ed487f8571070d444e857861b215943262c093e29fb354243b382b91fb141d6039802b00523b22836c04f10d90a767898f231e6e0a7476450559b6a37bc7038de3053b15ac14e5001809e01347ea4fdf85fe20327eecdf722260e7c89e43879c0e0e1c7da4b8989de135c5c44fdbaa9a3eca7ecd0750c3641da7e6c5d104713f0e28e84248e4b1c946fb4fab9bee43bc1d0913c82cf059c79443738aea0dca7d4c57706e53dde00c82a69e8f1cf43144f3f8b1e0e3a790c1c129e936be2a08dae9de32fb410a4eeb8e521c8c32e86fe853b0f849f4415f82be0a7249dc1c112753ad609b83c887ff18ec1ff4e99a24a43bc89c944b227539ce90d858f077d38e618c82389c5b15cc1b94daf8a86185268dc4f909ca332a5f6c7290e5a1c8c5f64cfb8b9e0f6a674c0950126073a672c043017d2fc602e83928e171cec0eb870a97db)) (q (ReplayFast.packedGroup 6 0x8ec07691b28fcb160c02687e30fca1ea499b44959c6e4b9424a4a0583be2812956c6830e5d4a96339872b03f607d414052a18146511290ac06324294a1e0069424a2cb459410352759d023a341cd8eaea1e702c487952158b2e0e4a251c6890945328e31f82a29943328c32b86511941483e90789b50caa275a907c6570ca226ca8f5cf3b1e320f7c793463d8c8218f43975187998a1944661513783a607544f246378c6e18d4397484f8e6e13a432b86c1262a1482249c13902da213c249467f8cfe19f42ad50758bde41d2894d0a72162117484650eda88246641e750a98e8e499a851c6612941428639e93829c47383415e8e22a12f1964a504079893201841ca40778d02128a000c079000201da845cdc3208a0e8481350898b261cba83ed4cb0b713f9e2c682109a07340c84b493d8e7224f2209cfe70825400e108858d0b713fae392858b0b712fc62a68bf088cf119c814904d08d23b727f3c39500ba1ec21b2c04506c93f962e983d69fa717242fa4dc5863e4c326e0cdc507ca37024fdc73913f53f3605382689f87013c30d855f0b020e7ca084fbd8af617ca7a0c34b1e8132262b88c889487176c52144478d0a111a742c2fd1d093e7e34293ac9f1715aca0a45c38d1a170a7bec5cf29b9190e0ae864288730d1c21c4f698ae65142739c85f1ce53d6e20594b29e83163c2ad4e69a14639a41f790889e7f43ec75683e3225d3bf61f1908c999f51e46674ef9a1de0fb474f4ecb80b252ca73fce9f224a0f8c8774e7b8ae617da736cf5720920b4476d4e678af64f0271dc1c7099938061ef8e929bab138c2778cec88c3118473f446788ce3b8c2318ed488cf119c232902c849b09346ea410f83c210840874df181be04326f3c73d241e18926f0c11529ce3c847e14a6d8e7a3df493749cf83ae04e44e7424d94da3d341268e2e9bab400c75882471f6918562c7840b0c2936f60ed907c9b5b495ca234da98af60a3a6cfd24d1f6d32f677c8f0308ba3bf2644c5690ac63ef2642c5650ad615c48834883910615bc2b8902c98cb3194234845f215131968488461211530de61b8da71b5211746d64c37986e11a422f8e00986f379c2308de0970b0104239926095670034a134aafa062409c1ce8dc2849340f41248fe6955713bc0eb92a094df02540634a6d849238ea535c56b0abe3eca534c6451ba9299601a8da6948f15bc3b74a438ad23e5251fc04f009a3f4a12cc25904a63a941288258947b3d5412f8e52849740c4813839b2089091651e824b1fd609147ad4a3d9fca40841248f509477136c65e493f85fa24fa51bc00f0036031a4fdce370b4647ea49ec5a30c4d24b6395858f052e3cfa396c72d29a1239e72a90451eae3fa42b2876e918b395481390351eae0f8c460c57127d11a5680890450d2a412244cc73d24291dbe123876e912b491449e923090bf0d2c1a483be903b0d2c1a483ba8fbb088c13247dba65e1f7418947d3a67a1422226c18908991eb66d7916a8f2b15e4a48413b8e7604ea3c0c73b29b2525a385c5cf080e0f5a188d4c703620c42363c5030df918be0ee862e825b39ec096885f07e20fb4876464ba39a4892317c0af146d06f614a81bd0fb64e322e0ce6901e637422cfc669090d0e1e0df833e853b076c14e41e780a2079a14ec92d23490a4e0aa8d9f26b902ae3918e3d0155086609b815305fa0a540bd89371d0a1c54a2987cc830b17849d440aba41a02aa0a8c1c10a6102ce28287008157552439188e71cce0bdc19e81d1037e18bc05580b3155606141438151171d061659b881d14da02bc1c34151970a321453640b3815601c40c2826b04c6239c73382f70e460cf40e8862f043a02cc39d8723067a07440388e6705ee0614131821d04d617fc10c815107321cec28785db0bfe0a1c5538a75066219dc04f8abd155a02bc277927524da20cc4178831106a218c3ce880710a20fdc1fa86210ac617042ce8293292e2abc559429395622314460873b0e521c8c324864b0e021e5428187eb156a0d6c0be803710dd086639d8e6705ee17fc3e99129105e47bc10c8287019e54ac13a813703ea1b1c96942198e76461c59680f31e8102ce73382f72a9217fc39d85db016617446f88151a7062ae4543882f019e47bc13a81f5042a2bac033814f815e13bc82a40b38e761e043e98df11ed24e42055c8e71cce0bdc391833d03a218bc0df954901562aac51e8153140604dc14e816d0efe1f2c7428293052a48c452340ab80e20614135826303de239c73382f70e460cf40e881c10c5e1cec2ed95490e5217fc2cf87ad073214a4419882f10c6202405589df13b227748f589e50c92195438089e90166140c4f3860913d902ce51d872b0c1e42843858885043102ae39d87d3226e27ec44c8895146a04dc05580b327324b4c0a781511cd91eb63d689f11be217423d6c7d31f1637c451f459faa921cec73382f70f5a27642cf89f48f5b1f4c521462faa923f343178fcd14de1eb453548e780e2061413585c70bb65524391859b0b0e38b430a8339067a0bdc0e881bf0382239c5328a6918ca2aac2ff8a6d186e2e3c642c0af19a530de1438c3710a9319644b85ff0e5636f47cf9523110a3192534c5ff190a29a49be8a3c990b36f4a948f9e94cb01c4135857322d5290e52189fa91cf1c8c0389549030a09ac2cd833905ee) (ReplayFast.packedGroup 6 0x10dc1705163a7be0b82879d0f3141d2bfe2388afe897f174c25f83dca0cf101490a4fe5a54205dc1ec4fcf813a10241ec4fcd8a9a15142dc4ee7897e3f921b2c47d06c93a8ea16840506ce002400593e107252c06202839295ff18e457ec4b908a92be615d82cd05a23b9a57bcaf705720b2c8334af79e1a0acc77a4af583fa0a02569c153280e3a12565c32b1f9d28e617e8ea2904f139498146eb83ae136c902882709691ba62a193e88bcf44f4107909e8a3715cc2f9407180e22c444f9828915464a245448ad9241a2bb491b817b063e2c34277927880e34b540384519838a18da171c51b259501c69068071162a2c3499f8aec80e32a244188843105e1f5441987cf00e21ba44f980df04fe087458a920d161a1cdc278831306562b649448aa30a324cb43758b09031e28e417145198bce2bb2171c07101be0a040fa81df0e221afc5848519039e05341719305159528e658a80710dd227cc06f827f043a20bc3ea831315b24a24551832b241a2c34278883123d228e40d280b515d928e64188843057a4d8c58846e9962a4834586873703ba2b4c9448ad90d8228e441788310faa47a44218a8909e20c940bd938d03420af43744a39962a48345868b11147249b2569caa305122c42233c457028a119a562c4f5101529fe2a285f291df15e42fb407180e24834586407191de2c5451c88ef162a01c4588873d0bfe29fc6f3926f0bb6178c41a8aa322d223bc58a80710c262bd43919203151227cc5628fcd270929fe0eb8a8891df2a2453f88ef1546075c0388b110bfe379c2f28aec91df2c440eb873d14fe49bc41891e900e217fc6f385db11de23b49448ad9047e4e8c4058afe94ff13bc57640718a3e01c458a8a7f15da13bc5444071951201c49449248958b087411187db15b129fe5868a8900e22c4496a89f325122b640bd831f246e49e2538c17b061d28e62768aec835b11ec07fc57d06d503e607c81ad01fd236e39e936490330cc40a9878c8ddb49bc2368819106112de9378827096d0a161938e4c835706ac57e40d38e8e034a0d5c1ab241a2bea0d5c285153229fc0d589e903aa1cf4a3688db240a029c9608ab125122b4c53f831f0e7a1bb246dc1ab13d20a1454c8a7f03aa51b4902934110622ac48f4928915a605ec18f9498850b0a1457f88db0d422bea46dc1ab13d229fc46d8ae4850b2b940d589e915fa0a1454c8a7f241a2bec46dc4ef064e4a5246cc73b14e10a161428ad325122b940d589e91562483457d8a7f015e13bc9a08afc90eb1b3c3bc4285a41a2bec39d81ab13d229fc0bd831f05091bb653f817b241a2bec0d589e9050b18bc57241858e6a06120d5c1ab03be07ee1808336835706ac96a8b008357077c53f8afd03562a640fd8325067a2b4c3a3828483f74dfc57e81ab153207eca3c8735050a2b4c9d485e115c90a169068afb15fe29fc142882f265d0a169068afb0a1e4a24558860703be0cf456286770e6a1b6c198879d0d7e2be4286916283f729fc43b8837241a4cbc57d41aba8f22bf439a8ac503be29fc46c88db04760cb42f1946f050a2ac49bf80df15fe01c433b82fb062219441408ad303ea550437688750f9e07ec0d581b115ee068c8eb8a38a8f329fc26984f1266a2beaa37ca7f065a1b6c9bf8aff0cd619448114af7829a056457b81ce90ff0ca443f431186420c4296cc73d25b151b653f84ef15c94bf618186830d7147ee14386070e7a47ec85052c78e7a4b1c85051878976114265ecc65197923568c3865725f9234646a88d10045515e2e583dca8a716bc2d9855aa8a305bc25081cf024a4e3a8afc5690ac615b48af50a7a11a429c22f8efea6b74d6c5fc85e71a1115562aa85490be5512e2a985470be551162a585430b71510607980b6805f00bc0ca80b8a2e745cc3d245a78b06169aa14d17f284f00f40a3542583565542a0ecb69198a13c465f54158af64f0aa08c043018150360c48130a8031594a6a92c5286d0c4617d82950cee1b0418888612a310c463e587d506214dee0e0833ea6ef1a0424e5349827a076c0b64ce78cc6196c2ad4c6383be4d223efc58b071d1c6628a850f16ee16dc28a850f19be339c2898ce10c921c640d781b90e1e1f7c17b937718c64d0c3aa418d831a4dea972c03b25c94dde17b82fd26ee339c34087470d714dde17e9376a7d3154433753e3813a0f6a1bcd17106f14f760ef83368a5f078429753d38b46361a9e6c2ff0ca54ec65af813715b94eb609c8d228db3063c36c8318a733360c22f8d66a7070ee49d883c08ccf15d4333537d8afa0d8a978c34d0af24bc29bdc18900454dde2db8ce6a6db002ca43535f8e8e16e28c8c2fd23214d5e9e08114a6671b342685297831e4a5a368c6d10daa156a994c0e108314c560228368a61b02841ee5309a7c634fa980c04301320302001c5150a22000a6c5cd8b1a5e0b346a952f18b96156a1a2c5150a2202442e28344879b152c2fb40038fe645c440087e3079a000c1ac52db8a2a144496d523588e648d2975c1050a394b9604c80228127024c04c87b08797145428885bd07954b7628a851327994b6e04583cc86af00dc22f835723bf477c96b44fb832e13ea96bc5110a26046c21e4829879a45e44144221a2e20b820bfc04f06f502363d9808d044205fc3a552d38e860ce2957c571202d46ce01580c70182))) (q (q (ReplayFast.packedGroup 6 0x7640a98e4506ea244c48485050b3d05a6191891509a61ed4489873d24da20cc3e787b5122605a49ba89191c8a22da0b4c7b51226070c45b815305f2391497c92a51232240c3a3830c82b3053449388fc829b0dbc19184d329be0d2c1a781d507f6090c944815902d206f4493896112ba14540688321026e0cbc0bd86c103421e2c3c8875b10ee05340aa922512ca25ac34084a4837b249c4b7416982b2090c944832329be00842ab82d7055205a44d589830a2a24320b4c15303aa134c1a6834f037a25d428a80d1065604dc17c879702ea05f44bd84d10d7a05a40d280af12e505a63c787910f0621dc0b4922500ce01bc4c0867b0b6e217a3cbc15306621e5c99841bd83aa134c1e441598646537c0ac80d111ad0566121832302b2249c4654159a9be06f4944815902f623320dec51511ad0566944833103aa23cc46681bd0aae151c2a9854f06960d3c0a68159093e2372121c32303aa537c2ab85470aa6153c1218929128214540688927123e4834497932f1076222c40c88be91170d341a7817d02f624ac94b89228cf70d341a78971252e2632121c323015a007400880bf09a6537c2a385530bea249c12182891cb2178c85d4243815a0d341a789a713a625a4196867b137e4a5c906897f138e1b0495d91d904861f6a33dc33101a214540ea817d03461e2c3ad815311d50fee00e801107f602fc33d85570042151c00e8553124e0a94a7182370bee093233dd20d25a60bdc2ab85470aa6153c4978927060e247c499952311750fee00e801101820dbc3a1833d037e4a24906832309a6537c1a4834b069a0d3c214867b015e478473a8e8b1a3239f47498e9d0bb61bec3798ea709a218b422e83fb063e25d21fdc0af03aa03441e383fb137e26f44bd88e10e7a4154536817b1d36458a33dc1d50042005c00e801106960d3c4ce8993133625cc468873d0a2a0344936832f02f63a6c41d899710324d844af43238646483445443239156222c0eb94df1146134c302873d24de20c441b91e9120e22bc33d888f06462274193834f069a4a5c453817d09a64442191c4d3064519ee3a394df114614541a5834f2512227419788b1107e19cc8e2833d1136070433d84a51149241e39e84d31116075ca6f88a324de20dc302851506960d3c953889d065e22c441f86770cea226c9b088a491630d341a786bd0d821b1445888a70e8624e42684323920e0c8a953c88b2512223c1a7834d252e229c0be873d09a6075c937883123d2134c1939111a932241e05a88a086df241c1b748898e8e47121b7c0d306de537c1a4834b115e249c44d933511524a9c033936f11110dbea6f836f115e52e499a88ab113e168c215913c86df537c451889f06960d341a794dd114a0dbc44594e5271644548869111115212a427888a7289a22c2a72d3350855534ea6989c90e7a2742a69c7390e76271a9c4c311119542ee2f289a09c930f848934907803a004406089068ca7257446689810ca6260a49bc34d069e5132483c349069a241c49b8e491da7151c2a985f69c93241c724928906920d34906944b025a09a44d0890512e6266c10e87da9c93537c1a68743067a48340df930f138e26fc4d394d3133924de096899c920f249ca6f8e49251209ac483944a921b0a5448d8021002223cc0a08153026e0be449b8ed2920f0d349698743060e0cf490681d1037e10a49878907121a25cc4bd8975271225f2486c021002e0074008832f02f624344c9895f11a2267c28a80d1052a2b4a486c349063e42ea483c34d120e24144899389121939262a385530bee3922a71c743127248c2724c55700420d24008834d025a24944828289015a0a947248e210572050470749b1a9c613dc27889b0a9c724242748912911b04fc32b888ca7530c949d454df8c260d2c1a680eb08355376340816ea29b0d241a7914d21f6117c79949a386960d342ff86050836268a383c0eb0e0d534e2149388a9a30b347b251c586060ce2870c17b03ae1cec46f8833105e20c443187d523d247140d082af057a4d72718c5e11bcd38a67148e309edb13dc5b74f0ba14a3eb415f90d29d7f3c2c7c282d121c10ad615a82cd15ed0ad615a8ecf056e3afa15ac2b5059e3db2a59d30b29660a02a63c6f90de61cba3e9c7d30a19530e2029446a983075c26d886a96f3135c27784e716f1476627881d723b152ee2e385c90e5d52be96a85f8a60b4c1419e54a983820cdaa02c541280952862b887eea92f41c48654eef9e723b2415d8eeea9170b1c15f90daa90f487c2ad85cd04fd51fe5be813f150d51e638f8646a177433485d83ed1ce951be3419394a8db428c2fc543b8b8e173493d542d9f02094473b53e9a61633ec9f453f78a864fdaa03c1c30e4609fa9f4d18304f93e4e11382649f233e347d7845f1d91322631c8454990b32146448f930abe3e4232fc6590cbe156a3f7c0390fde0d6a9efc74725f904460f08110a71b1d1c19c536585f230329b1d30b23053ace3a1943a9d533aa422e8eb2a65b077c088444d889a1422994c08b016d4c160e18280a607038406d83da889f0d2c1c4815d0942113c2ad40c7a986031a965c63925e1285e50b826aa5831bec9e152798df6486a924c6810d7148de06f8280a3af1a0425046eb82fa1baa7f9c68d1fe5236e1c1841f265110de2d188da85c3013c1a391710e96) (ReplayFast.packedGroup 6 0x484c04786ad22460b34862433f86920d2c047820b067d0ff62de83e10bd50cfe1a4834b24260cfc1ce836fa12a0afc862433f86920d2c9098dd3057e376a16cc0170a9e0b5c19f834b0692155c16b8021054a484c1b78dcb011e03642a3854f05b20aec1fe8e0886df0d2c1ce855705ae0084152906b0692023c06c85470a9e0dbc16c82bb22460ff635685b886df0b5c1b742d986960ff41ce906b212a0b647ea43fd9b96374c16c8db887a700b401c8db486470c8c7ab4375815a3952191c0d906920d2c557834f0646404410882c51db60dbc9b0898b06ea0b1c8244375869a40d41a7903f0aae00841569007054e0c2433d84a90862410c23f898886df005c2a7833f829a081a191c323200e0acc80e43238aae008418082a4837b4124166901c82cb059480341698ad2543a0b2c2bb209103661a58349077e20741cc816502d20cfc191814d01b20a1c906895281b3053440e834b06920efc0b28169067e16dc2cd837501b2107421187b5115e0dbc45182f70c0a215206cc349069a0d3ca6988a912a606f430389a50c42036442d885325aa1ff4421944b139a100430490ff07be26f494b8913275225f21bac399103a0d2c1a483bf02ca05a419f85b70bca177c1ba90e31bc6013c4368f8c86eb155c2a3834b069a0d3c1f08def225a443c02791f508ae117433691348647151c2a98349069a0d3c813903f206a0dd41ef9047208617dc28d86fb1eae08ec824888306450cfe1cc899b084622840b7944b13420d240a6894b050e409c7ab90470bc623020b7c741241505a60b2834b06920efc2db859b0e7a05a44cf816f067e0ff4419886307a61a7a1fece3703ae241219fc16502d20d2c1a483bf0b6e267c39e859b0042005c00e8011067e5454468433f934205bc41988630ca21a5a0b7c6730cea05bc4cb416982ca1cf41a58349077e16dc2cd8169067e38d441a885107fa188424485e113ad12261a58349077e16dc0b481650b360cfc71a883510a21cf441891e9069a0d3c24484af13824a5c2818981136624640eb8ac4895f0cfc71a882f101205344ac91fb0c1222bc0de89a887fb181c30283fc89130d241a6912f21f624dc1f089c10c420f1c30383fd9352537c4ac433f89a613b426b89d7126e27020b4c16502d221a441b8e372a2a075c45b416982ca1cf41a58349077e166c0b486730e2e19d40b7833f135a139c71a883510a218842f089bb28660f4e17b92d2867f05a4339816f0cea1c440b2873d06960d241df859b069e0cfc34e86492476120c09984d31c6a20bc9b988250bc226ec28189b7121605f41e983e910dd0cfe339816f0cea1c5c0b2834b06920efc2cd85570a8e154c2a782f7029a253c8fd88dd06de3ae493385e10e8626ea0b4c1650e7a0d2c1a483bf0b360d3c34f869705ee19240b4933f1c6e38d40e884d309ce0cfc2418743136905a61a58349077e166c0b2873d0d2e0d3c0b4924d08ae0fee010801102850dd61a4834d039b409c1f0903482d320d442881650e7a0d2c1a483bf0b361a7c34b81cd06ea0fec0b2834b06920efc2cd83990c42181430181692896381c89090ff009e00b42b6837d108e0d6a0b4c169126e140c0e489a287f70bdc1a4801d00220f841f48e8127ba03021bac34b06920efc2cd81650e7a1a5c34f82f7039a20d4428882f0a1e0d3c1ba85e107c2357c87c90270c321e7425792d313850dd61a58349077e166c0b2873d0d3e0bdc31085ff0c0e18141ba83fb037a05344a643fb829a224a1bac51f069620741a680ed08524b7c20d41cd86960d241cc801d00220d346f790e9221e40d4027856d23ea03b407980c11d2905961a58349077e16dc2cd881d07320d341a7899d13a20dd40e688ab037a108c4d394d3138e05944df84d7078e14846f790e9225a443c419804f10c60fec34b4165869a0d3c94b897f122a0d2c1a483bf103a166c2db81cd1156108c4e394d3037a269c4e88375133a0e641a6834f03ae14a4419883110c6210c34f869702ca37bc874912d221e013c1fdc56d08ba47d20b2c17b09de0cbc1a4834b07f6438c6f183fd10e2059447543fb87c24ea496a89d2839b073490689c686eb19cc33a8610839b03b44e8899d06960d341a7851f03ba2f74214883529be45a44ab80cf06ea02ac20d81c3039a0cdc24f82f7112e26e21bac349069a409c81a83e301f50dbe339867502de2292191c45d0fdd079e2c281e6855349348808f3908be453a121c7270dfd06f61a5834d083e46220b4c34d069e4cca0a6c14d037a0084008834b069e077c0b492890282483419e83370e8e0bdc1548919116e246c48982430ca2076c9b0878112150aa60ef833d0e4649ec10e85570a8e1d1c3348731241a4a2419182a9139a2724a9f88e286470cac18f898285534a24154898313024a4446642a983ae155c2a3866906920d3c0bd87db13ae23cc1548137091221aa154d20f0aae151c334928906960d3c154898312ee2334399813f05fe074ca01865326c225e2154c55700424a24153892705524e2447942a982f6074c09b8ef5052a258c4b786c10e662232121c90112360c4447e416983be0cdc06f954902d20a020ded2d5029905a61048811237905662808936829b0dbc0a6816902b1068657c8af682d30c8c48a85570042151c1a48011069e05a417b8307123222dc0a086770e72)) (q (ReplayFast.packedGroup 6 0x23b409b8ec2863b0bbc4b688f101a6275417e920d2a46272a157c2af12420c9c47f42af863a0c7c47b41cb839607b40f793ab04f61c8c97042419ec63dc41578ec6847b07bc1e4823d1c4e09047a4423d847a094471f43c983de4d4219dd0df1f060aec83141cb92aa072c1e4873d03c625420e5c1cb128a23ec0bd833b12b64b5444885eb0792078c4a8862f12910f2619d920712b50cee47d88c303a60bbc4a181cb128a0cec1e445bd83de16f4954826285df0c040f881ed05de0bb4390937a8bd7072c4a2831f11f516f60f792d50aaa099219dc4d309e24cd44a841cb91f6072c09b88c2862f07c457b8f86839707c40f79245062a06fc0e481cb062e1c7c19d861112b616f447d832b0bd5184600791848bd715642a48f0d060e19a22dec8fb065607c400f800f1186050409b8af91d85167e39d8f8e8b2b184c67d455781324a3a2a9ce75219a065c783414f83ae053a0a6c4d109961b34286401d9ca240941f790368023004411d8ed3029a08ec00e8553046a051a2a7c73d2735151e18392d28a6f1ca438044af83b624fa254c7270e0101d63a78074894f1ce42d1919085130a243124489873210b2221c31f09b64382200c73b11bd0fee931852487a71d0c93343c78c5e02bc160886e86b338941ac435d83ba4b1a1accfe31e9e091c725434f81be2bd21a6c32524950d2e705883086934b6442d433f884a10b4070841a8647181453642d9815e4d02122c7470b6e4bf20a1c1431ead051e7fb82448287050c72182511fd1050e11e82471ca9036615c8f08805f3aa474040219fee404200bd0c50736435a008c0d9002e0044017839905b2008404280d90286083c3a88e6a828703641a4834b24ea041c979402185b2008401780d90696051c7b9820f0285051e010803305b200bc1cc80d9002e00441a68085028e03b410792af21321e941f1808b24c90b660178399002e004406c808502b30bdc9ee414781b200440178399002e0214076802106920d2c1a681430ae200e480b87a50ee2051c1cd92f32262041c93a81592651051e010834b005e050c01c80ed01b20d241a6910f25e6041c93a83e32651050e7cc839b1f6502462898511088500861a48f8d0042115c1a483fb02863c4a010c3491f1a008415990bc80430d247c690690042440416690bc80430d2404880211e260d247c68143859642f2010c02106920d3423f947b1b2a079c4ca4091805e0e6406c80170022024404240b78ae25192048c09101b2154c1a4834d069e03b40a18f8d1f3a3ebc2ca83231f4a041c7178033011602dc3b5877322f21fb416c946282870244010834900220d341a7814321d243e42548147067e0504242433f869a0d3c4d78937261e13244da81bf0e3e14c44d84147869e0d2487c80210022115c22d81471e25050e0088021069e15c401c90170f4a1fac191835d08ae116423281431e610c8e06c8349069a0d641ef810722490246017839901b200841a48011069a3ec487d912f0ae200e489d809101da041c1ac8ead011602dc3b987ed06ba115c0a3914c8123036400b8011010900be010834900220d3c19f8323067e024401780d900420074008814907a20f1c060810721950f4616682cb1e710cfe048855706920d3419f83d106b2507c0f343d18a8e155c337801d00224b54060433f812200741a48011069e0cfc24283d101824b542ab854726fe19a21e8c5470aa60d241a681e70df617ca1e3c349069a47020f3d13303ce43a41f48e8086b33cfc1e990e907ce3a0219fc02100220502191c141090d0c2e84682ad20d1024601780910692230485e4091805e0acc16588c10692004483494831e2500be191892506460cfc7c0834f1f5e0d347ce83491f1a00842a98011012238bc045802f0ed61dcc8bc87ed06b20b6629b941305b23ec2017c02f0615024619180911e9a0cfc7c0834d1f3a0d247c685570a8e09847ab8fb50ad216f41ac874d0fce1b6c36f840d1f6e17ac334950906df1ab49c6433f86923e340108011006e0c2e0a08ec881230c8c1a68f9d0aae008404887b724220c241538f6506163e02048c34d1f3a1714048834f1f5e0d247c680210aa61fac40183d109523ec416c835906aa00cc22b8f911b2a38ba16cc56d05b10c8e1a68f9d06923e3406c83e31c5e3e94083832285b30b647db4323803a004406042d98ad2158c7da8fb30df6146a0f3c3e105b1056689883e31d5d036606c8159130a0d2406c81e7069652e404741e78692079c191830721190c8e17b938c82b30d2c1a48159011e1c9406c94b906461a84216432381b20d2c1a48159011e4dfca5c415983ce0d2406c8323067e227c1e390ef06de26344c7842502b22644a2585e121fd0f1e1a5834d29be038420d937f01550dbe06c833f113e0d3c1a481e721f20d34874834b094e0f1c254898721f6462421092d50a110cfe1a481e71bc60c8c00e801101da03cc0608e8083cf0c8c06c81e7029a251c19f836f113d0cfe19f80d903ce00741a4801106960d3496a8991131e512c2f08fb52242381c8998571009e46ca1e9c3df07da3a521b7c287131d0cfe06c81e713090b661f78e9483cf0b641a583490646151c2a9921307a60cfc1b7839d1b72079c3d4879f255e08ec12985f71b990dbe1a4834b24261224200836e89130d2c1a4808f01b252e2200c3490696) (ReplayFast.packedGroup 6 0x268c62749c7989a2b6c7228c9a88233f7c575406180c210440e749c38602086a4e0cb1316222b5c1888ac8937f04dc59a49bd8a3219b42a0868e92ff25fc10a49bb8b2224524dcc925025926de9f682a4936b070c4da4109821204040e749b5a63a152c48a49b38d0e1cba15ecf791ebe0af476047af89e21eba489c73f122526c655991a0935f13bc2f549ad85ce1cba342d1bf0d0926ae0988022935332b44d48cb285c70b8c344855a93532b8c7228c54934f3bbc0d0949b1f6d26961c4859893470c4465549a193fa295c4f18fdf14a91ffe3ff927a933f0e048b3499d8cae3ce24cdc45f08d23aaa4cbce111c3e117470b4995a31a3c9a4c9ce111c3a0f847094991972e13a45c8468b87020e4a343c68b0d0e156a2e9c5d30e5d263e35286ab0e5d26367d98f8d07363e624c5c03b10d526266da8fb307423e324c3c5cd0ab5261609e817292732df4a3f81aa893724e485e406180c2126a4c1c0b5016227f24c0c33d0e3e0c624bfd3db077d25860a6850691231cfc37f425780523f0a127c24f1121094e0848252849f093c4b0825692fb254c763497ba41a1092448c24f1f01094e020889114de016a127c253049e258486c4979a10a0b4477b496192c625824bbcddb0742435a14fc29f0ab525d633f876a92e71bd428c4961847603144b04971883610a24b1d2d512c525be28c855a9287250ca71496d85ca4f6a4b5ca970fdd25a69af833885930b247c34967879a16e24b2c591040d258e11d85f884af095c7da49619da250b24afc12300451b8e36e86e3204525764ae813d027e27624aec9e9026e280237ec7510df9256e16282c91eb925667ae908f20a5096612c8a3d2079255e11585d892ab1b442644953858a0b247d649518dc61b848a5494f92ce4dac80a494da72e4f924a5c5fd093d0a5e3408296868f0d0c1a3902e9293200c47e49479f4a450415d906e84933e5c124494585a2436a4a1c63f054925067ab8edb0572401a49ec93d058a0ab4776493d9df60ae482b418b8316061c011449b89364bb249ccddb073a431249bc47526f924cea44857b26ad056e0ad8130897b08b40c592b304fd017e24b84bb097a1cbc0e28f5a80b7017c02d81ce8c8b04bc3229430925f15b492e492b88fe3652494c6cf0e0124961ed83d90ba61332448c1090f6d1e2e3c5851a838b071444845ab838a16aa1c0c1c507011d360e2874c924707146514921838a52ea48fc1c5298d24760e2945092370714a144919838a41f248bc1c519d118f60e2863c922b07148b24913838a4ab2486c1c52999242e0e294ca921307147b4463f838a18fa3dbc1c50f6d04a60e28128920f07149644053838a014a353c1c50d4d1dae0e2876a920b07148cb4903838a4612480c1c522fd1cbe0e2872e839f07140e748ff827224fa47ec67f0d6923ee0e28891072523365c688cc91ef1e848bb940e91e705f4a6048f1954223b67228bb691d7097c1f788c091c70024983422f845e0c6a470c03d29050e5e2c5839691bb00f40a047e58fca520246bc83522d22272468c155273523364658b7509b22db2465c4db09e23342461c8c309d628ea461cb6d09aa2da245fc5510a8a17da45dc57b0bed22de3cd881c91633b34168943e88ef11dca3b46858d0a057424f48af8aea1ab4a4848aba37e4a5a454c3f12055229e1688ee4914b1cd42f0932a91471a0435a431d82fa0c72450c1d31d69227e0f682150d5a084221bc2fb086d22760ee80fa913704dc70742d989de0b62449c445093d19be2ba866e91230184a58488f8e7a49f2445c18f256d220e05185d7046916460e2859090ef03a4011453b8c7214ec9184873888a4cf42818820896f05f40eb84b690e307748ce486b812e524a128c25101e600ac8b98f8a8d0b127498b868505490df6911837c90bf04840a048558d9a1bfa31bc4ff0a62070499e45d589da38c22d6c1d900de47dc49e45ab8b1a07b42ba86a9232e18dc2ea855a8a6b16b429a85aa8703163c844426f8b0a0144137838122f65152008c011290d197e008865e90a7004483a481d80224c42408c01128a5200e0088ce68ffb004497246d180221b420c6c011031919fe008867e8533004414c4069802201a23f7c01129691f9e00893a28fb700449c747b980224e823dbc011238d1e6e008921e8f2f0044949478f802248823c5c0110f711dae00891fe8ec30044439475b802246e23a8c01123cd17f600885fc8ce3004433840238022008a2adc0110ab51cc6398909a8e9f388c719474d8022465c2ea8ce68e6309441298eba8c4b075c31246c78d9a1b1a0afc55902bd1a7e01c92ae8c8319048c3467d8cfa425a33dc3a51d45194e008826d03964942317c2ff1689086618f82188c4b1cdc92343a385f60e8a310c1d71fc1184617c8e608bd7076c7ff415f8d0e057a2dec73b0ec11526195879a89cb074c8d243c989da52fa18bc4f51ba90bbe0bb953c849309247aa42b581c21ec2157c741257d08f62de81f103de0ad4922823d12420abc18b829505de2472157c1f103de0ad492282ae847b07c40f782b5248a0abc51b823c863b13949984317839607c40f681ef1fda40141378fc6856b0ad42ac81f10a920ac49c68668856b0c1c2a485590cd207c400f800f062e050415a4317863a0c1c2a485590cd207c400f800f02820c5c3288af9122e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c45004fc796d202b452c4f758aee0daa741ce8315850bce90a82f29ecf049c1524f5f9eea415a739ce731ebd3d867b391ae9ebf3e441df466f83de19ba7a8c3ab12e11d367b08f5f1ea2408a337c74d0cdd3f0e28c93448b8317048074fad9216156a179c5c3071e52dc2c982f29f3b4b0c2ad4f97890e122c24b87d29f231cbc1c0868e9f1f24046ca4f87859a42027c1c24f20713dde324893e9e7f0afc79f4623855a0b1c83c43498692188a7bad0a505763dc2337c6a90d461dac28c866e9edf15f47b4c47b06c53d9ea458f8105863eda4bcc9791edd3d461638f509ebf3d848044f5da72e46fc36c4c8d863e0cac6464f5985724172771d0731e660ae47d84e3f9f6a3cdc15c90769c0338fc7008ee29cbb397415d8e88862f0c5c5bd4a7f827e04f453e467d8cfa163c53f4ea38bde3a8a4d9c6f50dde26ca7aac613231d38061f68e00896705f42594f53831a13427a6c57525aa19a27a4d07121063e0479fc2c51e113cf62a0925a9e6325642fc49a5934a1d42797d1bf134d3c9e17289a69e033c047ba82b920b1264e4c98995932a0fa41f78f108beb15e449086ef0be93c1e12794a09cb30a944d34e57a99e154457e4e4fa316049e0958127039d256e2e783dc9153256c80846d58daa393c45490288dab1b541f583ed1cb11b5682583ef1cad00768c186d500393c0e7a894a120310de62c083790fc53b367668fa48d671cfc3594efb85fe4042673c74319cd2a5e330921a8ba72a5c28c45cf8b9e174a6e5c23b1b950dfe67d837e82e704dc0b94ef7807e06b277aced720660b3c80d4eef99a6336c2a48b709ddb4fdc90d4ee39cfa0f9c873495b92b63af41638ee28d571aac7ac46e98dd2486a772c6610d6d0a6614c8f7728113b4e09288dc9da33e9473f8ecd918243ba74dcf571182409a355cedf05a241421bec6ab06f91ac62fc873f12b21ac2441ce9b11053b1e2778b649d7710149f094da9d6b433475081951e5523f639f88fc9d574fa47494ea98db24a8236ac6d5259a396233ec67d10a50dfe1bf872e9d4717c453f46d587c23a8a1ecccfb07b60f6436a898e9d4f3ab40ca8f329d470fa47274e9da04e39541f790469d374d4c8c14e958e46109420d8e93a5421b649f243a98cee054c1d44dcb91060932225c44b12a929fe39f8dca94df098c2e6851a936b01a420c49598af21bd453743cd8a820f32352c55114fd096e1278f571caa096c80e445388ae114a2e2c5650b490df635289211005014602885c506f91cc6398895891ff074c47f44b789b612da201c7330805004611e80108927074c2494055849e01524c2c2ff130909de13b89b48f1717243c548cb89de232a29dc4710a7520769d5881c8f7308f43dc478f847a1e3a145c24f05150a46127829095af1ce456b44bd81c612f2494c74312513a0639d923c9ccf093c34f4ad38766399a446c4b908de150c1ee80190a8a115238cc5750e310f1e27783c688070bf4201453d8e724dca198c32b11190b861988ad283d314f4170408d83d20232249c1550925169612785a485131cf414448d986622362565c7331595213e190884e853307c414c404b849e012a719ce111c662dea73dc2cb059a3c0a12ec24f04ba407273ad1f1227d0a7e0118187830e0a7a730d02d1ea60b4476a4e5192a64e9a6e6c63b1b9912c60e984b08d0f0b3415b8f6685db1a1c0f682ec899f1344267846f0a19390e3a587e306b538fe8938ea107c643c271ad0311eae41140618dc2968b0b34159907892fb25f45764ad5961a2b545a28b0e99373dcca50908c89e738cc5c984f316f50a7e11e829f0635313664d8c6d193a0c446264e3389ea13e46774b4f969e2d8a718cb4706222d4a57dca85161e3cf457d4e2ba18e43641f090bc9c4f41c47848f8105724182712cef92275215638288550a0d268e4d18cac853f08ac14f83189c474f6c10a4e1fa2a23ec488e80c31c05382e2768e0a969f2d3c5b283111681385e5b18cb30a4e31ca227cb7319ba149c63e401f803e113a708c51f26b23842709c50909093846a0e84e909d62dd2705c737239e4cfa1a5c737069649ba1d7d44f075e4a32704c1f717510b8e171872e8c4b0c943124dff95262f2c5d48e45178d378e1888a909bab13bc2914dcd8c7204c26e5c67f147636e6377872e93a31c844e840a181420f626afc6df1bfd346639d86550e1a48f2674c5192771339e366872e88a7114c1544b79831a4c3226fc8c3199632fc26f8b6e91872de44614cd189c6136c64b4689849e40422ccc6890b31190e0ae8642934b1a244d24b8d971a38aa651c57d06cd2e361f4905a96db1624347425da08e09747ab4b4586222b1a4becaef15a20c445614143849e050a4a9c97d12a60b1c79746878d0e0bc24d0c9a114a127564ea82ff26c927564ea8aba95f3125c39746438892127a1c5c38b089e190a57ac9211cf5271e4e38c9695af1cec3998d049487077c6f049bf948626fc0d54a43827a04fc53a456d8ada15c45218fc0958b121c15481aa95670bec53b4a6f924217da4b3c57312cd29b613c8210947b1cac39186b48da71b4c36b88108947162c2514a3b8cfe1ac251bc05712c9275e49085f493ab0bec55349d3961604dc5c749d1807602643fe85fd025212824e6c57927ee17d24e5c307043512c609b84b0939318f491649a398de) (ReplayFast.packedGroup 6 0x8ec0729183053e3804766429f8de61be4171838117b5061e37986f905c6267a072c263070a4c2c3a8829f0f62039443b818728111e3e17783ad0d0f4b54216437d8de61be4171838127910bbe343837d0732242496a82ee8d0f0bbc1be92030e461a1c130927b1c46023a343c2ef241a0df41cc8a428c7b2d341908a791c8a2cfa1cbc0e727b50bbe18382ef06fa0e5c2b983991fd51226140840f8386481a1cbd20d072d039e0bb80e685df4834177439789120df2073c78f242a150407342ef86fa0e642168faa84fb528472e401f84fa2644177872b003d0df6906863d0ae60e5c28d916b0b921a1c31e8397081e0df4180937f0a364fdc901872103be15cc9e186a5047a1724a0280bd123224d449d91c907761f6c8ed844d07fe24744554919820240b471c48ab8a1a111c8358fb08d0f1a9ca22437d881e0e5c11e86a5283240041be83011cb113de66b84e31a01128e45582a2888f14340a2866b1c2238cc27b8cf315f5103e31e8a6f072f0e5c31e827b8e860cf40df826124524b54a0c81c3047a17bc180830704164004150827b134e1bec377890b10a63e5c31c8973099a02ac18b9042833306640cd8e14872f18f417b830704160e5c3a1833d0382074496a85730b36103c2d884a3085a52b4527440f8e860cf40df823d0bde214c7dd87511f2e18ec31c8145099a0c5c771429f847a4f94051829e872f08f43a186f31216214c2b989190df6098c19e81c3038206fc96a85ef04763a841dd8447072e2d3c9f2840f13050e5e485823d0ae625ac171898320760e5a223c3bb26161a1c223839711c64a2a750c263047610a41d5930b20ae08f44c1809a9c2f1bbc37a891887ff0ffc245409ba616098ca048c8d01352d3e5a787b0991b4d8c9f24b4f8156231204dc09b083518f6906863c935326a45a789a31fc23f7c70b4b53838e13425a6ca8b1c8a2d324f1cf2b1d4225724c8c65304f525fe6468b9706422d5a0d3cb53063e069a48ac1d70a5113de4c884eb09ee341a31ec63d24061c8c96a86a5280a08f44bf8a4304c249ec4f1837d042a3c9c0ef8915039238e67b389a692ff18f496a92030e46501418082151c72098493d897e9c73077c8de8a3ba9ce24524f1d2030e460c0410a8e4713c6098493d902e93c746f4901871f04c646eca7385cd013638e231ec23d13c60df431e494783ea399231ec9470c7a28ea4a3c9e3280a251c9448301205e08524a3c63d085a278c3529473128d294e9e18e7e947710b494549e38e8608f44f194e30d9e28ec31d88530b2208524f1c743067a06fc31e842d05ee28ec37d89e314a6121443e949694a71bec2f8842d060e19b431c814b062e44ea51dc3011475278e8008133085a52b44f18a4b14a629144fe8a511df23d1a51dc5ef0be21d0c838863d14763cbc2434a3b847a28ec2169001295a278c52a8a331c8a2942838c63d085a1a1e0a2928a8c7b18f411e837d078618f411e8429077e1a1c205897310a5388e1808e22a077004ca0448d791ae148231ec97f0c7a0c04352928905460ada4d2c9a505c53a8681d8ea101e637e2778c3011de125fe180897e8c7b0c0431e897e9e8f0c7c7a3506f8e761a6a31ec3c30e8618f231fcce70a0612a231ec4290c2608f434388530c7e0ada25dc63d097541ae79982d122a941a661b80f308c1418e2aa837ca0bb3b24a508f12a0b74c2c91b8426a0b305dc9508706a0af02aca3388c4a0ab00b401b8da0a05f238c10349b3936640ba828c2e527dd0df6352940506fa1ba2816d1a10213400408f812102112fc62e9866c91870b34a50902c89bb49fc8cf93da862f230c26e83168f1f05dc90a878f17e209ea323c8530ea2191a81ec1fd042940de1828206a06738cc82147958f2a46fc2434615878618541df437d86fa4ce241fc607107d2b5e56b87370e7a342243bc0e510ed185649086150e5d408ea5090ee8d0f1a1c21645378e4614da254c721095136b66d6945a8b330e342cc4f1b8b22214a204d4a508112be681184a0923f0b2c1668f1a89bf162448f44bba46a12ec57c84dea05f0b8c7c8502ba88e39fa812d13b2282118c8774fbb847a17c43a88700934b1ca44d244df8c7a48ca18bc8c3062e137a7dbc7212045137626f84dd09ea2e1a719ce3328391a1e1e183bf070a10a219dc687067503e605780f896a72e4c1908b528d0f1a1c7dd82b320f50ade8128fb7056e53427dbd07905663eda812d0db20c20aec7c050238e4e1cac17150058702156a744c9a7237e0aa24cdd00505f20bfc5dc499797ae0bfc54a44d18da21342230c99713361184744501f943602bc592500b94ba02b45b74f6d9c223db466b4fd581e643b2731d4191b29373e8048dcf01e6398a527ca5514a2225c52746978e76536439d86969307241c7ea89829ce340548058f4f11d6392a6ebcdd701e639c247dc1c5039e23ec07280229f3b44541ce90f09307241c7ce4391930648621c7c38f0722152ca15501ba36239aa4c1c98321e53fde6e98ff72119102620481cea01f408c81086dd203d401654782fb15453ffe0518eaa9fef0e7484a4fed83aa27ba7f1c1dd03ae27627f0ca7b1352149c5674f978cba19942ad4499890e12647cb4917922e0302228c63d08a13f56115855a839b073482345e98bd2405a7e3d08d11823dca7b4c57d1ed24cd2500cfc7016a)) (q (ReplayFast.packedGroup 6 0x42322f3d1a324c2052ca2b45c78b6e1ada2ccc65d0dde1bd478d4595a69a0b121bed27306f90e4e46583928b270eb475d40b38e8202ca2c7c60f0b31157628f8ad684ef072413b41f183e2257a2aac1ef130d154e39089bc89ef018c10844d18ae612ee2d8855a87f30fe455244a9858a520c15844998672501c19b448d86720cdc391939e890f0a8c2924483850e2fca230c24f174a28841438bfa88a702b472543f997fa2eec7228bf686f3093c58b8287164d06360c68eb4863702bc50a42338b9a2254119429f841608241e14299a5a617e20a6c14d053222fc2fc829f0602249c91782b1037e51cca41922900164d1a152c3c3077e10a420583831f210a8e0ed8fe2829b0c6c14c80c5079a22fc2fc8399134e0b1418082a5054646fc0068019025624a491492592892173411a855d0ae64834283814d0b2a460c9f48ce707f207d4104868f1b2612341c18379049e114c6cf8c3708c241a4a2f8a1f1416391450d4453849e06ac5f08baf1cca2f921bcce610d56410477a837906b50e163a18e3c86370a642fc88bf134e0b1418082a5054646fc0959229289215ec24342c98ca61e6c13f42c586360b141c282c91d850e1616182c11d9d0c6e4bc82f19cf63de41678ec0858f120c78582c3058e3dfa153cb9109c633fa14cc38509324b4c19c8721066e070415386a5280a114c131808100fa173428d8213040e0a6417842a7a5a61a9419c871f066e06fca0c826106360a9c1584499a5a61a94944892705460ac2245c3ab0835120e7858f871ee111ce27784d717150b1616282bf058e3c32229ca6f043505463908150889b11cc25d4447824e0a821c2c385051b0a341e894ab1d9110661d2842920b2184c67343ff95a60ec410a43939a3613da1c2c01f008a0e14a0c8140870b007c2bd80452906050400c8385071717cc2e68262870b007ca358477047a15ec2f784a90e8624a4323854d04c60cf40e187b904710bbe79482cb1f490a3678489451f01024e049842c8333368c76f839f1dad06360cc855281270e944b840518952191a00fc2ef041e007a00bc0172179007e00f906300a20e14945405185de0a340288093031a0c04081810b020e4834131833d1d2a098c11e81270ce208a4150428d81263672111c6a50549063617782090126088c01d826113223e8c0c6422385de024c1318223051a482415a8301031a0a8451342b591c64c82146c2ef04124c2c049897a831b0034ab34093803e024c2e3921b031a024c183828d015639b2146c18d01260bbc040820900a2007c0a281410b8e1ca41dc83ff280a22043d6841d0899063617780510106024c1dc86130fed024e1838092823f3c1416890c08127007c352933901260e641808f2f241a08ec24382a9158a417404dc1370c5e2dfa049c2ef010640041778209003e1a9404d809301ab3ffc131409b8602391a049c2ef041201441dc8083241a10a420d809b0392070c4c040618cee054c146405180c20bbc0288209003e035404185c724363e6c0494111831a134206ac059075a3d6a030c061003e418a030c2ef00a201fc00f841900c20c140418059280a15541c98395056a172c5bc838b01aa475c7698f2e80c30144177841900fe020c02c801f280a15541c9839501c20ad42e58b790222111c24c8ed311ba120c08f87d303be0182223c4470a1a44ea20cc2ef00b2020c00f9405072610841ca81030216106424c82ef0206042c03f890288330bbc352891b060238e21c5c0bb0bfa4baa088c1e1245627440884051860e007c776801f060201441c28795134d0e1600f83010d4a0a7e72382b6830f408c7d2405180a24a2c177942702460ada028d20d05de0eb4216401fa5aa0bbc104801f05ee483411e83990bde17c421692f300b219f467c8085007a0144049c187207101461cc809300a21bbc37a89731365014624590251c4a179c66085a31985007e18392d505de014400f93d480a3483400f829f00a202ac96a822480a3184c212823b04c6460c768401fa41a0bbc041829f003e0ee42148613041202ac11e85f1077210a4034862b080e0fe411d88c504c23d5c8189027208a3f1481a8fe903ca0d0c2b1858300a10a7e90692d5053e007c21682ef047646ac766920703864f5420c902a853f0bbc041801f077210a414f8083041201f43a19207060206fc0e1841b06fa098c04d80a31d564a844838e4711161bec736429f803e0bbc2f785f101060ee4214823d0476082403e930b0e86481c18081bf0386106c1be826301364a84483888b0a0619b44d2829e86fb08f4a0c87fc853f020c0518eab2542533c47084530c7e2b1482e895d16fa04dc9ff401f803e17bc2f8823d0cf9007e90692d5003d024e11e837c803f024c00f8225885a40e2049c01f05de0eb481c401fa41a007c96a82ef0412024c0c3cecb261602aa049c09305de039602c8cf8812708f43c782ef041201642f785f1047646ac042800d1d9a024ca0487430602250a049c28127d2061c700401f85de02043c782090bde17c407282610126163c00f80aa81270bbc041823d041217bc2f88093053e08943a189a4844b4ff45ed85930e86339c397900128321bbc24589c91d31024e17780830102024c06040e585de08f4040878f041201642f785f104c6039439580ab1e8208941c58f5481cb098c11e85ef0be2) (ReplayFast.packedGroup 6 0x4f72125c24b22c1174e87a90e707ca43c2233c3eb1c9111766d78bf0889b0bdc854424b84964c9c87f424b87da0fac75841ef8b160eac58041259eae409c01c81250ba600f434f8e9b0f4a0e6412590390ee2016404280ed0216040c08388e7120239540f7948d0ce1049610790271eae1a7c05b8e9b20721e8c22b8399155e10342c586152092119c22e903f024a1abc226887b1eb5049622b86152092117481f8125282e411c7e68afd206a195c2f646158d5a1eb22e9d08b1d35163e0948afe8a6313fc22286370a621c9c78e44d18062405a267c02b1f11128e2c786d088ef0754057819e86774c2c30989ac85cf010c06341e7a6fe0142039c073109250da06dc72128f1020639d88b080a30a340288081022a4f5c3ed80510102539c79081df039e036c28e91bd06020a3408a93d705ce0cec85c867d03be539c79081cf01b614740f383db0aa2185219dd3d70b3604cc17b8423288a0f6c11a824d03ce2eac58e8bd5152a2f5c18ac15303a61ce43df4143808a212a040c051022a01440408143079a077c180887682870a340a281df067a1c7c02894e7241a04348de92d506020204146881f217208542a5854d03ea0cec9818e470ba60c540a186e508fa133c31e43af8a0a1c1219dc2772375020614682e71116007ca358477008a0d9c211948325aa08f404042e780a209aa089c72f05ce2592028c28d022622fc1d794af0ae608f4020801f112a520c9e884770b6214bc028808181020cea1d7c28d1362044c105828d047a010413291a111c6520c7ff8125075e16d42d88111241a4b54284839306750ebe14691a1024a044c0209483041609944718145017608ec45f893b126a03b47e6944529921ac437981df241a479428e84a3075e1342379c4571fe61bca089c8c5295e231445f81131129231614688c51361044e1e082150b2e044a462c28d117e0104a41893504ca077c19e91e502261c7c2a5831927d522fe816828c8d6308fc918923727d5134626883930d623e746fc46f38de6061a45bc8b71c323a9a45bcf091cee065c86a44a384ca14249f586d909464c0c7b348b18e7a2fe2455cb25153e2fd49e68bb48d6337e47d38a3f0d611c5e38b9500909715dc1b3411f823e3dea3e3c84b0f8e0a422a0c5410a8a26da089c1df0602479408948959266007a445c57b003d2206127838890ef46f440fca3b04291ff636780b28dc74d6c66e85e319b118ae211943487132ea45e58bc71cca2a4a153c389054d11ce3158b8908e5050e0a183f88dc31b8437190528fef412c36f904c8c7b0e4c86a4143828625fc195863c8fb7007ca5747d3a5aa143234cc7110d310e561c083948f5b3f349dc4795a052440c30d91048987130c283478f8b461a72394c8b120fe3f0415c8f428adb15b47ca472583da018c01145538aa61cba37fc57d26291be65f985a317e9159e2be9342894b3edc2524561a2be15848848567220d15862af856122151bce7d593b50e4913067ac8f7a848324f412040a189820282374c7210e4e4b3c23f86fe8dcb2e3440f45f58e4e1c7c2fa46b190da1ac42b5915c8d6315bc436466d8aca15842af8fc08a5346cc7d94081a80a505404044e38afa4f02239c4e319f90e2628f8473199d0c960e98fec854b1cdc2944233a26e0a8c5b7401d849e00741264143964a2fdc1928bbe814b3a94796819521a102064aa839280fb0fac1f08f2480cb08f406a8065041e0a94323807d01021a0435840818af2273433686f50dc901f61528065041e035403e868128d901f622b86470af20a94032808100fa082410780d50732273432e80a507720e240a140a58cba1bd42bc80d5047a0eb43218685004622dc19e8233018a06fc0e081c324724bc4052468f97e62fe455090eb176d1a1698b86848cfb2f5c5e98a951c8a2eaa2aac6fb02990a9618382a501aa10540a642a58cfa03540a6865d06020a92032c0650aaa16dc1e1455580ca03541cc823d029a15e44e686f5078616c434785550cda1b962a8863927b22be22aac9cd0af2115c32e81438aaa03140a181868d1f01941e1814d047a03541dd89cd0dde1bd418088bf0fde3e4220ac5790829194e0fe930a8833125c20c46358bde287a30ac2b71c8e0a32152c3cd0d1e2562032c0d50c8e15e403283070829019635586470cba198437786f50af208f41808377067a07040e180650e561fbc3f3861480cb08f403282e30b963d4415240658e5e18d47c88b6d24aa0192323c307029918d65b68e728bdf093ca768bf8854b035415244e18e2213822e9ca9517ae2eac7328bd289a3249426544199242401220ac8bf0cd90a9645f82a4862f143c289851519c109ee992865319b9035635592d3003e191c355881701aa1bd437786fb0af2483419e81bf03861ee432e86390c6a4bdc1b584cd083200fc18b89e281ab1aac96986ab003e191c37a85ef047a483419e81c30dca134410583b1074e09ec31d85d301aa1052372c6ab003e191c37a86ef0bde15e411e86e50eb60dac397800901023bc2372c23d0c8e1aac40b859907fe0bba355c6470cfa4e34776467da0c6191a270c7330dc90e4e1c988cd16de2e4c2708b868ca74c945cb84ef1a0d191e069814c8c7f0c1c35b42ef85de432a317c5ef12e9027604e89b48c572e245c7460f8df61ba22fec47b27f517c68558e6b07da))) (q (q (ReplayFast.packedGroup 6 0x483439c81d325aa07ec66b81370ca212c417f94031996331c97d93cd18b507ee96a81df1fbe39140fd8c6093172a545eb8fdf09622f4ca988bd08ea7195447f464f93164dfc53e8b6916e64b545ba864f028a19ac3a9498ba5aa261e9bf8983828a260446a91fc930304dc53f8ae492ff168c3864979828a3ca2373d1cd0dcd0e3e202838e92e32d241888b9492d7222c95e465f8ae61aa435185af1242197c4eb495f8aea1bec93c916b0b922414776446788ce44ac1ef914292b30e74836495594020c6c046494ba17a43644758f80907f0ccc41f43738d5a0dca4a2ca1718ce09aa2b2c56b0aca413a4a1d169106a428249ec475026124ce33b906e925f0d04027839d1c8524ae7549226911b10148f14585809e1614a2e4073873e013c0394709804e5102139c60704e51a66384869888df2234237836b0016003472b4109821224aa164c0c1142e03120a4c14922620f948a84149829244c41f090fc829344f489883e91d5e010c164847d02120522164d131125e3cd204acf9f093a467c4a5849f0c861c843938095012e070416489ba925f0fa475793c522b1247e08383b30569247623e814487fb15a41fe459983da1662225c54d0895246e083898a864b075c192486b911621aa04dc13d01352466711821a8a8b15f47e142538202094a164c23d0591112e2a2844a8cdf15d433749079482086a182c30528dd16d6135888b04c5007600e88d4813b0f7404e83d6897716d425d48958bda084a445c88b120e020ca57889527b9241e445811523ca4d2a445c5cd0b7e4b542f9888b27b916fe2df944891f32ec474248f7911617ca42ec4990e034b5406a4499893217e43a1833906020c1c90689c6893323dc52585db193223e43da8c97085a077439e89190e02029c130885d09323072380c4d3120e2d6426987b5192e13ac2788cd11922327464a8743245e1b340df92e30e0124663da8c970e7a07749028831106a210c428932b183a4a249698c6d16b24ea464e4907831a2d6247cc01f1116470c47b920d085a0bba47bc1df295e480c3a493dd112a007c4458615232a378247ac301060e3132477c0df0f7123369b681f0817f009405f8d9288ab4f2c25c85511f9e1154a5e81289197041c06244cf80721594127947d258a497a110c04f0056133c80b886d28021f6c0ec879f0e72500c11047f7880a4ff23b0c76109f213b45af47619d8e32b21c6c38d26ed128e25182e289bf15cc71685b909be5012088c00b01320442370d00f0dc21fda306c60d0ec1164e04c85928dff120437f4239a7ce08e2462c057042522fe2bc8e16916f3b6c23290429163079c10d48998b9622ea43bc0d705891f0e7db849c85231f0c148484980962072234c469125d207e127886c809303b411d8797009221b23c4c5791fa61e244c789cc8fb71594a6a839f11ed1efe2b288f70f091dd62b2839f009e133a0fcc1f913b51dc6a1e948f29a91db61df840507851d86365929a8917122c3d8470d8e1a54523a5c6591021090e39082428de7035413546e58dde242c3b046b18dee1bc428c8fac8c7f247c08f45e98ad617a22ffcb9d17aa0a1c508407da3d601f478a83e51e2114de395853712b21c0a18dc31b179916fe2bd94af0b7e01946ce45bf8f6a16fca57842c8b7f15cc2bc94af0d6e05322d6c23512050a9e1538cce8b0722dc0464379a37e4e5c9914281a7060d8a0abc775101249da046c08d14e503f623f9334811b02342df8b2902ae0c1434192b101f9055e58c8157163616fc59485b7241a2c9459381db011a1d1c1839249164638dc41987cf01fa4dd40e1828103ea0be49c040fda41a2c940ed8b270b0627dc71b883510a245a441791ef107616fc0448b2b0e6e23e447a8b1706f2181c07e91fa8b074834592937f0b0516a634192b082af055c9068b2501122cac39b8b272a2620cc431937f1652168c17f8fb882af483459281db13ee022459587372a2620d48b4806f0b5a055a044c0890b7e2ca2044c5a90112198431f45bfa41a1b9459245a98e864834592859b0b5216fc594873b2a2a20cc4318ddd163205c449389f7162e47ec59345bfa6fe16dc11245a9a41a2c942d48b2926fe16dc4fb8b2706f22c6c39e85ad924e549c58c45a98e86483459286b11c8a499c58c89f7124e0de22c1c6e51651022696a89f7241a2c9447c88f5164e1cf4850882f106a20ec8f7916910a2160c58c8927162e0de4303932b23f61b940444583a41a2c9496a89f716424284419878302a60be49a44157962e0de48b640b9819e181c14385ac811b29cc9068b250172023459340fd81124caa05ccb250dca29ca046c08d13ee02e49bf8b2881731c8c3589266811b076c39e804b0bfe23e447a90a1113220bc41a883b23de20248b488510c4e157c0448b170c262c7c94f931f294e4e1403583e9011650dc3b680b88113157c0ed850f0666033c41c8271113a03f402685830b7e009c044806f0b5221143d4874b011a4cdc0ab878c8dcb1b9435881f71632249c1bc93dd13ed1b963588efb14e51ac61808a731c8a2c6228ec5cb11dd0fee0ed83fb02d908d6358803d0082539c0ef8f210a3a46f4022800b26fe0c04028814508f211fc99a89b925aa4fdc1358235049a19f2358c0450fb51abe00f85f88caf4dfc31ec66b00a118de00f826a8c2b2b4c00f45ed841e) (ReplayFast.packedGroup 6 0x34fa3ffc25f29a91f9e28a85110a2632dc65c844519691f861cc92dd0c7a36041db8d0e8fa3056469f47c987c61eb60ac8d4289f7144428783e709f51dde0ac8d1e8e13022c96d91990e111d5e42392dc8e630e6c96e411ba5ae046c3ab4717849e3f52359c75925ad18f628a8513009e0e741bd461587c20f2a267c61b099d09be28a851304dd184620f80d486eb01bc1ba877702d515fe1db842c88bb17e479886b284670e644a784470b8208cc80a8dbf1e9e39c42b583a710da013c8064233873208cc1d38f711ba242bc2b5881f009e424a119c3991cd208ca223c399076239c42568232825b522400f93dc8253034c5588c33241a30bc09492d3186a3f7c59a4129860239146024119825a0562064c98116d1007600e937f019217b408c85ed07a61d0c0f387ad19d2281422e40c9a5aa051400e8c3126fe30cc39c81ab05fe19ac61a88b10ca2020c79c8c1f0b4642cc7df8301057223e4602401d83be037c06493750039036e39a93788193243401e80410219007600e93dd00f74b5432b401d8396007494492d50cd6037c0ef80830bda01ec493844701921e5c30892ef025215fc3dc80db0679032649381ab019218543da809a8c2b037c996801d0c2a09aa00ec0c925aa007408cc65727b9007603f801d1bd608249ee401d81064bbc2fc8fef049e00743da850d2065007633582090e624c2c00e40c983be18f404180c908464b540ef80df021a029c3358f390232235438b92890c2214347198f3b0bc232046778b81063e05ec55547178cd63ce408c85f9138a2f9a31ec63d27b9046608c8cf08c7b4b54335863d0d7317b40f3463da5aa19ac79c8ca101be18f403d92ef041252cc75b463da5aa18f2308d2d5111650ec47b87fe8bf7093c2f18de68b0742e42c141999fde06622e6c8c5264116ae12387e0857b0af457b82bb114d159699e84451c75145e06a9488893309e42d5444f8bc21b041908e0a86f32a8c2d18aa08443093c5cd8a0f050e2f220ccc1991d7a3b5c76f8da30aca08821bac1d925550c3e01e92e885bf1e6c93d42d58b9a222c06a85fa85a73e14a5090be854f4db411b41758e86480c0ba423f83b6074c5b7419d826e0a540ce8e8483ef27ec2d1871682eb0c1c18082f703ee05d451a8c5f15860a9c62d81e3018a2d0c0568517047d0a9ea8a883310621e0c8f48b43015a0c9c524417582ea2794183830103ee056453e8285818a0dd211fc159028a2604707417586020c1c0fb82f702b205d45308b73018a02b409b8e0f028a0ddc5b98137064e29840568cd902b2335439e92952722394c46884d3054e271c2148cc907061114410889282eb0a14180830703ee08fc52f82d319a61cec1d1883324de134c5b880ad064e10043088ccd02ea05ec1bc923118f50b4e11f8a5f06020c1c0fb815903c6031416980ad026e46dc707423f850a08fa169c285047e2dc2142c1d903a627fa11fc7390cee054c180830703ee0b7c11f81e3018a145c0ac8b691402051444d423f86020c1c0fb8e4502b203145b7900b050907de5ea8bab152a2f5c50881530cee1ce40ec82df179a0ddc33e4159849e08fc0ac81f717562f5454a82d302a60c1c5eb808d0cee1ce40e98e4505be2f4c1bb8bcc85a7093c11f808d05a608fc1278bd91316260a169c30702b107de180815982b24dfc0fb4159849e08fc54a804b02b22f5c0fb8bd5246e07d40fe8bab089e37cc3188bc2833b0a5418f817b0fa21f343c887c90fae067416a82d3148e0c3a11fc159124e4a2411f92d526fe25f424c8cdb18fe337463087391c8a0a5466b8e850c621ed43e588f510c2168c6ee4499a6fe4b543f3898312fa1ae46248c7d1fbe126463c46b9a6fe1ae462f91d1241a4c9235ccfdf062212c435c8c5a8fcf2d0c5b98b5106222dd235cd53118b112661888b51130612c4a988c76847f0564944892701a6483435c89e515d22b0c568807103ba19dc741897d14fa0c7c0bd9547035608fc06a84992a3a2baa11fc295047a08fc0fa82dd04ca1f3410e87d7061d1ae60ac928901a61ae44938a5f18f6317466c821916e11ae690680d302b24a2449388ad03ee0bdc06981592512249c0ed873d1c6e20cc418878323d21ae472282f516e51ae651a8c49168612260b980f30d7108fe24487e7047d1ae618f8a48889f0564127804b152a2eac5e98bd7128e48da0fbc7b502b2249c35c928925a60ce43a3897d115a113c0ac89270f6a1ae494483390e8e4b4c4be81f7115b316c52e8b6f19aa086463c444f989231842938b4283ef07dc22746b98f6a0564493824f17aa2a545d58bd30c9f22b4046426384c6099406a8cf88bff1ae42d98948808f0d840234411a7ba0352119c24f1f8d0566327815919b648346698b710822034c66c41598c9e056452f85ff241a4b4c0698cd304662bac17b830116e2336409b8c5d0e764e4410c893f10ba31ec3248eb28c9f193c4c78c2b241a4b4c0698c27155a0c046148e451805263e3278b33241a034c6138aad1fbe30a2327c159050e27fc0698a6113ca483452e8fdf1c8a298c1c28a348bff056412785fe82b305649bf8b7314fa4f74906830116de07ee7228b4282b307ec90692d515de4dfc5768ae902b220320fdd2d526fe077c0fd8cdd241a33542a482f7066d07ee96a864f03f6336c7ef84b119a654c466641fb8c9e)) (q (ReplayFast.packedGroup 6 0xd046c580ed015210b40dc839900620e0c25c8d271b0635ac9cc811b0eae013c6c883b71a2d022e0cb823b0a2a143c0458cbb0a1e065c11d808b19a62dbc6c5814b033632fc44d84c9289a17d48fc83868337143c5748b6f049e03f409c8d1e8297143c0cb823b011635dc5748b6f01fa362c1ea84050a3a0e1c9b4814b275a32fa0a5c5130a1e331c4cc8d8b113619940a581c70949022e6c582d50a3a022a0cbcd77004e362c289850f07ce0f7420f819716de2e0c5af8911011a0b54045835307aa101c123857916f6106490d85990945065e07e8d1d033612140ac8d45032e347a242c0271a3a0fb46aa43dd81fa009c68e85150a1e2ddc65d8af107ba0fb409c8d2487cf0f9c6bb8d1d0a1e10b41e780d501160e1c5b743e79a3a009c28783ef02b22dbc1f381971a890f9e0ac80fd1a3d066e07e8d1d032a066c69243dd81fa009c1a885150a1e229c2428cde879f407c5e9438781fa347469381971b1d0dd60138d1d0a22143c1e78cca82a3125c67340fd828a0dd407e81511b16144c287847f08f20b5426484cb0e4e071c99e8cc686eb03f40a88d8b0a22143c1ba847f05aa332a1bac3750a22143c07e851519c605446bb841f0372332a1bac5110a1e03f46768027194e0b8e1a98cca81fb362c07e814485ab009c68e83e307da35c20dcc0271a3a362c1f183ef07da35cc0188d7082a305141ee82e3011604cc6bb8d8b0a22143c23c81b902a20b54202849d093e1c9c0e384cd19950b566bb83dd05c6022c6c58479026606e416a81518a2a14440a88405197205fe298872102fd054624e8151093d06e66bb85150a2620a465b841d0842324c52d851302b206bc0dc81bb06ea2b9a171c3dd1b160f9c23c8d8b1aee172c20c8579004e0d4428885130a1e486c28e801f0dde36b411e840705c60e1c3da8cf4870f0e1c0a543e79b1635dc2e584190af20f741f3863924664ebc26284c7047a0b8c2038cfb22d6002c2f343e79b1635dc2e5841907ba13ec1f384d18c22147220cc5790dea17ca1f3c0271aee362c1ee84fb080e13441f385cb0af21064377823d05c50f9e289850f07ce329220cc4191b1513ee2e585791b5a17ca268c5cb1b1615e490d823d0e821bbc3ad872e8833172c90d43e78a26143c663835319d50f769dd8d8a879f0fbc6c442d58a2a143c65d408b804e34741f783ed1b1d009e16a8d61004e34746bb8d8b0afa0e641b1847b08ae4f0437f8d231a2236146c3808b073e35bc33d8d68879714442878cff27a633f2198c0af14cd0b566c580270732358416a857d06c6212c00783310d521a8c32d85cf10210cc601383991ac2212c007800b1b1615f41b1847b126e0b5419885130a1e16e4a22858b0b1a0f743e193e9272e372c64682671ed22fa2198c57d0b960d8ca0a8a97117d0b566c58d610afa009c1cc86ff1a3a3dbc1b1845705aa0cc404583e70eed0cc66908d51059634aa16acd311a4a0b2c6aa42478aea172c46a93c30d521b920dac58d03da505c2e5874b0a3505fe38f856480631bec3554027804e00c2081c17f0fea1acc6be40319a4634bc1658d52804f362c1e78d1d0206362c268802705aa06d40188d28836b14542878c9f0a56323c5ad80af24062932018c2470476362c23f810309a210146ac80311ace362c23f860e806300c438a8515036a06bc387856b09f60f2c4268c91100a1dcc19893c685ab347401382d4882f0fc40ac42d59b16040c2688d630a1e353c0cd920d16bd091e6c5810309a214542878847178e2f14202840b082e0e42013cd8b1a3a040c2688027108e362c2688d63075a343468e84fd1ace10646ac8d3f07ce1c22013cd1d1b1613441d68d0d048e362c6ac847f004e145416a87171acd0b563078d8a848f347416a8d8b09a20eb46868821279e34e4694824729a90b566c584d105aa34a227ec3f10fa10b566c584d10f3e45e416a8d590f664f3c69c87a709fa48746b38579258113f66c5830928ea13f23d3cd8b09a21e7c8bc82d51ab2101428a850f1ac610646b383f1266a32ea20cc4051b1615e4a6193c328b6006c92b86ef0dea4fd431c841889a30e9437f41039b16040c40b8d568207362c08183cf902e356a081cd8b11ea040c2ba84d10ff21e9c1e78d6711ee35642e593c324f21bbc37a823d12164b2c9788dad080e25ca268c69302fe34cc1068d0c879f23d4694856b1a7e093c268410391ea35942c092dd22e2211408193091acd040e1e788f51aca4b743fa882b0ff21da447b8d590206343402793f91a7d23de6c587f310024b6c1f38d6328f634a427ecd4f0566351a081c5cb007a362c2bc85110a26143c9e192790db61bbc37a8d63047a353c0cd84fd08ae23dc081810b121923de213840705c62d721e7c8f51aca4b743f988011b160b546ac83cf010623dc6b380d50a3923de6b292dd22e221142c093091ac90f3e47a83be85ab362c28a92db068a0f3c1f38d391ace358c2bc86fb05a923d640b8d8a8c674b740bf8d14812318cc08e809091ab172c45f851a91a30e6c3abc757292922c62e4890482ff1454289817e915b00b401b8d0a8c3f18548da861e914f14542878317088a337a44dc5110a26143c66384451995211e1278d3e9053144c2878cc68d271454289869289f70fa41f78d588117022c28a851107ce20a427d4821874a0eac6b247178e2e) (ReplayFast.packedGroup 6 0x1cac0f386b486eb0784aa743578e461cac57a43558b0e1c8c3958fa90bfe47b21a9cda71e0e36821a2c7270d020e52198c05f14150c5e135858286230ab480342e38e5e1b444ad41618ca21c32050c38f03de1014004801502c21094050852d11f50b8650f8a0b00be286a16acfb507e238ba015c02b14c90ae60ac9010852f119c2e9426f92b24252123ca690a75072e1d8821a838f16dc9dc41c581fe0034a0541bb84da072c3cd41b9842628dc10d4003800620fa0cdc00305c1065e001881882d3000c9c3414b80064cea08dc0030f19045e001871c820f000c420410380061e72072c3b101170ecc10d405f8e76276c0ed815305fa19dc02f88330a4a134c0458a21011a04dc0b692010efe19243e589292aba3a12045c52509a60b5c26c8a191eba0c44506405f8e76076c1d1405d86020bdc127805f00ba273c0a98a0b0a924b545dd405d849e2ed41278bf300ba0c1c5fa405f849e2a7c1278a8f09d60bdc1278aa10e7a223c4198863060e2a8c33b8df480bb1ce43a940318e7a3a1c4e74027a83240b48c58e26800b15d44b74003820e00c46c480271b0a35dc00180051b16022c02e845708fe11c4691805f006e101430f8d6e80bb362c6bb8003000a0174045405f800600146bb83ab0b160a5c3ef405d804e36146c580050d52017448286f10006162c2ba823d0da2142a02ecd77004e361400180050756362c7ad840b00ba10943ef892d0a5a18e4238805f0e5900c60138d85000a257c6c54027800635dc01387ac800b34bc00281691a95009e01383df07d635bc3fb8d88800b041c6bb814b004e362c6c38d2f01ca35f408b8d23000a116401840059afa045c69183a1000903960138d8b01ca040c69140e58742362c0cb845708ca361408d80e5276e36220cbc8570fc60ae43d48d49237e191416b94391a6d052e0838d111a8634bc0a591a91ccd000e0018d6882d30afc6a9414b804e35dc0018d690b2635bc1a28615032d041e6c58d610afa041a08bc45f23be215a083c003004e35a46bb81091ac10246083809082130e948ca40e582d246d430a4091875a0392045c5750b16506a002c563005a0d6c3f18813004e14442898f071a8210f408b91a0800700146be8d771b1618e4048819b01160db40478109037206ec0a584d3283e046c0018d888297066c08488ad0122022c1b6808f0c6645c43f181c50ac60d6c0a58d22838b02446c341bb83360424456809101160db4047863322e21f8c22b835b0ac6361a0dccd8b0206009a0cdc19b004e00ec0028d8b1afa4ecc691419b8212024400280271afa35dc6c3839b0e6223443f9845708ca200408d8003068a065e6c4891b1a79040e02093b28123022c1b680271b1602440818639032e35ec0da83bb0106035406241979b16040c31c8197033606d611e87ef035e152c2c49405083236e20d7c7ef0aea505c458855a833702446c44197812236240818027033603146c585150a22143c20f81968337362c28a85110a1e0354308819788460c5c6718af1088a1c620cac2610b7d040e048808b000a009c6ae8d751b06040c687863d0fe620040ca81971ada0d144b58d3a832f009c6c584d127f90656002808b1aba040c687863d0fe620043fc875f004e362c4b58d411a7616141a28d35036a35b2081c0051aea009c48d820d1a7634d41378d40812335dc04885ed004e0edc9ea40918b36022c6bb81951ac2115c6bb8091000a15a40cb83eb02060d543f191710fc2226c20e87e6832f115c04880051b16065c456835b0fc645c431e8d0f08e2344a0cbcd8b08fe11e46bf41958212344404880030ad218f48b887e3101e0fac0028d7d0237009c6c284551add04260458d608207009c053871b0a2a06bc0dd870f0a1e325c647815908423264525877d0c4d02460458d61073a3442001c5150a2615a41f08615000645e41bd87e32a75022e6c5857d000a009c7a284751af900160138d8b085e00149e2857d1aee361440b91951a4651a41cc845b02063442002cd61004e362c002845f08b235dc691803182123612002c0050fc645c401840058a22144c04592d7012210f421d80050a720d6c1cc839d004e35dc6918d111a9201048d380fd91c607c2045c8150fe200c631e86930e62344469b820d1b0d009e6c58d1d004e35dc07e811b006235a40458d2308be4b5c46888150eb2361c3f887e90c7a1a4c42c8d111a6e36241db81b48117362c6bb811b032a022c29681971af900c66c58d7702360654045852d032e35f46c58d770116046c20281951dce14ac29680a1038a1a2c1c0862b00620e6407e80271a3a348c6c483ef06ad065e25c8fcf0b1d065699a808a829711946c2411b9ade34743e480268117009c288850f0116065c65382e30a22143c0458ced0a22143c0458197194e009c68e8ccb07da06540a5811a832f1444287808b170e14546718d771a3a107c1988cca832b35dc288850f0a2a022c67184050a2633d46c583991b0a11c49bb83cb11aa0dd20a5c08b1b1614442878ccb28e20b5208dc3750117022c07e8d1d1a4606546a9408b811635dc0138d1d1b161c6c28a85130a1e2dbc5c18b7712220fbc08d8a03083e2e3c5428b5f06a62dec23892fb168e28e45c8866326ee475c1c6840516a5046e68e80270a1e2dbc1f7851516ee243c2898b83011603f46bb803306a2)))) (q (q (q (ReplayFast.packedGroup 6 0x42bc15c84ad07c20df484c4015857207cc033812b215a0284808824f002a04b40109003211a42bc84f83e1213204bc84a9067042104be7b98015211a404409690af213e15c4127895901da04ba096c12b215a04b4098840b053104c60da8fcd0cb21a92096c12b215a028484f8195002a4234033813107320e7410890950b1a1e2c10f8063072e505c2108913025a17e2098d0b1014200548469011049e3dcc34f87a50fd65284234846322523bfc5c290aa802b04ac00a90ac825f028409590ad07c20fac84c90ab01323df42ab84bf1dfe24148cd4021a11a42bc1cc8c9b1f8e115c84f83e107d64f740109098814304ac8568131025e1a247b98e6b00ce406c0d78ff108162eb484f80b3211a15c44ac876f014242520ddc40b0b7106be09590ad026204bc033888b01aa4e347f39416826304ac8568015215e40448468f730ad61a24735812b215a019c079825112b2426484f909509ee07ba097c6891ee639ac09590ad00ce404480d8211025e42bc84f856b04a2111c0599099211a419c137412fa02204ac85681591cd6472c2fc9099213e0d1477e40a18b16423473585f107c6028484c412b8b36019c10d4021a15611542ab90a6802b02cc84f40059ee604ac0978575000a00542c68207041a07b409885b90932072c7fb8c9b0476197c0104131835e093c09841af9dfe0b2c8044131800a0e64a50908d02570c5c09781310762090400a85b70aea163410381ed0c7604ac25d818ba9224ef43a8822e826315d400a858d040e00340f685b906d21aa4351865b093211d440181bb1242173c3cd81c90bb204c436993bc825f0034097884b1ee60834002812f1152093c77f82d12122429405b94a11a060e5c833909d07c60f84737896b216904be002812f073240441278c9a825f0ec4728400588ae00140c581f3035e04bc7a28cbc835f001415e418b83e6001422b858d041a00340c585b904660af409792591979062e00284571dfe00342db83690799001616f8457002a1634103820d1dfe0064006831703da109c19f80050aa237340c5823706b23fba002c457001a3dd40f685750b1a0054103879b084e115c18b90a72022071c2ba858d03da16e40e581af0d52001448280770c82046219fc57508ae16340f6833f0b720da424c90a704ce18e40d7442785be4a1c00a82df084e15d422b858d040e003418b81ed08761e6c2ad843d038e16e40e590a70d52241403b86d108a110f62ba836924d616dc306866688770b7c18b800d1b9a06fc48b442788ae16340f692f7250e03540d78639214d0b7e00c800d084e0b7c6a6843a85bf15d42c68015040e037c106831703da539c08a8dcd00220b7c22384990b7110ee00a858d040e109c2ba80df08ae3bfc21d86390f723fba21dd0a708ae00347ba442788ae3bfc0068f75079b319409782bc86ab1e5c6f8433f81aa08ca18bc20b295106ee2ba84990cb606ec13f41a98072415201ac037006a36c20bfc4ff02fd06465be87fa81ef06a40d881b300de03dc0c8816a85db2a844ed8a8d23f62a7a059c0b30f6a0ec4216937f01660ec41aa40b387620c1c2bb80b30b72153433486b91b3902ce05983b10aee470c8ba82ed1ede0c5a176c3b10aee0d8c05986b9075e0ec421640b3876215dc1b3800f01661fbc1b182ed0012470c8ba83451f7a2424a0a85f9288a0cfc9da8681272616d4216433f801a0cfc9c986831cb10d562bb93c120050d161d8857706ce003c05987ef06c60bb40059175068a214c2c6905b0b6a50243fe842c868b0ec42bb8367001e02cc3f7800906c64f0444c88bb12ce16fc1e685c9060a1cfc3b586a7068a08444b282df0e0e109a059c3b10aee0d8c1768367001e15342a88fcd0d4a1b244ba8355016610b2210c42d084e4e4c3a281770d0625920e5d3db09320e5a0adc2e502b503a62058da9113248340e584190852024c6d485f9079a22ec2e483a511321c1c07483ff206e044c37a814c8833102ca5741cb95a6072a205c41101aa4dfc06a808303ce1c0477643ed92160e041df43e78aaa1aaa1efc57304350f7602180c50182145c50b43d58dba43321e5c03b04d50eee30d8148873700fc462808485db06d432e86a480db01b41764395828a3ce21c6c4ef02b100c609c84eb0061001635185cf00090e1e4508cb0854b0a9439b86e685fb450c36f9144847f1bc437b872e83f7074c17f8e9082e3483417e92d516ea05c45b5839b14fa07ec33a8b6f047e04ea17ec9ff073629f40ec817116d607ec33a920d16de04ec7228b75070a2d0a0fdc39b05fe29f20b8c2fd168607ec5ac839b070e27fc5b8838d14fa0e3c3a48170870f0bf45a181fb16b20e6c53e8b7101720e1a17ec1fb14fa2d641cd82fd072a0e6c28f838f16e107ee53e8b71073648345b783bb13fe545441791ef03f6056418089270b864bfc59943bb8d762dbc1dd8a7d073605c40fd43bb94fa0e6c0ac86bb16de0eec5b8873901061c8c46d8b670c0a189c2cd8e4513862d0a1ddca7d0736216c41b95150d762dba1cdc39b060e2dca1cdd38d16e50e569068b6e871f05645b7823f03ed0e365b88b5905ee1ed40ac8b6f14fa08fc17e89fb1686181c1c3c92716650d7e1af86fc86f717f437d86a486eb222c93d43738bda0dd4521435586ea17b47d4837b06e6227c212860b06a90dee2f68fa90e46) (ReplayFast.packedGroup 6 0x1d0c00880471d66248c051820b0412043404980c50ac209b405f8d931b2e09540968728817f093c9b6814508ae1b1c7f28159016209f47144093860e0c04051804b008e082c063810d041208043a180111d66248c11e809304fe038c67280bf123a0d7c0a240bf818e09b405f81728127082410582010096248c063826d04ee489c04994a3054e364c0b9cd9704aa1ca4336812d81e6186c2d2874e812708f42a186fd123a024c51340a38e86012c9824047818e191c008c743009614640238579067a4c140e182010021011e025830726261d0c18080c7260a082c104810d00961d0c19e81c304fe4c1410080c7047a093c06281590162011c005823101464db47cb8fef01fe264a023c04b0e864c14100833d038206fc063823d04da093c0238f971fde051470d8e1d1c1a02fc30d85c4808f1d0c2a186cb25ce062c39787790dd211c402389aa821b093c17040c7a5aa031c06ec39900fd031e025834f246e07d49bf81731102020c8de927b01be318c129826d01da0a2c3e087a10f8a1fac06e8375049e023417380c7004a04b4105899b021904b6127821b190a017480b835b026e3b12086ceff0096093c04682e70272326a06ed37f009648dc11e824f025a03742f68083041219c45498379009648dc0ff927b01be0d3c11e824f03be0434093899b1e01037606e824f26fe2a8c33b8aa1154a1cd4025923703ea0d3c8de80a71336023419581730f5e2a7a0b9c7b50c620142096c24f26fe2a8c55280dd009649ec1168de2821b24043db867102190376127804b069e2edc91b81ff24f6037c1ba81df025a46f43db93dd0416079c7278fd880ff4f74028d37f04820834117819d030a014403f920d01ba2e440e98137065616d45c8873525aa029c05e8cd504f6178443c8827190e33fc36c94831e11037618082f70b46092443487910f0e03747188b47251219dc59b8607107a0e3a06ec30125aa0bdc1958a4902e6029c03391bb237a079c10a80dd1e7a081a120c22f030a014403f92d5060248346558b5f134612c409b832b194e16d478486d9017a520a117d37f033a061403f92d505ee48346568d071726168c09b8315060231a20cec19d25aa01fc9068d04833b01fc117937f033908be195920d171d067603f805103be0674906833d0b6a274c38f80bd1e12217ca418318833b0614180822f033a13e41208c6b23a2322a120c13703a609049e68c4a84831b043c9834c845f25c45aa419d85ee336463d81d301da067462e418580fe16849bf818500fe014496a82f7060248345748b0d161e2b5456385a3251219dc55b86071079061603f8133a41a2b7203fc05125aa4dfc2ae851f05ee01fc0c281d702660c7c11781370a9218a4277827b02b207dc66d422f80a24b549bf807f030a04cc18483011382149c58a8437159904ce96a855d05ee16d40538133026e15241178cdd1a12221c0d8854e845f147c11789af1ddd08be0eb81f7071a17aa099c1d725aa0bdc0998b151626168ca80867706022b32099c0a703ae0cac4068b1115b22bb41e485e11ed62f7c3248b09026651641308ebe830b01fc028937f030a16d496a82f702e208bc5448a8b150e168c99f85e10a7908be0b880a725aa1574a8988331062218c4038241049a2e54722822e849b13b417b85e107ee09245ab92891676181c75c83a106024a8c5a542498ca21e3a120d2d5049106169bf92d50aba05c412095131062210c0c28249972e0c045a64185864213b41b8818517290906545844f150d08be1808b4880ff4dfc17b807f0a3e4b5453d81db16c22d945b18b59027619443b085e10e220d2a03fd37f00a24b542da80a7045e2b8c03f8ada845f147c2728cb3193a1d842f5407f95c2464c56f405183be4dd4106807f00a1087e10f8fd117f1087e1d4897f176d08367e68f4d0d710146106920d05ee0c0410f8051042a19240fa822f0482094412682490e1a2fca126c24d04a32a7c5518a8f0d3a19dc43094250d2d093612487390e1a4d9a124cbf51772020417a808c848307d444086f906f2076c12482411c6e168c4198bb90f061f3c0a98de502d909260fa888106f21be4a84824191da2fe2117cf57041a48340289045042a07d418080ed1b86030c8188919237a4e948458388841b083411742379f9a49a2117c963028d087e0f392d50f110836445825c83df07bc1d990ca83df4f042be90cb03de247c14641ef841a07bc86a90d91cee105c80e420da78215f401f847d051907ce0ac9038831b06347c1808c83df2b4c86541cb8476220c126403f839600fc1b5857d1ec1072e183803f038e4ba42b3828c838f051471341b58aea16e2058c0af016202320d7ca3d0c5d06567f78866825f0bfc00a412da7ba01fe906830700fe04b417b8067060219f4046868f025e1be45da8a9f17ea04dc18a412f89de075c29188330f06218c0b98a8f15460de42cf412d860e4834041807f060237fa03fd4af00fe54bc12c9371049104ae335899c814319e4850402185860b0479c401583e600546e9909f28d200546e980a11ee6427c846820d215a00848579011049e444c267869f212a1e8c1d69067081a0ff484c4021802a374c808909f0042232c735908d004207cc2fb81590b961d72050c0151ba6427c44a82130f6a15fa010d3dd0f6a00546e981f3213e51a4216908d0822)) (q (ReplayFast.packedGroup 6 0x3b40eb8bf90102121c41980f706020e8c5db40f7a5a60cac5fd40ef81a603bc0d880ed17f2121c41891e9266103be07680ef17f2121c419878303f503be0eb804b060e09545e4806f0a4620cc418883510761e0c8f4916901ee05ac0d180ef02d2065c1998bb70b522e8212ac2550b6e3b9414e8bfa84ab034c5f18bf9010209541808aa1176e195409e84ae84ab2fe40978aa084a702c40568bd4835f384427981ae83774d6c0dd40db83aa02bc06d4251929a4a82126c6ad046d09268a08fa5059a432a123c4291fea10b2121d35d247e1492120c94b1ced008e01181ff1039017e00882f700a24834180805e846b1b5c4ab423386560c72118c471048d08be2f6857e80370e7c86440138036004a010c02105e1071623a81c4845b145c062402b807200aa113c5590895087e211816e841b0be40824111849e02b40ea92428027004c08841f98aea1ac20fbc1df0b5907ce0588a1f016a281a0ddc6e317ad067e35d816e83271cdc0c9416d906620c43c191e902da06c40cf418b91c6003c4664105820a2bbc575818b152a178c2fc8159065240820dac32d03ae13c42f185fb0e2647620c5c10515de05c49068ae903164f749bf82f7101a2bb20c5c18b241a2ba44f2823b15d6233c469928901422ab20c5d20d15d204145778ad10a4e05c20b7c74900a2499a0a6c68110e5045e0b8814503150416575815901a62bb496a8105022e481c969920d03a2070417b817115d207dc44b8d1920722b6c42e8ae715ca10a41c188850c86224c24f92cf029a090a08bd2d513ca056454a828502e104160b789e501a60564574903902e210a40828aad124e53c47418117152a05d40628452822f249c56181710e8605648f98ad112463712082c17113ca2bac0698aed0b461ce40ac83330c0e041490392d310ba06fc1808ac30cee045c138821d04d248a4a0c8ad10542371208bc7bd0f7620dc08b926d0d7a33da082c9e515d60d7454a408b82b240e4059938d020a056404581b506ca1bfc34a81bb07a61b8466e41bb836a022c2e6821a836b022c0ac821b278215f445441af9eda38ca0c5c9811dfd041690681f301d207cc2bd91950166056421680ed1116239a06dc5e101b5025e9ea809705ee041419b40978316319c04b819d818a49cc131418b8106014400a4185810601fa0a6c471191104365018b8f114a2cda020c42b2071003e020826b001e011400f400f808209ac0a6803d0422163408685732006003c09881af029a15cc020838a829b00f410d410d8082039a079c6d50249039e2da86f2808f0534023803d0082084410d858d01ce09ac2db80f281cf039c01e8211043604342c68889282d04ee6588a57050e3092073d20d008201140238637007a010400482110436163410391bd01cd03ce1ef81ba81cf011c07380410de5039e216803d0436039c108858d1f9a391c0da813b1f49039e01e821b001208442c68207008e4a2400682a1007a086c2db800904221634103826d008e093c0228041004a002c0c2821d04ce05dc073818b085606742e0951703f203cc1568e5e83f336646ef869f0f3e1ecc2d594471bd9067621581f9033a37241568dd0833b067473e8e8b0ae225620cec19d0ade15c409890f6833b405c0ce879f288e1ecc2d590e683f336cc7b18a45052a28ca0cec76f12b20f8ca23910c830b00f410d85b7001208442c68207008e093c0228041030a099c0bb80e7031610ac7a58ff91c8236ec7fd857101e625620c5c37306e9061601e821b001208442c68207007a086c2d9800f008e089c33f821114da16343a380be829b011c022801f021b011c020826a808f062c01e821b021a222402382110b1a505c9ee92d3139a0532023c10d007a062c10881fd0436166c3da824f27ba4b4c2308047021a22240c5803d0436010411993dd042207f42cd87b5030a093c17f82ec808f088402382ec821b062c9c6819d0e86002401e818b0422086c2c68207018e1ed41278041011a04344cd8dcf06560fe20cec3390317062c9068010831748341808307046a05ce0c2824f014605cc7eb4185849e18d20b9c24f06620a1c54681639c8a2e6202fc24f00be08820b0c40705c504ee3118f5e825b01fc21640e390ca056205fc72f242e19bc35a406180c215240464061817e266c9bf806103f103769bf8bf8817f0bfc49381db008e02fc9bf8bf91746181c2ea8996817f018449381db008e282450e86070baa2842030c06f0c420232023c24f008e018432882ff01ba034c049833100de087a049c2ff06020052030c0dd008e0bfc3288733049e483450d81d900de01841498bb517d21a340b1809309062e7a049c01129c1011e0698399049e48340238bb9124e17bc03f8a1e808f093c1cc82d700fe011a044cfef0729004617b80c7049e0c1c18080111bfe017e05180470e72168c02f8a1b176a129c54f405f849e0cc41278c830cee2a3c0b09391177604dc0444047943e2fd45dc8aa30102549a008c301060e0bdc063824f00220fe4049805f143e2fd40238aa280bf093c05183f900be2a3c5da81db0e1a04ec30d8711054a0d2c19084d309b22e9c7ae8bb280bf093c1fc80c700be093c455405f8cee093c02f8bdd247e41ba051cbf311e22fe2049c24f07f21944551824f17ea031c50f804782b23ff404640118732031c02583070602) (ReplayFast.packedGroup 6 0x14342858e63245603245c2887b0e3e478c7a9403fa8d600fc07c881702360e9c86186df2235046e08e90ce81f3451c1d39118807f11f4a35811b102e00fc07c411d8dbe452208dc36d00ce4f441e0410b821643ba087d03904d60222085c6ff0491041e4a882fc80c7015c03183c081f337f46af8dd8801f003c0f840f5860e0c041fc40f18216020c02883368183115c0a282c4810f0f741354081a5a6524201dc03b00bf009c969823680770dbc013801507620edc1d58399004e15d401d92d30cd25244335863908ae017c12780811b6a34b47cc8fb51f1a3d947d7802d009e15a48fa81eb023a0d6c07a80f1125e1f8c3f6808710261da421f942127e2123c248818120ba046c023847f02be3ec4a9984ab0c3218740834081849e5284185405f86223d5a02ecb0b16222c0c33a8696808303ac2454027a41a00340208399004e097404086ad0416017c10780c101ee0234076805d02b2043c18092d507f217841698fb5056641da060d0471eae3a6c6e18fc50bbe3a749aa948480bf01041d8881705dd009e020823d001a039c50b820f0416009c02188170182043c1d883a7127624d489c93bf127a1e5a013c04100be039c07c8301004d03e6020805f01ce043c8168e2680bf010402f83990476115c0c3405f8d5a15d49a181c680831ab42ba85b90b0e511411e8f3d03f24cd435680410aea16e43438f3c80831ab42ba85b91e7a01042c5823d0a9a103c4da40418d5a511411e85750b72161c79e81f9001a04ac09880510082017c0ac826b07ba03e2098c42502571ab4a22823d0aea16e42c38f3d03f24cd208bc00f120500d601a8ec4821f4b54457410d89da13e408640f9a3c60a5a074d183085203e2070c177040d035627788d6819303840f08f8f121a00f4087407ba3e626a2032c20126150036906807b001a03540329039003f0c1c07b400d81d215ec1808367001a470c0648117003e088c51341178602462ca4b40e9803e1aba064c07b1b39007e90683070192007c028842d01ee40e2064c05125020ddc216857b23860bba032c0e900c902e636d812a81170cac8d6407b8832014200ec08b003a324405c8a59010601ea05cc10503b2022c082830118ae0c1c66180b9003a324420581710192260c9068743197e215439d8f768117007464880b908164b4c3da8cc5035e14340b88cbf1982261c52c926d011620bc09487d5124e4a2462b882318e9022e3038159202649b4a3080cf105e166c045887123de1e543f2827281732f346608171022e32fc0da8cc525aa33045e68171022e32fc0da8cc501720564062895502ea392a08bc6a1017204c40ba8116817302e4661814d041a315a0a6c01d048a324205cc2ff0209007600e8399017205bc52c40b9820a05340948cc1003a078c05c93751985053600e81e31982249c9ba8c571986129c082401d873205641128cbf020a076c6608159003a4dfc30389fb198504c64c1817081ef00441808172807700ec0984097850e26fa01dc5b7083203544e692d30b361ab410580f70076019420c80d507fe3bb41bd804b0dea1514116818c80771ab445f824c802748342f6814d0076004c435819c8027053411783b50bda00ec10780c1013203e400c92d30a1214348d081550aea11c400985b1012d05561078e50829b05341178155047a083c0b485b70b6604c40b5822f029a0ed473f416b8b9623f49e14169845e05341da85ed02d238941f384de82d308bc0a68155876a39d20a6c159045e40e209cc04725d103e681c829702b103de077806502624112077d045014702cc81c406588320192044c61b049e03da037c08d154201bc09c8457028a028c0b4408180c24dfc5f98bd5011a01bc27a8aa10272074c07b8a1d04a6148c418883523d245a48ee847680c302340378aa103a601845f58bf901122fcc040853e81132a84037806117d62fe433a808d0272115c0a282ff0caa3ce424984150cd610c41578bee80df2a84044814d011a028c50e808905ee2a840e98bd501ee03bc5e4806f01f245a441a87b51baa2fca077c08d01462874129808905ee2f8c5ea8aa101ee03bc06281d309de3ab429185c7106a11fc8b48e9701f1028e0448aa10146053617f8bf881471134044c089011a067c50e8253018a03dc72a408997e602345ea84ef00c22fac5508155026e36f2030caa101462fec0468061029a05ac1818bf90ca212c45f795310cd602220b5c14d176e05ac1838bf882d701840518bfb011a0a0c2588be302fe2fba0a6c7b500c32fcc04680a317f63f7c0308bf917921a043a383070619028e04680a3028a04dc07b8eda81474b543a1816b011a053418f8bc10d9e06540c8868d0145064650e819102d62fcc3a1808d029a0c7c5e086cf032a2fe409b81d310e62fbc26d840104a605b20cac6810cc2224485183570e5d064617c82ff176e0c145fc414d97e604dc0a68bef11e602043408307272905360a68445233e028a0b5c377011a04dc0a28191176e0be40ca874102d6493c028419197c61d04046868d03220c7c5e087b50d9e0c0c3978bf90a6e195428080890462467a0b5c08d02d303dc50e80c504a6383a06ec0dd0d422fca07bc0dd0f5503be3da8bf281bb02340eb80ef143a2a8407b80dd00a20c0439d8083176e079c09b8f7681ef03bc9ee8a1c81df2a8449880d301de))) (q (q (ReplayFast.packedGroup 6 0x8f40b041c580020f720d8c001056906be00083ce834f00044a241a3847a197a0cfc001120d027611e809c833b08f40fc419780020c6a0cac00106490646000837c831b08f4751418980020e420c2c0012001060600082a282ef000480f4173847a3e5a0b7c00112b905ae000930082d30004939415f800233e2034c23d00d10576000941882b708f43ad40c5800203120aac00113d1053600089f08297000451240858002021209dc001144104ce0008a1a826300044ed412b8002287a093c0011419047600089e0823700044fc41178002288a08ac0011461043e0008a288217000451541078002284a080c00113cd03fe00089f481f3000453040f180022772076c001145d03ae00089ee81bf00044f540c98002277a063c00113e502fe00089d8817b000451640bb800210a203fc0011421017600089ec803b29fc00e404f830a4c82024c64b2571000602e80bf0ad602f49ee800d017600040c2804901da40e403f80c71bf602241cc881f009e246488b40bfa7ba0034024913e817b4f740c2810a817701240008f8300dd025643b8f4881070efc028407b801a1ed2038c00d25a5019620c86aa80c74bcc1dc805180fe0144031920d00f5018e906808300c6019402880708107018c03280510d422944627807b16be054c17c809518dd018e028892706021ed4031407b849e018c9448bc680cb04cc028c0650a3e10ac03d80512512020c5678a7b063e432a041c07b00a24a2449380d3010602ec6298a3305fe545441988310f0647a42448b408177034c03d8051124e4a24041815305f2391452a8b63012b04dc18f814a810731cc7228c4680f7034c28f824f04422a4c5e58011124e3822032c24f00ca08840378a930ca62ea4906864f178d0196028865323e6019403d86a10a8e294456e93b1189e31bc5af81a702a60be40a5407b80ca01448f9865302664834038ca51189e31bc655821916bd01960288177043a4c2c0fa91f30ca601945608acf052a034c03882dd0f9a29ec3eb831f14e101960288177043a4c2c0fa91f30ca601945198a4502a60be4732829514aa0b6c2a387cd13fa295c3eb831280cb014432991f30a3e184c0328083001a01ec3a1826b124610b4800949681074b4c4d4406580a2194c8f9930b03ea020c0bb80650c2603ac1838547012a20cc3e780bb18aa2d042938c4681771d1c0a982f9254a02fa04ac51f24da1d840ac408398a231c47328caf0a8e0e1c5b040518ba2014409d92d3241a151c180808300c50146028920d00c501462e8805106020c1c041c083184632bc1438a548107020c7228c01050e28ca041ce4518a101462e8851f0db601447ef938d08822682031cca914a20a1c610405193fa2d841438b30800301fc0418001009237da000c00100920144877839904760174a508457028901760248fa480030174041810b00920144877839901da08ec0b380010ec61e8434f8fa480bb014404180490785014602880bd0106012406f80f1019219242be93c501fe11d4297806302ce084410d934f1616166c5d680950b6e01740eb8a8680c701240418935127602ec05e810b0782085439280630b2e37340ad88ef040d032606f80f1009240e4041839901da03240b3800105221d92078c04920721064a8f8083021d037e40b80c927b90146041811500934f740788049023601441df841f01be077c0808107067a1c8c08b80c724f6460c07c4117823603c448c40dfa7ba03c4024811b00a20efc18092d50cae079c20f81df043e085448c81ed24a6495406f83550892045c727815d281a384a080c11d01e204048de811b1231047603f80f1023601241df41018202077c19b81f703be0cdc08080f1023a049c0f38301231504760ac8940823703c4087d3dd0217009c0f34107801a4f7207cc0490399039612785e5069102ce2f0810480ef17840b840738ece3b6a024c07f009202cc03980c9002901ce07882f70435012607c869101da03c4059807f08320e9408d881714d601dc02490451b863b6c818802900e5012607680f1016601fc20c83a5102e11ec083847506c2046c024810e80ef039407c80ed01e202cc03f8419074a046c40b857d083e087c07f8f450016539c79090b907b201dc71a810f038a258470f40f9902e15f403f83a5083202cc10f80f101da042c7a29343217238d40ac87d301f1042e07680f1016601fc20c83a50236107c1cc836108f611d40859183009241146e190310abe013c6e1814710da3d5a024c0ed01e202cc03f8419074a205c083811b073205641f880491c0a3abc88f8099009e29ac294404981da03c4059807f08320e9408d8817049e0e6430d80491bd236ac3df8db4809303c440b80ed016601fc20c83a5023602240ac8107043e186c239855f07e2107c1cc811d1d1a026411e8925031201247cc411d8c3603b43e3801a8237455c703904722423ed412780c2821f05640a483e51e4637bc12b910e821703b407880b300fe10641d2881708f6041c2be821f25aa19a41138392820f380c799915122a6447412b904281cb039403f40f99c3e38fc1f882d51d5e366c0618e8c8193020c0f340458abe46042f4403f807e43bc0648045102e041c1ea90d28193003440b82c6808b434440b8106807f43bc01f946b227d00fe877810b28d608f436d803f021e11f402292710a86) (ReplayFast.packedGroup 6 0x84a03bc077208d00c639e905f006101fe05780d480f31b3428180dc800f10e43f1835b086a10cc003407180a601ba033c2ff22dd018e50b81e080b712e404c93cb23aa175c132942280a706ec12d40438086483465640438a3e07ea019c09702dd006602d8019278a0644021800b0786083200cc05b0066140c06992e70dee010c00586f10df6134c324801907b6014c03c823f0a3219cc0ad857d00ce096474f807f00de023403181af0b4601c4920407f8ce6134c12c8e9f00de018c0e781890e7220cc1c188631f221a6c17b82ab05d2085c18782ee80cf134c44181cb25e651640468e9f032e01c403181cf031220cc41883bd0f0647a4033898510162a4203cc04b2071014e37d826a80330064a1791a301ae525a019d2a10df60994069805325ce11ec23f84570b764a8400586fb0db6031403c808d1d3e43bc052803307de06a203cc6fb028d014e02180530cca141a029c04300161bc437b85070cba05cc1c0809c808714cc005d20d0016010c06280790426085400f8ef700a605d2021d20d0176101402186fb010e09940d385d7033a081a03cc0130265002e005850508f602ec096807904124b4a03cc76d00b7009c969400b8dee1bc42c88043047e1bec06992e7001633a402d812d0176101403c807f05d224ac0d3876c80ff010c37b86f101a6016c05d840500f233a437d855300fe24ac0d3826b01d2086a03fc05b0176101402186f101a61bdc342855280f3034c37b8ce90df619240a3826525a60bdc0128209003e066202dc0d325ce010c11f86f7294a1bc42c885010a5a4a841eb818d00b60bac0704043880e010c385400b8afa06b40ad800b00f1014e0068e9c804b061401281448087140405d402588fe120400680530902010c006847908fe0094079800d023210140068119008e4db40a081211249014e0719038808711e423f8481004a009c0298209036223749b683b90242010c0ac800d023226e49f4841d04a2099c00f4053804e0034240847f004a020c36a84810249010e00680f2804b003485c4001838e009402180ef00fe0fa481c9035209211bc33d8347207e40c431680011eae097c05140019b86510c1d994690002150c29694a500a60212051c1e50b02157c3ff87db27e61e7a03fc04300fe3952012c04300fe395402181ad004a15f423d83631dee01fc077855f0bb60fa481c83a51eae42e46e1819f206a40c40f28f8b0bba11bc1a1858101861e7c3cc903f015207a203fd3c5024d010e0519039208a01fc093857d021240c403f80430bb6055c0538f5682af08ec9b88146814f176c03f81270086328c1d9816b03da029c82180c30eea1f6c3b883e503b2055c95a407f80fe39520ddc23b018901fe1f89042804309ac0108e6d00fe0512010c02101ef483400f40218952011c0104023897a008a07ac26b00ff483407b80651ec20bdc00f904726d207240379039060e06ec07a85e10ca201fc0ee8781179e076c33e41c99ec2007c03290b9024f061473640f781a601941d792d301ee019406281c91d6642e4046901d063e049c0588bbc839f0234037888f035d072672d8e4d059a38820e3c065208d01a67758068836f041458785e1161506a62b4864d1059068e2618960833f370c7ab87db20610636a52840927c6073a036c675092a06dc0364177864e04fc7708ed529ae3b620b6c67924dd058639d82428267009c10840b988ae02e2083c06504d503e6006826a8083184c02040dd80ca1de2050c35d014101ee0e9816c80f305841bf407183ae0754099406d92862272032c07b00c1018e0e3817117ae02b407c406180c201c4032406180da17e40368063000204b44b380c502b2093c0288e9f00c23a3c0e34063801a01e4109806d000204b422e868124fe018c2bd8ee5050101e639f806d001a176c2cd81a30ae616bc000812d051e472c0628159049e037474f88a3011a05dc058841303ae13bc191810680db078c006821b081604b4006806d0816079c0cf951b031a1adc2bc800114a60562036c40b001a01b42bc857307be084c0968057009e3942036c40b03520144036800d0392084c969812d273a0e5c97981e703ed01b60e4840b001a01b42bc857b000204b410980511f560054101804f12a501b6006840b00da07e40e48213040604b497981df1fb901b60e4840b001a0bcc1098db7040a137403c806d0b9604b424641f9881607ea0f1c1c9001a4e320e4c40b288a0034969851a8353102c000400f942e003a041c08f010505a609191a082a3535496280448227031401ac00d034d00ae0d4802b006903a60a886cf004e00340f181c502d2057406283cb0fba099410a81f306323a4c0e4820102261bdc3a081f901d1080610a87dd0e062fb429d919e82a305440628169004e003418081a7142e099411c821482a30314013800d241a069c0e282651f26085413c820102e605420e0c2b31dd1054690381c1037e0574013800d040e054425092cf12c2223414f820d9f5607ea0a8c1511911081e04783bf03f7014400041f98f62106c1c1812c83ef0f047ee805083e70a6c82841ed9b82371a000c001044907ae00082e083cf00041cd40878002021a0f1c0010591007e000801e81ef000407b41e180025042086c0010219077e0008fa081d300040744023847a008a0edc001048d071e00081f282c3)) (q (ReplayFast.packedGroup 6 0x306c60b873915521ed417f8301026e19442588bff2806304c47f8c1102fe04a202ac0d3241a00c460a4041807e311201ac027056d00c600c8b3b18821cf455d838505ea303200cc03f00322af402a803f00321cec0ee9515106604bc18083a3181d006600c803105fe0054180805302c500c602080198e861cec28f806125a6099410e801914ea02740948079156a237c41787d500622aa443a8eb30d9e08ac23d8027006a05cc1c0820680630c7c9424019870a275439d805503ba00fc28f806100ce04dc031939100ba04a40a28c0b0caa16f474084eb25a200c482486ed00f601ac76e801906a202bc0bb40679c8a2cb2031c079070a077409b805d1816301c85084db00f602bc601405d8e76147c0308153127e0fec32484d30e09015601f80bd01da045439c811b03ae01544198385022e0e8c0014055817a1ce448a403f807e043c01f80ed017a178404f811a8083014c546403f807e2cec0208b3900aa20cc41888631086017430d806314ea1944270806680c7015441a88510a3e018a02ec65100b9018e086817080bb29d417f870c80ab545453a40419672147c0308076807f0104278803f24da4a64293883123d201545d18c19157608cc0458c3903161b6202acfdf020901060ee81931062210c01f80411ffa2aea020c5e109e22b2a01fcc411fbe2ae201bc053173d00be61f832b166d0046008806504d600440328062802300441d8802f004e0922017c011076a0ec40178167000d00be00883b1076a0d4401f805313624b4ca56813a8023050c008802d804e0a32008c011076a0842008c20b0aee16344b4400b981230ec2538c20800f0414038805321ca147c00180b1018a3a7c00380110bc21794552808d153a0b64277888f151a20c440380d3154601041e283f306a2002c2818eac8017018454c824b0972002c017401180060314058851f00c23ac2003c51f000603140588e9f025a0e640ee873d09ae527c4178831106a2094403916910a2004404688b3116a093c2f280e500aa0a2407d83f70ac600b438986030c0206cc06580cd000e12d2008c003293e20c440391e9105e209405884d72682147c0628e9f025a0e6439e817d10de527400885e5117a22e454680d3154601041e284b307e6117c01b40418bca147c00180c501623a7c09680bb03ba1c1c020836d07060eec0368a9a806f17742ef817d293e20cc431873d07c200dc1ad84b70fc61b0c3cc83c7059e167434c4011800602c4a4f883123d2527439e817d09ae201c9a080c50a3e01841fb83f506a20f141e383271af22a3400890468007053405f809900ba05f404a8105241a03ac0ca9205106247a40018131016a0c9ca4c4003800601f407f80bf241a06540828095029a03ac902882f1012018404c805d01a6481c0e1903904ca4a8403480f1015618243d8810080d30264906806104ca4a8400180bf032a041404a814d01d64814417882500ba4a248be811d253a0402001c07d01fe483403080d3018e025c001811d00d221d2001d20d025a02ec05f8195020a02540a680eb240a20bc41288370e7a026402e832f0d8a4a0c0c183c5085e028c08180030c2e03c40208148812f034c063920d01d604b405d80bf032a02540a69205105e1f5404c805d014a01a408e831f2636110c050406980fa03fc90680970e8604b405d80610d9e3acc332801908f601a411a92d3014f05cc01a83ec814b01f407f920d00c2025405f887521ba0c7c08e407d829a041490680eb017e018404a80990db617840da85090c4a04c46c6811d251201f4052409782aa4834069809701d5025604c805d017e136c04a40a58132017435f814d0e7a02fc46f86eb105e10bc08180a301a6031a051c6770cea03248cf80de814303247fa80de8133025405f809901fe0cac0a680d3018e19441e4810481334834075807902aa034c04bc01d018d025690680ea80fb181c078401d803a027439d8655017e06045438a8121421e0441b82f71566249c0428a74803b027432a801d017e2a1c850883310c6025c8cf8a76803b025403e809d0caa115c05f8a87116622d4850883310c6025c53b868d003a21f41808754803b1d0c28f80610d9e21d4759872f014208c44df94c50c26007405d80c501623a7a04ac6910caa147c22b866b014602644198863012e02540ed91408147027405f409983ba428478f8b12812b032456488c711922b34274884f10fe2afc04c8a8e80fb115c32a869100fa19ac28f8061012a053405380fe812b195404a81dd0a4a20cc4318097014a2b2440d846b085e467c05281dd012a115c348807d0cd619540518b028133028404c40a5814a195422b869100fa19ac28f8061014f02cc8ad40a58caa02540ee85251066206c235842f10c6025c22b869100fa19ac566919f160a028e0b082f701810256273810480fb027403e84d309aa2a0c36680dc80fb195422b839508ae195404e873b0a4220cc40d846d08d610bc4bc835110c6025c28f8061020a02ec05f8145150e29dc051807d0346264c4b089950dee141c0ae818f2682025419d8a748147002c799409d8e7604fc27584570d2219540a28f390cd6075c37683411d0220c48f4883522d220cc431809710160e140eb80c9157e2b244638111151e05b404cd289154d025e17d8932810b0a1c30387bd10b620e431381f50b36) (q (ReplayFast.packedGroup 6 0x34c002805f051900060048107038a001400780510002041c002800f00a2024400d4005800a003400385b725a619ac22b8011073208ec01d8186801b0034003818b056100361628007806e00b4002c037001a0064002874727be485c0114005801a006400a800705fe102c0078017000a004a00cc00d058a00a400593bd1e9100362058021004e003400c8939002500660128072801b009c0108301060e0064906809b0019009e0148301004e4ef4713402781ce0c0401489a702ba0a82010c0210226039a010c0e7004e0efc010802902ba474c7134027838a039a003c26d000d00661368018804b09b4019402384da06e2010c26d123100060008988803700044c6400b924e002a00bc0012a11004e0008ec8801f00047ab400d80023af2004c0011f4900165888137172900060078001001200d40008fdb21ae00940024009801a0024906800d0002005c0128165010e007a004c023030a014c00080131282068401780090056008434f83a100361e84a50861b22ee115c0a885350db61a443354023801a000431b8023004a0ada011c00112820084044801a80430acc06c401b800241941658ef2802f0004713400f8002005a004c0010026376c16582b31b4900165a28001800a0044009821b001200040b4828c8003001400880130436270c4e5805301f2483400f80010cf90026032857d060e0c0401f9491277a11ec43a4005800a003c0138025001a014c0048013207a4ef43ee806f01ee40741658072801f003c002800904160a34091801b037a011c424401b8246468431b400f800a00340298009002640f410a81ff0036003c98c89b1097a00840f880472039006e01e801a800b00c40328009002608440ff81fd0046421c8c58f3f0009008e162874d0b2a048c00780470096008a018c0130435006e74494a10c7d0026018800d0026006c22b8039001208540138041024604e46ca90470042393447590188083004c10a802706023a22004c4570c8a0b942a0803f0552048c974800903e500fe06993428073006c22b8031001a00e4013803f024604e46ca8021203900fe0138040807300c4009821512da023a00dc031001a006c09180250072082c01f804300a6528400680250ada004c6ed8f031f9252148d08dd6807f00c400d80250246003401f8043a342008201fc39900a600c40068013093642f405b90cb007e38aa01cc031003600940298013042a25b4041808f1186407200dc031005a004c01580530062003410a8c8512da405c04787a1294245dc01c82cb1daa0d4c7878f1900363c5a020c3d125e900f600983d112ee047a01cc0530026376c86b8f03217e006c85b40318026086c9c68f610aea020200bc015057e0ab48304013802e06140094017802e389a009c0310092009403280130732005415f81ef0481004e0098049006200941098057009d00c600b82b102ca0034107826b0042435c044915b0576419200bc8e1002e00c40f782cb07663ca2018c01709c600f200bcf3f007a0054013801721ae0b2c79a401780623cfc00b801500ca0e6401e80530082010c30d804d00721a7ca5087a122ee14d402286910171013600b8031007a0e640328f3f002a0104789404380ca3cda020c027190a014c16587850f4245dc86c861b0b4e08247e540318062005e01e80490082010c00b8051004e013475b401780a200f401382cb002e013602c815e80930194135804101ee010e80e82cb1db5010679f8014807b0a3401e812325d20a348d0806501e900c61cc8053204e528401888c0807f10144bd4037830a039a018cedb08be01940e68e9d116e016c81f402f805e0b2c260402f83823c22014d2890015007685088370109001e0038019820a002c00180cf241a018400c8385240e09940e881c3043a00741438271208e1ef441b877b01f60fc4057926d15090076069800b0006033c5858b1115922a1c39d801d00fe13bc0d580ab24de01e441792a1160e202430488d915e62c0c1c1841a803301840178b0b04ca08740698b111626000c0c08193106247a441791ef0e6e13b447488e5019e0e64543814f06560064014804902f204d43898075009a09d2017c00300c20a1c82381b70bc20b64545400ba41a002a00cc0af09f20cac0d2400b81a6002c00c80308017018461d803f001604a40178063008200c47598739156e192459b88ff01263022017c037001604a4085802f01a62adc180803103b204f42018c088017010c00580c5173e042c0308b37015a0c9c73c404380162e7c61d85e5184d002e00592070085002e01f80d300622adc085802f0602002c030826504560cd402188751d661b3c23d80a680872cdc0698031156e00bc1808c09279a30fa017c03f156e034c01882ff00c2099411492d3066e0ce459b802f187e06fc38f900901160c6402380fc806300c461e4041808230fa01fc03f0085010600c80408087483402e8ab6807f015401f805d00c6019c6228c3f022a07646218b3d0f6a05ec1808c0f094e0a54021819b01a214cc20e8c2c80cf00fc02e806300aa48340308c3d00a62e7c1c28c0904ca0a5459b821d1d0a0c7c3ec8a7080c748342a38c3e80bb034c018c0190062010201fd20d00ba2cdc069803e80bb0154906805d0a4e042c06d8c2680bb30ec2938b3880ab2cbc0a581d501a6306402a8019182a) (ReplayFast.packedGroup 2 0x120d00a6000400180d30012024c0094001800a000400740058022014c06980050e7a0074005800d002900160298007000900460298010800f04bc00340018002007a009c00103d50046000806e801b00044cd4009800204aa003c00117e9001654f8001a41a018413581850002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30128 : (runProg 6 (evenMask 217) (s30128,get4 s30128 0) p30128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h76 h78 h82 h84 h88 h90 h94 h96 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R Z7472 u40 40),(R u1 Z3 1)⟩,⟨(R u84 Z950 84),(R Z4761 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2001 u40 40),Z5433,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),Z6873,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3884,(R (R Z7636 u40 40) u94 94),(R u84 Z183 84)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4915 u76 76) u78 78),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2182,Z5692,Z2182,Z2182⟩,⟨(R u127 Z3050 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z383,(R Z4144 u78 78),(R (R Z7762 u44 44) u108 108),Z383⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5041 u76 76),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2377,Z5865,Z2377,Z2377⟩,⟨(R Z3226 u94 94),Z7115,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z633 15),Z4508,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1791,(R Z5177 u78 78),Z1791,Z1791⟩,⟨(R u49 Z2597 49),Z6663,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3433,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R Z7520 u88 88) u94 94),(R u65 Z32 65)⟩,⟨Z1048,Z4798,Z1048,Z1048⟩,⟨Z2065,Z5469,Z2065,Z2065⟩,⟨(R Z2880 u40 40),(R (R Z6903 u82 82) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4016 u102 102),(R Z7670 u40 40),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R (R Z4949 u76 76) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),Z5772,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3097 u44 44),(R Z7018 u40 40),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4266,(R (R Z7789 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u26 Z1507 26),(R Z5081 u78 78),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6139,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),Z7144,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,(R Z4620 u102 102),Z694,Z694⟩,⟨Z1834,(R Z5324 u120 120),Z1834,Z1834⟩,⟨Z2661,(R Z6731 u82 82),Z2661,Z2661⟩,⟨Z3489,(R Z7270 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R Z7556 u88 88),(R u65 Z66 65)⟩,⟨Z1079,Z4836,Z1079,Z1079⟩,⟨Z2108,(R Z5506 u120 120),Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z6939 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4061 u76 76),(R Z7696 u94 94),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1300 26),(R Z4981 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2330,(R (R Z5799 u102 102) u120 120),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z7041 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4312,(R (R (R Z7826 u40 40) u44 44) u108 108),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5117 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6379 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7171,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4704,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1869 u108 108),(R Z5360 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2717 49),(R Z6798 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3546,(R Z7292 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R (R (R Z7583 u44 44) u94 94) u108 108),(R u65 Z129 65)⟩,⟨Z1112,(R Z4874 u102 102),Z1112,Z1112⟩,⟨Z2146,(R Z5624 u102 102),Z2146,Z2146⟩,⟨Z3003,Z6968,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z335 79),(R Z4104 u76 76),(R Z7732 u94 94),(R u79 Z335 79)⟩,⟨Z1366,(R Z5019 u76 76),Z1366,Z1366⟩,⟨Z2356,Z5824,Z2356,Z2356⟩,⟨Z3196,(R Z7093 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4440,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1753,(R (R Z5154 u78 78) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2543 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R (R Z7216 u82 82) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z793 79),(R Z4739 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,Z5399,Z1930,Z1930⟩,⟨Z2767,Z6842,Z2767,Z2767⟩,⟨Z3620,(R (R Z7390 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R (R Z7501 u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),Z4784,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2007,Z5439,Z2007,Z2007⟩,⟨(R u63 Z2826 63),(R (R Z6877 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3976 u76 76),(R Z7645 u40 40),(R u1 Z200 1)⟩,⟨Z1198,(R (R Z4919 u76 76) u78 78),Z1198,Z1198⟩,⟨Z2187,Z5704,Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z7000,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z394,(R Z4164 u78 78),Z7767,Z394⟩,⟨Z1447,(R Z5049 u76 76),Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5872 u120 120),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3232 63),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4564,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R (R Z5184 u78 78) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2622 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3445,(R Z7249 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,(R Z7527 u88 88),(R u1 Z37 1)⟩,⟨Z1057,(R Z4804 u102 102),Z1057,Z1057⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5479 u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z2885 u40 40),(R Z6907 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z251,Z4036,Z7677,Z251⟩,⟨Z1287,(R Z4954 u76 76),Z1287,Z1287⟩,⟨Z2300,(R Z5783 u120 120),Z2300,Z2300⟩,⟨Z3108,(R (R Z7022 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),Z4284,(R Z7800 u40 40),(R u65 Z447 65)⟩,⟨(R u26 Z1518 26),(R Z5086 u78 78),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6195 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R (R (R Z7153 u40 40) u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4644,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1848,Z5342,Z1848,Z1848⟩,⟨(R Z2671 u20 20),Z6742,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3498,(R (R Z7275 u40 40) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R (R Z7560 u44 44) u88 88) u108 108),Z88⟩,⟨Z1083,Z4847,Z1083,Z1083⟩,⟨Z2113,(R Z5589 u102 102),Z2113,Z2113⟩,⟨Z2965,(R Z6946 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4071 u76 76),(R Z7710 u94 94),(R (R Z299 u78 78) u102 102)⟩,⟨(R u26 Z1304 26),(R (R Z4988 u76 76) u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2342,(R Z5805 u102 102),Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4334 u102 102),(R Z7831 u40 40),(R (R Z510 u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5124 u78 78) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7191 u82 82) u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4716,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1874,(R Z5379 u120 120),Z1874,Z1874⟩,⟨(R u113 Z2731 113),(R Z6811 u40 40),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3564,(R Z7343 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z146,Z3863,(R (R Z7592 u44 44) u108 108),Z146⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4898 u120 120),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2156,Z5649,Z2156,Z2156⟩,⟨(R Z3013 u90 90),(R Z6975 u40 40),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4111 u76 76) u120 120),(R (R Z7743 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1382,(R (R Z5025 u76 76) u102 102),Z1382,Z1382⟩,⟨Z2360,(R Z5835 u120 120),Z2360,Z2360⟩,⟨Z3200,Z7097,Z3200,Z3200⟩⟩,⟨⟨Z586,(R Z4460 u120 120),Z586,Z586⟩,⟨Z1762,(R (R Z5158 u78 78) u102 102),Z1762,Z1762⟩,⟨(R u49 Z2547 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7224 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4744 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,Z5404,Z1934,Z1934⟩,⟨Z2775,(R (R Z6851 u44 44) u108 108),Z2775,Z2775⟩,⟨Z3637,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4790 u102 102),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2016,Z5448,Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6891,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3990,Z7651,(R u1 Z213 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z4940 u76 76),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2204,(R Z5754 u102 102),Z2204,Z2204⟩,⟨Z3071,Z7007,Z3071,Z3071⟩⟩,⟨⟨(R Z403 u88 88),(R Z4174 u78 78),(R Z7776 u40 40),(R Z403 u88 88)⟩,⟨Z1470,(R (R Z5054 u76 76) u120 120),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6011 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z7129,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,Z4588,Z676,Z676⟩,⟨Z1813,(R Z5188 u78 78),Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z6703,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7254 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u1 Z41 1)⟩,⟨Z1065,Z4812,Z1065,Z1065⟩,⟨Z2084,(R Z5491 u120 120),Z2084,Z2084⟩,⟨(R u49 Z2930 49),(R Z6915 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z263,Z4048,(R (R Z7681 u44 44) u108 108),Z263⟩,⟨(R u26 Z1292 26),(R Z4959 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2315,(R Z5787 u120 120),Z2315,Z2315⟩,⟨(R Z3118 u108 108),(R (R Z7029 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z455,Z4299,(R (R Z7809 u44 44) u108 108),Z455⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5092 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),(R Z6219 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,(R (R Z7158 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),Z4660,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1856,Z5346,Z1856,Z1856⟩,⟨(R u84 Z2683 84),(R Z6754 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3506,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7565 u88 88),(R u1 Z104 1)⟩,⟨Z1088,Z4864,Z1088,Z1088⟩,⟨Z2130,(R Z5614 u120 120),Z2130,Z2130⟩,⟨(R u26 Z2978 26),(R Z6951 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4086 u76 76) u102 102),(R (R Z7716 u40 40) u94 94),(R u15 Z309 15)⟩,⟨(R u26 Z1308 26),(R (R Z4993 u76 76) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2347,(R Z5810 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z7075 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4354,(R (R Z7843 u44 44) u108 108),(R u15 Z517 15)⟩,⟨Z1712,(R (R Z5129 u78 78) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R Z6503 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4724 u120 120),Z758,Z758⟩,⟨Z1896,(R Z5385 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R Z6822 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z7359,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3874,(R Z7617 u40 40),(R Z162 u20 20)⟩,⟨Z1153,(R Z4902 u120 120),Z1153,Z1153⟩,⟨Z2168,(R Z5669 u120 120),Z2168,Z2168⟩,⟨(R Z3017 u90 90),(R Z6982 u94 94),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z359,(R Z4118 u76 76),(R Z7750 u40 40),Z359⟩,⟨(R Z1390 u95 95),(R Z5032 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2364,(R Z5850 u120 120),Z2364,Z2364⟩,⟨Z3209,Z7104,Z3209,Z3209⟩⟩,⟨⟨(R Z590 u44 44),Z4476,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1771,(R (R (R Z5162 u78 78) u102 102) u120 120),Z1771,Z1771⟩,⟨(R u49 Z2551 49),Z6615,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R (R Z7231 u40 40) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4748 u76 76) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z5410,Z1944,Z1944⟩,⟨Z2797,Z6860,Z2797,Z2797⟩,⟨Z3644,(R (R Z7429 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R (R Z7512 u88 88) u94 94),(R u65 Z28 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4794,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2028,Z5452,Z2028,Z2028⟩,⟨Z2863,(R (R Z6896 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z227 65),Z3999,(R (R Z7662 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1273,(R Z4945 u76 76),Z1273,Z1273⟩,⟨Z2230,(R (R Z5758 u102 102) u120 120),Z2230,Z2230⟩,⟨Z3093,Z7013,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z411 1),(R Z4184 u78 78),(R Z7780 u40 40),(R u1 Z411 1)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5075 u78 78),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6073 u40 40),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),Z7135,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,(R Z4606 u102 102),Z690,Z690⟩,⟨Z1818,Z5314,Z1818,Z1818⟩,⟨Z2645,(R Z6724 u40 40),Z2645,Z2645⟩,⟨Z3463,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u108 108),(R u1 Z45 1)⟩,⟨Z1075,Z4831,Z1075,Z1075⟩,⟨Z2102,Z5501,Z2102,Z2102⟩,⟨(R u113 Z2946 113),Z6930,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z272,(R Z4057 u76 76),(R Z7689 u94 94),Z272⟩,⟨(R u26 Z1296 26),(R (R Z4963 u76 76) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2326,(R Z5791 u102 102),Z2326,Z2326⟩,⟨(R Z3122 u108 108),Z7035,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z472,(R Z4303 u120 120),(R (R (R Z7818 u40 40) u44 44) u108 108),Z472⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z5099 u78 78) u120 120),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4684 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1865 u108 108),Z5350,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2694 u120 120),(R (R Z6774 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3536,(R Z7288 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7575,(R u65 Z118 65)⟩,⟨Z1092,(R Z4869 u102 102),Z1092,Z1092⟩,⟨Z2141,(R Z5620 u102 102),Z2141,Z2141⟩,⟨Z2992,(R Z6957 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),(R Z4094 u76 76),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u15 Z320 15)⟩,⟨Z1343,(R Z5000 u76 76),Z1343,Z1343⟩,⟨Z2351,(R (R Z5814 u102 102) u120 120),Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z7087 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4364,(R (R Z7847 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1735,(R (R Z5148 u78 78) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2538 113),Z6539,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R (R Z7212 u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4733 u76 76) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R Z5389 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,(R (R Z6832 u40 40) u94 94),Z2750,Z2750⟩,⟨Z3593,Z7374,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3879,(R (R Z7626 u44 44) u108 108),(R Z167 u20 20)⟩,⟨Z1168,(R (R Z4909 u76 76) u78 78),Z1168,Z1168⟩,⟨Z2172,(R Z5676 u102 102),Z2172,Z2172⟩,⟨(R u63 Z3031 63),(R Z6990 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4127 u78 78),(R (R Z7754 u44 44) u108 108),(R Z376 u40 40)⟩,⟨(R u26 Z1397 26),(R Z5037 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2368,Z5858,Z2368,Z2368⟩,⟨Z3217,Z7108,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z620 15),Z4492,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1786,(R Z5173 u78 78),Z1786,Z1786⟩,⟨(R u113 Z2572 113),(R Z6645 u40 40),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,(R Z7237 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z940 u20 20),(R Z4753 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R Z5415 u120 120),Z1977,Z1977⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6865 u40 40),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3651,(R Z7446 u40 40),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R (R Z7481 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u84 Z951 84),(R Z4764 u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2002 u40 40),(R Z5434 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z6874 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u84 Z186 84),Z3885,(R (R (R Z7638 u44 44) u94 94) u108 108),(R u84 Z186 84)⟩,⟨Z1185,(R (R Z4916 u76 76) u78 78),Z1185,Z1185⟩,⟨(R Z2183 u108 108),(R Z5695 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3051 127),Z6997,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z386,(R Z4152 u78 78),Z7763,Z386⟩,⟨(R u96 Z1427 96),(R (R Z5044 u76 76) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2380,(R Z5869 u120 120),Z2380,Z2380⟩,⟨(R Z3227 u94 94),Z7117,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4512,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,(R Z5179 u78 78),Z1796,Z1796⟩,⟨(R u49 Z2598 49),Z6667,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R (R Z7244 u82 82) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7521 u88 88) u94 94),(R u65 Z34 65)⟩,⟨Z1051,Z4800,Z1051,Z1051⟩,⟨Z2074,Z5471,Z2074,Z2074⟩,⟨(R Z2882 u40 40),(R Z6904 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R Z7671 u40 40),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),(R Z4950 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),Z5773,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,(R Z7019 u40 40),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),Z4268,(R (R Z7790 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1508,(R Z5082 u78 78),Z1508,Z1508⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6151 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4624,Z695,Z695⟩,⟨(R (R Z1843 u40 40) u44 44),Z5325,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2664,(R Z6734 u88 88),Z2664,Z2664⟩,⟨Z3491,(R Z7271 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z68 65)⟩,⟨Z1080,Z4837,Z1080,Z1080⟩,⟨Z2109,(R Z5507 u120 120),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4062 u76 76),(R (R Z7698 u40 40) u94 94),(R Z296 u102 102)⟩,⟨(R u26 Z1301 26),(R (R Z4982 u76 76) u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2331,(R Z5800 u102 102),Z2331,Z2331⟩,⟨(R u63 Z3136 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4318,(R Z7828 u40 40),(R (R Z507 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5118 u78 78) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7172,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1870 u108 108),(R Z5373 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2718 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3547,(R Z7300 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7584 u94 94),(R u65 Z130 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4875 u102 102),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2153,Z5628,Z2153,Z2153⟩,⟨Z3005,(R Z6971 u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z340 79),(R Z4108 u76 76),(R (R Z7736 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1367,(R Z5020 u76 76),Z1367,Z1367⟩,⟨Z2357,Z5828,Z2357,Z2357⟩,⟨Z3197,(R Z7094 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4444,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1759 u102 102),(R Z5155 u78 78),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2544 49),Z6555,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R Z7220 u40 40) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4741 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1931,(R Z5400 u120 120),Z1931,Z1931⟩,⟨Z2768,(R (R Z6843 u44 44) u108 108),Z2768,Z2768⟩,⟨Z3632,(R Z7399 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7502 u88 88),(R u65 Z20 65)⟩,⟨(R u84 Z1005 84),Z4786,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2009,(R Z5440 u120 120),Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z6881,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3980 u78 78),Z7646,(R u1 Z201 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4920 u76 76) u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2188 u108 108),(R Z5705 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7002 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z397,(R Z4168 u78 78),Z7768,Z397⟩,⟨Z1452,(R (R Z5051 u76 76) u120 120),Z1452,Z1452⟩,⟨(R (R Z2399 u78 78) u102 102),Z5959,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3233 63),(R Z7126 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4568,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,(R Z5185 u78 78),Z1800,Z1800⟩,⟨(R u113 Z2623 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R (R Z7250 u40 40) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R Z7529 u88 88),(R u1 Z38 1)⟩,⟨Z1058,Z4809,Z1058,Z1058⟩,⟨(R Z2081 u120 120),(R Z5480 u102 102),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2912,(R Z6909 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z256,(R Z4040 u120 120),(R (R Z7678 u44 44) u108 108),Z256⟩,⟨(R u26 Z1289 26),(R Z4956 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2301,Z5784,Z2301,Z2301⟩,⟨Z3110,Z7026,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z449 65),Z4296,(R Z7801 u40 40),(R u65 Z449 65)⟩,⟨(R u26 Z1519 26),(R Z5087 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2494,(R Z6203 u82 82),Z2494,Z2494⟩,⟨(R u127 Z3257 127),(R Z7154 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1850,(R Z5343 u102 102),Z1850,Z1850⟩,⟨(R Z2672 u20 20),(R (R Z6743 u44 44) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3500,(R (R Z7276 u40 40) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R Z7562 u88 88),(R u1 Z89 1)⟩,⟨Z1085,(R Z4859 u102 102),Z1085,Z1085⟩,⟨Z2115,(R Z5595 u120 120),Z2115,Z2115⟩,⟨(R u26 Z2969 26),(R Z6947 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4072 u76 76),(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),(R u15 Z302 15)⟩,⟨(R u26 Z1305 26),(R Z4989 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2343,(R Z5807 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z7050 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4336 u102 102),(R Z7832 u40 40),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5125 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7195 u40 40) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4718,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,Z5380,Z1892,Z1892⟩,⟨(R u113 Z2732 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z152,Z3866,(R (R Z7600 u44 44) u108 108),Z152⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z4899,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R Z2159 u44 44),(R Z5650 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3014 u90 90),(R (R Z6977 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4112 u76 76) u120 120),Z7744,(R u79 Z346 79)⟩,⟨Z1387,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1387,Z1387⟩,⟨Z2361,Z5839,Z2361,Z2361⟩,⟨Z3201,Z7098,Z3201,Z3201⟩⟩,⟨⟨(R Z587 u44 44),Z4464,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1763 u102 102),(R (R Z5159 u78 78) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2548 49),Z6595,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R Z7225 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,(R Z5405 u120 120),Z1941,Z1941⟩,⟨Z2776,Z6854,Z2776,Z2776⟩,⟨Z3639,(R Z7409 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R Z7508 u88 88),(R u65 Z24 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),Z4791,(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2024,Z5449,Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6893,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3992,(R Z7653 u40 40),(R u65 Z221 65)⟩,⟨Z1235,(R Z4942 u76 76),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5755 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3080,(R Z7009 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R Z404 u88 88),(R Z4176 u78 78),(R (R (R Z7777 u40 40) u44 44) u108 108),(R Z404 u88 88)⟩,⟨Z1471,(R (R Z5055 u76 76) u120 120),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6015,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z680,(R Z4592 u102 102),Z680,Z680⟩,⟨Z1814,(R Z5189 u78 78),Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z6713,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7255 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7538 u88 88),(R u1 Z42 1)⟩,⟨Z1071,Z4828,Z1071,Z1071⟩,⟨Z2089,Z5492,Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R Z6916 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z265,(R (R Z4049 u76 76) u78 78),Z7686,Z265⟩,⟨(R u26 Z1293 26),(R Z4960 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2317,Z5788,Z2317,Z2317⟩,⟨Z3119,(R (R Z7030 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z459,Z4300,(R (R Z7810 u44 44) u108 108),Z459⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5093 u78 78) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u108 108),Z6255,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4668,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1857,Z5347,Z1857,Z1857⟩,⟨(R u84 Z2688 84),(R (R Z6757 u40 40) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3517,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R Z7566 u88 88),(R u65 Z115 65)⟩,⟨Z1089,(R Z4865 u120 120),Z1089,Z1089⟩,⟨Z2133,Z5615,Z2133,Z2133⟩,⟨(R u26 Z2980 26),(R (R Z6952 u40 40) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4087 u76 76) u102 102),(R (R Z7717 u40 40) u94 94),(R u15 Z314 15)⟩,⟨(R u26 Z1309 26),(R Z4995 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2348,(R (R Z5811 u102 102) u120 120),Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z7082 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4356,(R (R Z7844 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1723,(R Z5134 u78 78),Z1723,Z1723⟩,⟨(R u113 Z2535 113),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R (R Z7205 u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z759 15),(R Z4728 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R Z5386 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R Z7363 u40 40),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3875,(R (R Z7623 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z1154,(R (R Z4905 u76 76) u78 78),Z1154,Z1154⟩,⟨Z2169,Z5670,Z2169,Z2169⟩,⟨Z3018,(R Z6984 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z365,(R Z4120 u76 76),(R Z7751 u40 40),Z365⟩,⟨(R Z1392 u95 95),(R (R Z5033 u76 76) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2365,(R Z5851 u120 120),Z2365,Z2365⟩,⟨Z3211,Z7105,Z3211,Z3211⟩⟩,⟨⟨(R Z591 u44 44),(R Z4480 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1772,(R (R Z5163 u78 78) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2568 113),Z6623,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z887 u20 20),(R Z4749 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1946 u40 40),(R Z5412 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6861,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3645,(R (R Z7437 u40 40) u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R (R Z7513 u88 88) u94 94),(R u65 Z29 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4795,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2029,Z5453,Z2029,Z2029⟩,⟨Z2872,Z6898,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z232 65),Z4000,Z7665,(R u65 Z232 65)⟩,⟨Z1274,(R Z4946 u76 76),Z1274,Z1274⟩,⟨Z2235,(R Z5759 u102 102),Z2235,Z2235⟩,⟨(R Z3094 u44 44),Z7014,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4188 u78 78),(R Z7781 u40 40),(R u1 Z415 1)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5078 u78 78),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6081 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),Z7136,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,(R Z4608 u102 102),Z691,Z691⟩,⟨Z1821,Z5317,Z1821,Z1821⟩,⟨Z2647,(R (R Z6726 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3465,(R Z7264 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R (R Z7548 u40 40) u88 88),(R u65 Z62 65)⟩,⟨Z1076,Z4832,Z1076,Z1076⟩,⟨Z2104,(R Z5503 u120 120),Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R Z6932 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z276,(R Z4058 u76 76),(R (R Z7690 u40 40) u94 94),Z276⟩,⟨(R u26 Z1297 26),(R Z4964 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2327,(R Z5792 u102 102),Z2327,Z2327⟩,⟨(R Z3123 u108 108),Z7036,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4304 u120 120),(R (R (R Z7823 u40 40) u44 44) u108 108),(R u26 Z473 26)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5100 u78 78),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2514 49),Z6327,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7168,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1866 u108 108),Z5351,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2700,(R Z6786 u40 40),Z2700,Z2700⟩,⟨Z3540,(R Z7289 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7577,(R u65 Z126 65)⟩,⟨Z1093,(R Z4870 u102 102),Z1093,Z1093⟩,⟨Z2143,(R Z5621 u102 102),Z2143,Z2143⟩,⟨Z2994,(R Z6958 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z328 79),(R Z4096 u76 76),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u79 Z328 79)⟩,⟨Z1362,(R (R Z5012 u76 76) u102 102),Z1362,Z1362⟩,⟨Z2352,(R (R Z5815 u102 102) u120 120),Z2352,Z2352⟩,⟨Z3177,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4366,(R (R Z7848 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1736,(R Z5149 u78 78),Z1736,Z1736⟩,⟨(R u113 Z2540 113),(R Z6543 u40 40),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z7213 u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),(R Z4735 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),Z5393,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2753,Z2753⟩,⟨Z3595,(R (R (R Z7378 u40 40) u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3880,Z7629,(R u84 Z173 84)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4911 u76 76) u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2179,(R (R Z5677 u102 102) u120 120),Z2179,Z2179⟩,⟨(R u63 Z3037 63),Z6993,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4130 u78 78),(R (R Z7759 u44 44) u108 108),(R Z377 u40 40)⟩,⟨(R u26 Z1398 26),(R Z5038 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2370,(R Z5860 u120 120),Z2370,Z2370⟩,⟨Z3220,(R Z7111 u40 40),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),Z4496,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1787,(R Z5174 u78 78),Z1787,Z1787⟩,⟨(R u113 Z2573 113),(R Z6647 u40 40),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,(R (R Z7238 u82 82) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z941 u20 20),(R Z4755 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,(R Z5416 u120 120),Z1989,Z1989⟩,⟨(R Z2804 u102 102),(R Z6866 u40 40),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3652,(R Z7454 u40 40),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R Z7490 u88 88) u94 94),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R (R Z4765 u78 78) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2004,Z5436,Z2004,Z2004⟩,⟨(R u63 Z2814 63),(R (R Z6875 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3886,(R Z7642 u94 94),(R Z189 u76 76)⟩,⟨Z1186,(R (R Z4917 u76 76) u78 78),Z1186,Z1186⟩,⟨(R Z2184 u108 108),(R Z5702 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3056 127),Z6998,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,(R (R Z4156 u78 78) u102 102),Z7764,Z390⟩,⟨(R u84 Z1429 84),(R Z5046 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2386,(R Z5870 u120 120),Z2386,Z2386⟩,⟨(R Z3228 u94 94),(R Z7118 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z643,(R Z4556 u102 102),Z643,Z643⟩,⟨Z1797,(R (R Z5180 u78 78) u120 120),Z1797,Z1797⟩,⟨(R u49 Z2610 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,(R (R Z7246 u82 82) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7523 u88 88),Z35⟩,⟨Z1052,Z4801,Z1052,Z1052⟩,⟨(R (R Z2077 u102 102) u120 120),Z5472,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z2883 u40 40),(R Z6905 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z244,Z4028,(R Z7672 u40 40),Z244⟩,⟨(R Z1285 u90 90),(R Z4951 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z5775,Z2241,Z2241⟩,⟨Z3101,(R Z7020 u40 40),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),(R Z4280 u102 102),(R (R (R Z7798 u40 40) u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1510,(R Z5084 u78 78),Z1510,Z1510⟩,⟨(R Z2477 u44 44),Z6155,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),Z7148,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,Z4636,Z696,Z696⟩,⟨Z1845,Z5326,Z1845,Z1845⟩,⟨(R Z2669 u20 20),Z6735,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,(R (R (R (R Z7273 u40 40) u44 44) u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u65 Z70 65)⟩,⟨Z1081,Z4839,Z1081,Z1081⟩,⟨Z2110,Z5508,Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6943,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4063 u76 76),(R (R (R Z7700 u44 44) u94 94) u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨(R u26 Z1302 26),(R Z4984 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2338,(R Z5801 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z7043 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4322,(R Z7829 u40 40),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5120 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6387 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4710 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5374,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6802 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3550,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7586 u94 94),Z139⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4890,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2154,(R Z5640 u120 120),Z2154,Z2154⟩,⟨Z3008,Z6972,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4109 u76 76) u120 120),Z7738,(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5022 u76 76) u102 102),Z1369,Z1369⟩,⟨Z2358,(R Z5832 u120 120),Z2358,Z2358⟩,⟨Z3198,Z7095,Z3198,Z3198⟩⟩,⟨⟨Z573,Z4448,Z573,Z573⟩,⟨(R Z1760 u102 102),(R Z5156 u78 78),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2545 49),Z6559,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4742 u76 76) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,Z5401,Z1932,Z1932⟩,⟨Z2769,Z6846,Z2769,Z2769⟩,⟨Z3633,(R (R Z7400 u88 88) u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7503 u88 88),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),Z4787,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2010,Z5441,Z2010,Z2010⟩,⟨(R u127 Z2847 127),(R Z6884 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3986,(R (R Z7647 u44 44) u108 108),(R u1 Z211 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4937 u76 76),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2189,Z5707,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4172 u78 78),(R Z7769 u40 40),(R Z400 u88 88)⟩,⟨Z1466,(R Z5052 u76 76),Z1466,Z1466⟩,⟨(R (R Z2400 u78 78) u102 102),Z5991,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u63 Z3234 63),(R Z7127 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4572,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R Z5186 u78 78),Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z6693,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7530 u88 88),(R u1 Z39 1)⟩,⟨Z1063,(R Z4810 u120 120),Z1063,Z1063⟩,⟨(R (R Z2082 u102 102) u120 120),Z5487,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u49 Z2920 49),(R (R Z6910 u40 40) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z261,Z4042,(R (R Z7679 u44 44) u108 108),Z261⟩,⟨(R u26 Z1290 26),(R (R Z4957 u76 76) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2305,Z5785,Z2305,Z2305⟩,⟨Z3112,(R (R Z7027 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),Z4297,(R (R Z7803 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1520,(R Z5089 u78 78),Z1520,Z1520⟩,⟨Z2495,(R (R (R Z6213 u44 44) u82 82) u108 108),Z2495,Z2495⟩,⟨(R u127 Z3260 127),(R Z7156 u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4652,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1851,Z5344,Z1851,Z1851⟩,⟨(R Z2673 u20 20),Z6747,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3501,(R (R Z7277 u40 40) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R Z7563 u88 88),(R u1 Z91 1)⟩,⟨Z1086,Z4860,Z1086,Z1086⟩,⟨Z2116,(R Z5608 u102 102),Z2116,Z2116⟩,⟨(R u26 Z2972 26),(R (R Z6948 u88 88) u94 94),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4076 u76 76),(R (R Z7714 u40 40) u94 94),(R u15 Z305 15)⟩,⟨(R u26 Z1306 26),(R Z4990 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2344,(R (R Z5808 u102 102) u120 120),Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z7051 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4340,(R (R Z7833 u44 44) u108 108),Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5383 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2733 113),Z6817,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3574,Z7353,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z156,Z3868,Z7604,Z156⟩,⟨Z1129,Z4900,Z1129,Z1129⟩,⟨(R Z2162 u44 44),(R Z5663 u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3015 u90 90),Z6980,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z353,(R Z4114 u76 76),Z7746,Z353⟩,⟨(R Z1388 u95 95),(R (R Z5027 u76 76) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2362,Z5843,Z2362,Z2362⟩,⟨Z3203,(R Z7100 u40 40),Z3203,Z3203⟩⟩,⟨⟨(R Z588 u44 44),Z4466,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,(R (R Z5160 u78 78) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6607,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3373,(R Z7226 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,Z5406,Z1942,Z1942⟩,⟨Z2778,(R Z6856 u40 40),Z2778,Z2778⟩,⟨Z3641,(R Z7412 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7510 u88 88),(R u65 Z25 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4792,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2025,Z5450,Z2025,Z2025⟩,⟨(R Z2855 u120 120),(R Z6894 u40 40),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3997,(R (R Z7655 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u26 Z1236 26),(R (R Z4943 u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2214 u44 44),(R Z5756 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,(R (R Z7011 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4180 u78 78) u120 120),(R Z7778 u40 40),(R Z405 u88 88)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5056 u76 76),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6019,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z7133,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,(R Z4596 u102 102),Z688,Z688⟩,⟨Z1815,(R (R Z5190 u78 78) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2635 113),(R Z6714 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z7256 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u1 Z43 1)⟩,⟨Z1072,(R Z4829 u102 102),Z1072,Z1072⟩,⟨Z2090,Z5493,Z2090,Z2090⟩,⟨(R u113 Z2940 113),(R Z6925 u40 40),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z267,(R (R Z4051 u76 76) u78 78),Z7687,Z267⟩,⟨(R u26 Z1294 26),(R Z4961 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2318,(R Z5789 u102 102),Z2318,Z2318⟩,⟨(R Z3120 u108 108),Z7032,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4301 u120 120),(R (R Z7811 u44 44) u108 108),(R u26 Z465 26)⟩,⟨(R u96 Z1651 96),(R Z5095 u78 78),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2509 49),Z6271,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4672,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1860,Z5348,Z1860,Z1860⟩,⟨(R u84 Z2689 84),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3521,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R Z7567 u94 94),(R u65 Z116 65)⟩,⟨Z1090,Z4866,Z1090,Z1090⟩,⟨Z2134,Z5616,Z2134,Z2134⟩,⟨(R u26 Z2981 26),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4088 u76 76) u102 102),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u15 Z315 15)⟩,⟨(R u26 Z1311 26),(R Z4998 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2349,(R Z5812 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R Z7085 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4358 u120 120),(R (R Z7845 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1733,(R (R Z5135 u78 78) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2536 113),(R Z6519 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,(R (R (R Z7208 u40 40) u82 82) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z760 15),Z4730,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R Z5387 u102 102) u120 120),Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6828,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R (R Z7365 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3876,(R (R Z7624 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z1155,(R (R Z4906 u76 76) u78 78),Z1155,Z1155⟩,⟨Z2170,(R Z5673 u102 102),Z2170,Z2170⟩,⟨(R u63 Z3024 63),(R (R Z6985 u40 40) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z370,(R Z4125 u78 78),(R Z7752 u40 40),Z370⟩,⟨(R Z1393 u95 95),(R Z5034 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2366,Z5853,Z2366,Z2366⟩,⟨Z3214,Z7106,Z3214,Z3214⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨Z1782,(R (R Z5164 u78 78) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2569 113),(R Z6631 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,(R Z7235 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z917,(R Z4750 u76 76),Z917,Z917⟩,⟨(R Z1948 u40 40),Z5413,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2801 u120 120),Z6862,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3647,(R (R (R Z7439 u44 44) u94 94) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u65 Z30 65)⟩,⟨Z1023,(R Z4796 u120 120),Z1023,Z1023⟩,⟨Z2061,(R Z5464 u102 102),Z2061,Z2061⟩,⟨Z2874,Z6899,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z233 65),Z4004,Z7666,(R u65 Z233 65)⟩,⟨Z1277,(R Z4947 u76 76),Z1277,Z1277⟩,⟨(R Z2236 u108 108),(R Z5760 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3095 u44 44),(R Z7016 u40 40),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4262,(R (R Z7787 u44 44) u108 108),(R u1 Z426 1)⟩,⟨(R u26 Z1505 26),(R (R Z5079 u78 78) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6083 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R (R Z4612 u102 102) u120 120),Z692,Z692⟩,⟨Z1822,(R Z5318 u102 102),Z1822,Z1822⟩,⟨Z2652,Z6728,Z2652,Z2652⟩,⟨Z3467,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R (R Z7550 u40 40) u88 88),(R u65 Z63 65)⟩,⟨Z1077,Z4834,Z1077,Z1077⟩,⟨Z2105,Z5504,Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6934,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z285,(R Z4059 u76 76),(R (R (R Z7692 u44 44) u94 94) u108 108),Z285⟩,⟨(R u26 Z1298 26),(R Z4965 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2328,(R Z5797 u102 102),Z2328,Z2328⟩,⟨Z3124,(R (R Z7039 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z475 26),Z4306,(R (R (R Z7824 u40 40) u44 44) u108 108),(R u26 Z475 26)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5101 u78 78),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2522 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3272 63),Z7169,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1867,(R Z5354 u102 102),Z1867,Z1867⟩,⟨(R u49 Z2706 49),Z6790,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7290 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R Z7578 u94 94),(R u65 Z127 65)⟩,⟨Z1094,(R Z4872 u102 102),Z1094,Z1094⟩,⟨Z2144,(R (R Z5622 u102 102) u120 120),Z2144,Z2144⟩,⟨Z2997,Z6961,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z331 79),(R Z4098 u76 76),(R Z7728 u94 94),(R u79 Z331 79)⟩,⟨Z1363,(R Z5017 u76 76),Z1363,Z1363⟩,⟨Z2353,(R Z5816 u102 102),Z2353,Z2353⟩,⟨Z3194,(R Z7091 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4424,Z7851,(R u79 Z551 79)⟩,⟨Z1737,(R Z5151 u78 78),Z1737,Z1737⟩,⟨Z2541,Z6547,Z2541,Z2541⟩,⟨Z3326,(R (R Z7214 u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R Z4736 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5394 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,Z6840,Z2756,Z2756⟩,⟨Z3596,(R Z7380 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3881,Z7631,(R u84 Z177 84)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z4912 u76 76) u78 78) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2180,(R Z5678 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3045 127),(R Z6994 u40 40),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4140 u78 78),(R (R Z7760 u44 44) u108 108),(R Z378 u40 40)⟩,⟨Z1404,(R (R Z5039 u76 76) u120 120),Z1404,Z1404⟩,⟨Z2371,(R Z5863 u120 120),Z2371,Z2371⟩,⟨Z3224,Z7112,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,(R (R Z5175 u78 78) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2575 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R (R Z7240 u82 82) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u84 Z948 84),(R Z4758 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1990,Z5417,Z1990,Z1990⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6867 u40 40),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3658,Z7465,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z969,(R Z4766 u78 78),Z969,Z969⟩,⟨Z2006,Z5438,Z2006,Z2006⟩,⟨(R u63 Z2815 63),(R (R Z6876 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,(R Z3974 u76 76),Z7644,Z194⟩,⟨Z1192,(R (R (R Z4918 u76 76) u78 78) u120 120),Z1192,Z1192⟩,⟨(R Z2186 u108 108),Z5703,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3057 127),Z6999,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z392,(R Z4160 u78 78),Z7766,Z392⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5048 u76 76) u120 120),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2396 u78 78) u102 102),Z5871,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R Z3229 u94 94),(R (R Z7121 u40 40) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4560,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,(R Z5183 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2621 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,(R (R Z7247 u82 82) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z1053,Z4803,Z1053,Z1053⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5477 u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z2884 u40 40),(R (R Z6906 u82 82) u94 94),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z247,Z4032,(R (R Z7673 u44 44) u108 108),Z247⟩,⟨(R Z1286 u90 90),(R Z4953 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z5779,Z2295,Z2295⟩,⟨Z3106,(R Z7021 u40 40),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),Z4282,(R Z7799 u40 40),(R u65 Z446 65)⟩,⟨(R u26 Z1517 26),(R (R Z5085 u78 78) u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2478 u40 40),Z6163,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),Z7150,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,(R Z4640 u120 120),Z697,Z697⟩,⟨Z1847,Z5340,Z1847,Z1847⟩,⟨(R Z2670 u20 20),Z6738,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3496,(R (R Z7274 u40 40) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3794,(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z87 u82 82)⟩,⟨Z1082,Z4845,Z1082,Z1082⟩,⟨Z2112,Z5588,Z2112,Z2112⟩,⟨Z2961,Z6944,Z2961,Z2961⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4069 u76 76),(R (R (R Z7707 u44 44) u94 94) u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨(R u26 Z1303 26),(R Z4987 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2339,(R Z5803 u102 102),Z2339,Z2339⟩,⟨Z3149,(R (R Z7046 u40 40) u82 82),Z3149,Z3149⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4332,(R Z7830 u40 40),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5123 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6411,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7190 u82 82),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4712 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z5378,Z1873,Z1873⟩,⟨(R u113 Z2727 113),(R Z6804 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3551,(R Z7321 u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7587 u94 94),Z141⟩,⟨(R (R Z1125 u82 82) u88 88),Z4894,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2155,(R Z5647 u120 120),Z2155,Z2155⟩,⟨Z3012,Z6974,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4110 u76 76) u120 120),(R Z7741 u40 40),(R u79 Z343 79)⟩,⟨Z1376,(R (R Z5023 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2359,Z5833,Z2359,Z2359⟩,⟨Z3199,(R Z7096 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z579,(R Z4458 u120 120),Z579,Z579⟩,⟨(R Z1761 u102 102),(R (R Z5157 u78 78) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2546 49),Z6563,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7223 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,Z5402,Z1933,Z1933⟩,⟨Z2773,Z6847,Z2773,Z2773⟩,⟨Z3635,(R (R Z7404 u40 40) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R (R Z7505 u40 40) u88 88),(R u65 Z22 65)⟩,⟨(R u84 Z1016 84),Z4789,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2015,Z5442,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6887 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3988,Z7650,(R u1 Z212 1)⟩,⟨(R Z1205 u20 20),(R Z4939 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2203,(R Z5753 u102 102),Z2203,Z2203⟩,⟨Z3068,Z7006,Z3068,Z3068⟩⟩,⟨⟨Z401,(R Z4173 u78 78),(R (R Z7771 u44 44) u108 108),Z401⟩,⟨Z1468,(R Z5053 u76 76),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6007,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z7128,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4580 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R (R Z5187 u78 78) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2632 113),Z6695,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,(R Z7253 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7533 u88 88),(R u1 Z40 1)⟩,⟨Z1064,Z4811,Z1064,Z1064⟩,⟨Z2083,Z5490,Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z262,Z4044,(R (R Z7680 u44 44) u108 108),Z262⟩,⟨(R u26 Z1291 26),(R Z4958 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2312,(R Z5786 u120 120),Z2312,Z2312⟩,⟨Z3115,(R (R Z7028 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z452 65),Z4298,(R (R Z7808 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5090 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u108 108),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7157 u40 40),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4656,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1854,Z5345,Z1854,Z1854⟩,⟨(R u84 Z2682 84),(R Z6751 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3505,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R Z7564 u88 88),(R u1 Z92 1)⟩,⟨Z1087,Z4862,Z1087,Z1087⟩,⟨Z2125,Z5613,Z2125,Z2125⟩,⟨Z2977,(R Z6949 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4085 u76 76) u102 102),(R (R Z7715 u40 40) u94 94),(R u15 Z308 15)⟩,⟨(R u26 Z1307 26),(R Z4992 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2345,(R Z5809 u102 102),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z7052 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4348,(R (R Z7836 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5128 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6495 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R (R Z7203 u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4722 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1894,(R Z5384 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2738 113),(R Z6818 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z7355 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3869,(R (R (R Z7613 u40 40) u44 44) u108 108),Z159⟩,⟨Z1130,(R Z4901 u120 120),Z1130,Z1130⟩,⟨Z2167,Z5668,Z2167,Z2167⟩,⟨(R Z3016 u90 90),Z6981,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z356,(R Z4116 u76 76),(R (R (R Z7749 u40 40) u44 44) u108 108),Z356⟩,⟨(R Z1389 u95 95),(R (R Z5028 u76 76) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2363,Z5849,Z2363,Z2363⟩,⟨Z3208,(R (R Z7102 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z589 u44 44),Z4468,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1770,(R (R Z5161 u78 78) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2550 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R (R Z7227 u82 82) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R Z5409 u120 120),Z1943,Z1943⟩,⟨Z2788,(R (R Z6858 u44 44) u108 108),Z2788,Z2788⟩,⟨Z3642,(R Z7427 u40 40),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R Z7511 u88 88),(R u65 Z27 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4793,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2027,(R Z5451 u120 120),Z2027,Z2027⟩,⟨Z2860,Z6895,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z3998,Z7659,(R u65 Z226 65)⟩,⟨(R u26 Z1238 26),(R Z4944 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2229,(R Z5757 u102 102),Z2229,Z2229⟩,⟨(R Z3092 u44 44),Z7012,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z406,(R Z4182 u78 78),(R Z7779 u40 40),Z406⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5073 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6023,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z7134,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,(R Z4600 u102 102),Z689,Z689⟩,⟨Z1817,(R Z5192 u78 78),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6721,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,(R (R Z7258 u40 40) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7544 u88 88),(R u1 Z44 1)⟩,⟨Z1074,Z4830,Z1074,Z1074⟩,⟨Z2099,Z5495,Z2099,Z2099⟩,⟨(R u113 Z2943 113),Z6929,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z270,(R (R Z4052 u76 76) u78 78),(R Z7688 u94 94),Z270⟩,⟨(R u26 Z1295 26),(R Z4962 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2319,(R Z5790 u102 102),Z2319,Z2319⟩,⟨(R Z3121 u108 108),Z7034,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4302 u120 120),Z7813,(R u26 Z471 26)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5098 u78 78),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2510 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4676,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1863,(R Z5349 u120 120),Z1863,Z1863⟩,⟨(R u84 Z2693 84),(R Z6763 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3524,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7571 u40 40),(R u65 Z117 65)⟩,⟨Z1091,Z4867,Z1091,Z1091⟩,⟨Z2136,(R Z5618 u102 102),Z2136,Z2136⟩,⟨(R u26 Z2984 26),(R Z6955 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4092 u76 76),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u15 Z318 15)⟩,⟨Z1341,(R (R Z4999 u76 76) u120 120),Z1341,Z1341⟩,⟨Z2350,(R Z5813 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3165 127),(R Z7086 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4360 u120 120),(R (R Z7846 u44 44) u108 108),(R u15 Z524 15)⟩,⟨Z1734,(R Z5136 u78 78),Z1734,Z1734⟩,⟨(R u113 Z2537 113),Z6535,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z762 15),Z4732,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R Z5388 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6829 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z7370 u40 40),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3878,(R (R Z7625 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z1167,(R (R Z4908 u76 76) u78 78),Z1167,Z1167⟩,⟨Z2171,(R Z5675 u102 102),Z2171,Z2171⟩,⟨(R u63 Z3025 63),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4126 u78 78),(R Z7753 u40 40),(R Z375 u40 40)⟩,⟨Z1394,(R Z5036 u76 76),Z1394,Z1394⟩,⟨Z2367,(R Z5857 u120 120),Z2367,Z2367⟩,⟨Z3215,(R Z7107 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z619 15),Z4488,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1783,(R Z5168 u78 78),Z1783,Z1783⟩,⟨(R u113 Z2570 113),(R (R (R Z6635 u40 40) u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,(R Z7236 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z939 u20 20),(R Z4752 u78 78),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1950 u40 40),Z5414,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R (R Z6864 u40 40) u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3649,(R Z7442 u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7518 u88 88) u94 94),(R u65 Z31 65)⟩,⟨Z1046,Z4797,Z1046,Z1046⟩,⟨Z2063,Z5466,Z2063,Z2063⟩,⟨Z2877,Z6900,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z237 65),Z4012,(R (R (R Z7668 u40 40) u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1280,(R Z4948 u76 76),Z1280,Z1280⟩,⟨(R Z2237 u108 108),Z5764,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3096 u44 44),(R (R (R Z7017 u40 40) u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4264,(R (R Z7788 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u26 Z1506 26),(R Z5080 u78 78),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2454,(R Z6115 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z7143,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,(R Z4616 u102 102),Z693,Z693⟩,⟨Z1828,Z5323,Z1828,Z1828⟩,⟨Z2655,Z6729,Z2655,Z2655⟩,⟨Z3488,(R Z7268 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z65 65)⟩,⟨Z1078,(R Z4835 u120 120),Z1078,Z1078⟩,⟨Z2107,Z5505,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z6935 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4060 u76 76),(R Z7695 u94 94),(R Z294 u78 78)⟩,⟨(R u26 Z1299 26),(R Z4979 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2329,(R Z5798 u102 102),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z7040 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4308,(R (R (R Z7825 u40 40) u44 44) u108 108),(R u26 Z478 26)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5115 u78 78),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),(R Z6363 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z7170,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4700 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1868 u108 108),Z5359,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2707 49),(R Z6794 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3545,(R Z7291 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R Z7581 u40 40) u94 94),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z4873 u102 102) u120 120),Z1095,Z1095⟩,⟨Z2145,(R Z5623 u102 102),Z2145,Z2145⟩,⟨Z3002,(R Z6964 u40 40),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z334 79),(R Z4100 u76 76),(R Z7729 u94 94),(R u79 Z334 79)⟩,⟨Z1364,(R (R Z5018 u76 76) u120 120),Z1364,Z1364⟩,⟨Z2355,Z5819,Z2355,Z2355⟩,⟨Z3195,(R Z7092 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R Z4436 u102 102),Z7852,(R u79 Z555 79)⟩,⟨Z1752,(R Z5153 u78 78),Z1752,Z1752⟩,⟨(R u49 Z2542 49),(R (R Z6549 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7215 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4738 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1929,Z5395,Z1929,Z1929⟩,⟨Z2765,(R Z6841 u40 40),Z2765,Z2765⟩,⟨Z3613,(R Z7381 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3883,Z7632,(R u84 Z179 84)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4914 u76 76) u78 78),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2181,(R Z5679 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3049 127),Z6995,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4142 u78 78),(R (R Z7761 u44 44) u108 108),(R Z379 u40 40)⟩,⟨(R u26 Z1410 26),(R Z5040 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2375,Z5864,Z2375,Z2375⟩,⟨(R Z3225 u94 94),(R (R Z7113 u44 44) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4504 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1789,(R Z5176 u78 78),Z1789,Z1789⟩,⟨(R Z2593 u82 82),Z6659,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3432,(R (R (R Z7241 u40 40) u82 82) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z4759 u78 78) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1998 u40 40),Z5431,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,(R Z6868 u40 40),Z2806,Z2806⟩,⟨Z3661,(R Z7471 u40 40),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30128 ok30128)
