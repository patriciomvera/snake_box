import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 7748515319844572790844) (lf 57349)) (node (lf 1269911) (lf 13691543616) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 1008905279020367912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 14966816828) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187435657) (lf 878285499884830736) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 702640709391581200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 1080963973643681836) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007283) (lf 122610311331932) (lf 2007283) (lf 2007283))) (node (node (lf 10035389081661512712200) (lf 112160655564828) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134702859493557) (lf 83567179038744) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733373595) (lf 1008916279774150708) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 103365233573926) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054252200188107210760) (lf 837765199141748782) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064504349) (lf 981870486713892892) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 123158994157664) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 13288276038) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3359067) (lf 990895279363031100) (lf 1597575)) (node (lf 4362346521) (lf 113263121031246) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147913) (lf 117653516058664) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 14764728412) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 112163273441296) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 79169132527632) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 113263120072748) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023639) (lf 127552476479496) (lf 2023639) (lf 2023639))) (node (node (lf 1728659) (lf 107214061027368) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651925142) (lf 8264952076524132401176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287716380) (lf 1008906378532094006) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 11409162282) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 819754099167117364) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021045) (lf 8855274910680699322396) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990819) (lf 1135030264822464608) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 884816) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3178857) (lf 1613957) (lf 1613957)) (node (lf 1400995) (lf 123158994116704) (lf 1400995) (lf 1400995)) (node (lf 113813212455051) (lf 131955086458920) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 122607492759602) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787531) (lf 878301993096364056) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284441139) (lf 1008916277358231568) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007261) (lf 981902372551442476) (lf 2007261) (lf 2007261)) (node (lf 140753999134904) (lf 91268860657676) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1253509) (lf 123151745089571) (lf 1253509) (lf 1253509)) (node (lf 12416639157) (lf 981894680130830360) (lf 12416639157) (lf 12416639157)) (node (lf 139103322218653) (lf 1008916280176803898) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 134152364916786) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164998020038606860) (lf 100066497396790) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806208975238779568160) (lf 963882480913006620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 1135039061183922288) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 7453313359374526644262) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541129293831) (lf 3195253) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241161) (lf 1008926174237950042) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 109962840096812) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 122608834707526) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 89620666974236) (lf 9731956875) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 9297861658262689251352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951430) (lf 819754092523339828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 6789167508031340363788) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 13423370284) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393243) (lf 85766202261532) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555800657) (lf 113263388508224) (lf 53332555800657) (lf 53332555800657)) (node (lf 3285391) (lf 12617187388) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 107214866481210) (lf 121508719730829) (lf 121508719730829)) (node (lf 178125514752004) (lf 113254932512808) (lf 178125514752004) (lf 178125514752004)) (node (lf 1621357445551800360) (lf 1004393985495842824) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3293509) (lf 846777890921480248) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548869) (lf 3162451) (lf 8117459208518689669180) (lf 548869)) (node (lf 1237135) (lf 117660831105088) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 109963377033256) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 13288333382) (lf 15772246187) (lf 15772246187))) (node (node (lf 900803497552822404) (lf 89619861700624) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59927477723179) (lf 918820095554453520) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 927843783054671916) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072821) (lf 91268592222216) (lf 2072821) (lf 2072821))) (node (node (lf 9731940489) (lf 981874339434151964) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 963853888912719896) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 963882482523619380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 11140726822) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101715094462601) (lf 109964250431534) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860061) (lf 918829991964557340) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 981897981886939214) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 134153707094086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3244381) (lf 1098993765584617552) (lf 1335443)) (node (lf 6510092321) (lf 119860190797914) (lf 6510092321) (lf 6510092321)) (node (lf 1044945627757707400) (lf 138546787123240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194319) (lf 1564780) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 1080971122617221136) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 981863889644126224) (lf 16040452263) (lf 16040452263)) (node (lf 16309248211) (lf 131954818023468) (lf 16309248211) (lf 16309248211)) (node (lf 16577781975) (lf 801715507710803976) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 107214597963816) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 900819991233216536) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977949) (lf 1008916279908368438) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 127554758180906) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 109964250480692) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198964) (lf 927827290380304412) (lf 138551150198964) (lf 138551150198964)) (node (lf 7315726437) (lf 1008919579919646798) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 134154512400466) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 963883583041880142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 1008919572671741992) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132188991568) (lf 990896933999181884) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 112710479126669) (lf 109962102767640) (lf 112710479126669) (lf 112710479126669)) (node (lf 92487031319405306755432466) (lf 1008918476381487120) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 1008926169741606956) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 103363488743436) (lf 2056315) (lf 2056315))) (node (node (lf 1482909) (lf 131952334995496) (lf 1482909) (lf 1482909)) (node (lf 1531963) (lf 927853683625541656) (lf 1531963) (lf 1531963)) (node (lf 139103053652125) (lf 8265069188806141919290) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105597) (lf 111063023042616) (lf 2105597) (lf 2105597))) (node (node (lf 14832345243) (lf 112163273752630) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705568800) (lf 1135019266753396764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 9298167932724164952142) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1098969576328790054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333122668064743432) (lf 1135026963804553306) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 120960038027404) (lf 109963242799148) (lf 120960038027404) (lf 120960038027404)) (node (lf 16309182643) (lf 1044943972181205062) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 85766403620892) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 83567179005976) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 109963242897460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 828739302619283468) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 113262784528428) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 981870486713860124) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 131955086458944) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326217) (lf 134153036005436) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 112163273785402) (lf 270351) (lf 270351)) (node (lf 13758963909) (lf 131948911886376) (lf 13758963909) (lf 13758963909)) (node (lf 15638257865) (lf 14966423564) (lf 15638257865) (lf 15638257865)) (node (lf 3227975) (lf 9002893914660080746552) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 8117477222917199183932) (lf 1106053)) (node (lf 1826959) (lf 123158389325888) (lf 1826959) (lf 1826959)) (node (lf 127007486173319) (lf 102258876825640) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930605) (lf 1564752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1812045835) (lf 878300893047848976) (lf 1812045835) (lf 1812045835)) (node (lf 1351139265865949226) (lf 109960826781712) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1513271053890756686) (lf 13422297132) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007221) (lf 103363220307976) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1134990677302935576) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1135019268364009524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 11140956198) (lf 1056863) (lf 1056863))) (node (node (lf 828750302635278472) (lf 927848737299611694) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221912093) (lf 918833290499489820) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 981902379933450326) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 120959835799626) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3408225) (lf 127550597431376) (lf 872488965)) (node (lf 10805780625) (lf 131954818703472) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 119860189937704) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 16375513183) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 107212584583192) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174669969) (lf 900818891184701456) (lf 16174669969) (lf 16174669969)) (node (lf 14832787653) (lf 119860458373164) (lf 14832787653) (lf 14832787653)) (node (lf 16577896633) (lf 828737105475076104) (lf 16577896633) (lf 16577896633))) (node (node (lf 1253523) (lf 13423370280) (lf 1253523) (lf 1253523)) (node (lf 35737953558553) (lf 109961363849240) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766861) (lf 109963645550650) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023647) (lf 103366038880306) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 963877534721294388) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150149788) (lf 112163609083932) (lf 138551150149788) (lf 138551150149788)) (node (lf 7315693637) (lf 1008923977966157910) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 16375513176) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 1135020366734786638) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 1135024762163740712) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 1004413780731969604) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 927848735823216664) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 9298167898639304491024) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426915254295) (lf 1135030259721961516) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980599027) (lf 9395896332) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 95668450738220) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 1135019266484961304) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 9298239979323086733370) (lf 778331) (lf 778331)) (node (lf 2105569) (lf 120958627840056) (lf 2105569) (lf 2105569))) (node (node (lf 10805813389) (lf 981884785264377910) (lf 10805813389) (lf 10805813389)) (node (lf 614467) (lf 9298239962830412316700) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 8855446081551400173658) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 846770195682263082) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061028098951421958) (lf 3375485) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884532266470469812234) (lf 1135030262339436640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 1008905279020367916) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329300533) (lf 1044950569250971730) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892968591) (lf 878301993364799516) (lf 13892968591) (lf 13892968591)) (node (lf 1387172460931514421) (lf 981868287690604568) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 189121973370904) (lf 981883680853590068) (lf 189121973370904) (lf 189121973370904)) (node (lf 114852675792889672658288700) (lf 846753701128798220) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945346057) (lf 123156241842220) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150619963546) (lf 783712100156801052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 1135024762163740736) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375377) (lf 115461874925636) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 1008908582051905594) (lf 778267) (lf 778267)) (node (lf 13758931077) (lf 819754091852234792) (lf 13758931077) (lf 13758931077)) (node (lf 16175145161) (lf 14966636582) (lf 16175145161) (lf 16175145161)) (node (lf 3244363) (lf 1098979471933440056) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 990895278289190972) (lf 1597573)) (node (lf 2214830097) (lf 138551552344128) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 1135009369000722472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 14966997074) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 107212047908880) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 981863889644093456) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 123151745286188) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9127460872) (lf 2023543) (lf 2023543))) (node (node (lf 10109185075051814371347) (lf 10939105320) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 135802102669479) (lf 900818891721572376) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 9298167918430513791028) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 103365502009386) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 1008913530592428078) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810925) (lf 900822190524940316) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 1008926176720978010) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 14093533264) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 319523) (lf 117661435977814) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 113263388508200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 860288695306485802) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 878297595049787416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16107552912) (lf 1008885487811166224) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 963883575726948396) (lf 1728709) (lf 1728709)) (node (lf 16443580601) (lf 990866690986868744) (lf 16443580601) (lf 16443580601))) (node (node (lf 10537345157) (lf 117658683621416) (lf 10537345157) (lf 10537345157)) (node (lf 31339638497305) (lf 1134990677303099416) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980386013) (lf 1080966172667019322) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 11946033202) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962124) (lf 1080971125033140276) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516143) (lf 1008916278163537948) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1080983771027472474) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 15570141288) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981061849222) (lf 1008923977362178134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1080987063388209192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 122608700555332) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 1008895936929988632) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 900805697581842456) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 112163609231406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315739) (lf 127552744914956) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 102265520603180) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 8855446045267516456984) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 119860189937728) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 107764756545596) (lf 3195139) (lf 3195139))) (node (node (lf 121508719763613) (lf 1080971125167358006) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663171) (lf 102258474057768) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 105015709261880) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 828760195219259442) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187370119) (lf 3539325) (lf 110511187370119) (lf 110511187370119)) (node (lf 129204361715851) (lf 684626310882066448) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717255) (lf 109963377033260) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675403390463279156) (lf 120952655151192) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 82209907356971112272592904) (lf 107212853215260) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058227) (lf 783709901133545496) (lf 12685058227) (lf 12685058227)) (node (lf 51133398212635) (lf 112163609280564) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067049149) (lf 990868891083964428) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345598984) (lf 138549404860460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026797) (lf 109961632120860) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 1135039055815114816) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 134153572876356) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 1135009371618508858) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 112162266054696) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 14966734898) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 1044936275868319800) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 882808888305942588) (lf 90117)) (node (lf 1269903) (lf 13691805760) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 1080962874132037672) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 13154902084) (lf 16040943787) (lf 16040943787))) (node (node (lf 684626317392527492) (lf 734172510832263184) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944578863022218) (lf 702640709660016656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 102258876825644) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662517) (lf 127550597431391) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956877) (lf 112163273539612) (lf 9731956877) (lf 9731956877)) (node (lf 16443187381) (lf 109961363685400) (lf 16443187381) (lf 16443187381)) (node (lf 138003407855819) (lf 1080973873812209716) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 107763280150566) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330573028833030774792) (lf 95668450885678) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 68723570860085) (lf 1008892084880769052) (lf 68723570860085) (lf 68723570860085)) (node (lf 876579) (lf 131955087179888) (lf 876579) (lf 876579)) (node (lf 3244315) (lf 120959567364166) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3391835) (lf 1098981670956924988) (lf 1204363)) (node (lf 6509830169) (lf 117661167280214) (lf 6509830169) (lf 6509830169)) (node (lf 128106595131529) (lf 119852807749672) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 14967079004) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 927848735286345744) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 109960826814480) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 117661166649388) (lf 14698602707) (lf 14698602707)) (node (lf 2023607) (lf 9127690248) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 98966985670696) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8855247886883911794712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1135007169977516086) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 115460130095146) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 837768497676632116) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 9297996768450533867548) (lf 139100906021021) (lf 139100906021021)) (node (lf 1597603) (lf 1135039060915486832) (lf 1597603) (lf 1597603)) (node (lf 3359023) (lf 16375513168) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 131955086876784) (lf 1466531) (lf 1466531)) (node (lf 129207314784459) (lf 138552156323880) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577312605488510992464) (lf 1004411580903374904) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112710479093899) (lf 837759151089598488) (lf 112710479093899) (lf 112710479093899)) (node (lf 30240126951443) (lf 1080973871396290576) (lf 30240126951443) (lf 30240126951443)) (node (lf 2007237) (lf 1008923970718318636) (lf 2007237) (lf 2007237)) (node (lf 135256306679992) (lf 93467883945996) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1482905) (lf 123156241842216) (lf 1482905) (lf 1482905)) (node (lf 12416639129) (lf 1008916277895102488) (lf 12416639129) (lf 12416639129)) (node (lf 16980353229) (lf 1080973874214862906) (lf 16980353229) (lf 16980353229)) (node (lf 8657969249) (lf 103366441533496) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164998020239958028) (lf 107214598045750) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11806492703664705601592) (lf 981896879422521372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 8265105228598277226574) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 828753596807315494) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271621) (lf 3228021) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999369) (lf 1008926176385433690) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960038027460) (lf 1008901980485435436) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 945864779774967878) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 107212853018652) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 83565836828696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 837768491032854580) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 6936804511016068513804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 13691543596) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 109961632088092) (lf 102816351084699) (lf 102816351084699)) (node (lf 70925010313297) (lf 117661435084864) (lf 70925010313297) (lf 70925010313297)) (node (lf 3178761) (lf 120958896275516) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 109963646361658) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 117653515894824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551783976) (lf 1004411577682149384) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3342661) (lf 846777892263657528) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 90119) (lf 3195219) (lf 891816087560699964) (lf 90119)) (node (lf 1564823) (lf 119857706909760) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 112162400288808) (lf 118210990497927) (lf 118210990497927)) (node (lf 1126030764498567338) (lf 14966898758) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 900803498022609030) (lf 107212047745040) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 8264843985735028801552) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 1008908577555300396) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549813) (lf 93467615510536) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 981891931620196380) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 981868287690637336) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 981896881033134132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 11140792358) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10805780617) (lf 112161864310830) (lf 10805780617) (lf 10805780617)) (node (lf 35738221977645) (lf 6862999529118679597084) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 1008919579651211342) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 13556645962) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3277149) (lf 7248478288) (lf 1597587)) (node (lf 10805813401) (lf 123158725419104) (lf 10805813401) (lf 10805813401)) (node (lf 1044945627757707400) (lf 13691846696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194287) (lf 884831) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 13624500363) (lf 13624500363)) (node (lf 16040452239) (lf 1008885487811002384) (lf 16040452239) (lf 16040452239)) (node (lf 14698569875) (lf 138551887888428) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7231952413996934955016) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 102265520603176) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 918834389742698520) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853197) (lf 1135017069474971702) (lf 14832853197) (lf 14832853197)) (node (lf 2056415) (lf 11409391658) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 112163273736244) (lf 12550627467) (lf 12550627467)) (node (lf 1135011022429913244) (lf 1008892084880932892) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852597349) (lf 1080977173957705806) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 14764703832) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 981897979403911246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 1080977167783411752) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 105015977803836) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479093893) (lf 109964250251288) (lf 112710479093893) (lf 112710479093893)) (node (lf 92487031319406406267060242) (lf 1080976070419546128) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426915254355) (lf 1080983764853276716) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615707) (lf 107761535320076) (lf 8389615707) (lf 8389615707))) (node (node (lf 1482885) (lf 131954482479144) (lf 1482885) (lf 1482885)) (node (lf 33539064487979) (lf 981896879154085912) (lf 33539064487979) (lf 33539064487979)) (node (lf 9298167940976811278492) (lf 8855419042361449857082) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249050865) (lf 12348686392) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386186381) (lf 927841589735833654) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 8265069172313467502620) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 8265123247394833252438) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 6936804527508742930474) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 112162266054700) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056519836713138) (lf 122609103372362) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 109961363652632) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287348761) (lf 112162266153012) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329235005) (lf 8117396131735627300876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 117658683621420) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 1008892084880736284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 138552156323904) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 108864805060676) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 927843788759089210) (lf 778273) (lf 778273)) (node (lf 15369576645) (lf 138546786959400) (lf 15369576645) (lf 15369576645)) (node (lf 16175145189) (lf 860288693293219852) (lf 16175145189) (lf 16175145189)) (node (lf 3260743) (lf 101160975990840) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 909830486070214716) (lf 1138821)) (node (lf 8191210140627507527822) (lf 131952334995520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 109963645501480) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 778320) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 112159850037264) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1513262256791076880) (lf 13690732588) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980549861) (lf 107761266884616) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570224147) (lf 1134996726765027356) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 918829991696121880) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 8265069185507607035956) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 134151559610406) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 963865988708352046) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 9297969746852769595420) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 1008923977697722454) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 127556905664586) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 134148204101712) (lf 4630585349)) (node (lf 15100813465) (lf 138551888470140) (lf 15100813465) (lf 15100813465)) (node (lf 50033081278475) (lf 123158724870184) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 16376389748) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559941) (lf 89620398571544) (lf 15944059559941) (lf 15944059559941)) (node (lf 1425552) (lf 900819990696345616) (lf 1425552) (lf 1425552)) (node (lf 16443482323) (lf 123158993305644) (lf 16443482323) (lf 16443482323)) (node (lf 16577798329) (lf 846751502105542664) (lf 16577798329) (lf 16577798329))) (node (node (lf 12147990675) (lf 13691543592) (lf 12147990675) (lf 12147990675)) (node (lf 31339772715033) (lf 112160387104792) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733389981) (lf 112162668806202) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023615) (lf 107764085456946) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 981891933230809140) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 927851484870721564) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1080981572004216918) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 127558113624156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 819750800901554310) (lf 1135020368882270286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1008926169741606952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095555379338) (lf 963859940656201752) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816485367955) (lf 702645107438092312) (lf 102816485367955) (lf 102816485367955)) (node (lf 103366625961301253300994070) (lf 1135039055815114796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599019) (lf 115458116829196) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 107214061027372) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 8265069170114444247064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 13691846720) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 127555697705016) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684894365) (lf 981891933365026870) (lf 12684894365) (lf 12684894365)) (node (lf 680003) (lf 95660598984744) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 9298167939321234718810) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 828760193340211250) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061028098951421956) (lf 3391869) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884532267569981440010) (lf 1135030264486920288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43435743043599) (lf 1080962874132037676) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407238955417700) (lf 115455969452114) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1187857) (lf 837759151358033948) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 1008889885857480728) (lf 103916265447603) (lf 103916265447603)) (node (lf 189122443157528) (lf 1008905279020466228) (lf 189122443157528) (lf 189122443157528)) (node (lf 114852675792889672121417788) (lf 7748479264659274694668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48930482233353) (lf 123158389325868) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 810733698323677212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1008926169741606976) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 13154058308) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 1008913531397734458) (lf 188431) (lf 188431)) (node (lf 125907840311429) (lf 837768490630152232) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080992019110461640) (lf 12819185706) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260747) (lf 945857084065988664) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 103361341423676) (lf 1138823)) (node (lf 4362346525) (lf 13691846819) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 13422297128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 1564760) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 109962102702096) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 1008885487810969616) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 131948912050220) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 115457848393736) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237139) (lf 4496654376) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 918833290231054360) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 109963377115190) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 107763548586026) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 1080959579020197934) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 918836589034422300) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 1080983770759037018) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 720976) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 119860458971226) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 117661435084840) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 1004410480989077554) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887652990688889487364) (lf 810737553325326360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16107552912) (lf 112163608985616) (lf 16107552912) (lf 16107552912)) (node (lf 2007251) (lf 1008919572671741996) (lf 2007251) (lf 2007251)) (node (lf 17248886969) (lf 74774039101448) (lf 17248886969) (lf 17248886969))) (node (node (lf 12147990681) (lf 117660831105064) (lf 12147990681) (lf 12147990681)) (node (lf 35737953443865) (lf 112163609051160) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 1135009369000771642) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 115460666966066) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875817996) (lf 1135014320561684532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564859) (lf 1080973872201596956) (lf 1564859) (lf 1564859)) (node (lf 134155989721284) (lf 1135026966556016730) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178809) (lf 134155988795496) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 1135030259721961512) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 1004423676336767044) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 1008913529116033048) (lf 3154255887) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 918820096091324440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 1008916279371497518) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 9396125708) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 10939269164) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393267) (lf 9298167903037351002136) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 123158724870208) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 108864268189756) (lf 3219847) (lf 3219847))) (node (node (lf 12684861581) (lf 1135007172595253302) (lf 12684861581) (lf 12684861581)) (node (lf 1728707) (lf 4295327784) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800420) (lf 12818907144) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195205) (lf 7748479285549995622450) (lf 3195205) (lf 3195205)))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167022219) (lf 900803498021683216) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813078204559) (lf 112162400288812) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798452) (lf 7248535640) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389073414974177288) (lf 109964250284060) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460787) (lf 810731499300421656) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961242) (lf 927851486481334324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 93469628776486) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330573015638421454856) (lf 810743601377476654) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738222026781) (lf 112160655376412) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 113263389507662) (lf 876645) (lf 876645)) (node (lf 3391763) (lf 111063962566726) (lf 3391763) (lf 3391763))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 927840484519739432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960523) (lf 12819300408) (lf 7449960523) (lf 7449960523)) (node (lf 3539279) (lf 1098979471933669432) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 7453376421863937851452) (lf 155653)) (node (lf 1564827) (lf 113260637044800) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 1135006070465789992) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 13154115652) (lf 16846250187) (lf 16846250187))) (node (node (lf 7379382255801213173892) (lf 89619861667856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 702640711002193936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 109963645501484) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 76974940848136) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956873) (lf 927831143905607708) (lf 9731956873) (lf 9731956873)) (node (lf 16443220149) (lf 112160386940952) (lf 16443220149) (lf 16443220149)) (node (lf 120410684874907) (lf 1135017069340753972) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 108862791794726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893321) (lf 107214061174830) (lf 10268893321) (lf 10268893321)) (node (lf 33539064438813) (lf 1080949679992438812) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 138552156946556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 127556637229126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3490139) (lf 107759387934788) (lf 1335435)) (node (lf 4362346513) (lf 117661167542358) (lf 4362346513) (lf 4362346513)) (node (lf 127556839325892) (lf 123151745286184) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194347) (lf 15570108511) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 112159850070032) (lf 16040452267) (lf 16040452267)) (node (lf 16309215443) (lf 119860189937708) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 134149546344456) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 107214463729704) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9297969744653746339864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977997) (lf 112163609296950) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105535) (lf 11409227818) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 98966985769012) (lf 14698127515) (lf 14698127515)) (node (lf 139100905971869) (lf 109961632284700) (lf 139100905971869) (lf 139100905971869)) (node (lf 8929278100447367282850) (lf 963883583645859918) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 14093582418) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 131955087138928) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 963883575726948392) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242064) (lf 1004418177973239864) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 86321394720901) (lf 89620398735384) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031319406406334308386) (lf 1135017066924834832) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134155184259268) (lf 1080981565829988396) (lf 134155184259268) (lf 134155184259268)) (node (lf 140753999036600) (lf 97865930522636) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12147990661) (lf 123151745310760) (lf 12147990661) (lf 12147990661)) (node (lf 12416622745) (lf 1080973871933161496) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 1135017069743407162) (lf 14832738461) (lf 14832738461)) (node (lf 8657969217) (lf 107764488110136) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361549) (lf 109963377926198) (lf 10537361549) (lf 10537361549)) (node (lf 96718788228421268288241696) (lf 1008918477186793500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 8265123242996786741326) (lf 16040927463) (lf 16040927463)) (node (lf 3473723) (lf 8560118003799113007142) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541129293829) (lf 3277173) (lf 22541129293829) (lf 22541129293829)) (node (lf 1333122668064743462) (lf 1080983768276009050) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 990904631520952460) (lf 837768490630152236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 122608834773062) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 85764860043292) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 810731499300388888) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 900822192135553076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 7305739392490930634764) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 13691805740) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 112160655343644) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555735073) (lf 119860458373184) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 127555966140476) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 109964250529850) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 119852807585832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145191) (lf 12818939916) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 882806687403638840) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 9002902924058358759484) (lf 155659)) (node (lf 1826967) (lf 119859854393408) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 1080963973643681832) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 13556768842) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900803498022609028) (lf 783715955024183312) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59927477723149) (lf 79167790317584) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 1080966172666970156) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007269) (lf 97865662087176) (lf 2007269) (lf 2007269))) (node (node (lf 10805715081) (lf 1008895937198424092) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 1008889885857513496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1008918478797406260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 120957419880486) (lf 1056891) (lf 1056891))) (node (node (lf 12416458905) (lf 112163273687086) (lf 12416458905) (lf 12416458905)) (node (lf 35738221977629) (lf 810733699129049116) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 1080977173689270350) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 115462277578826) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 120953527566416) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 123158725681248) (lf 10805813393) (lf 10805813393)) (node (lf 127556839325832) (lf 113263120072744) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943823) (lf 1826924) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 878287699444989976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1080943082922672144) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 113263388508204) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 828737103596027912) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537345171) (lf 10939269160) (lf 10537345171) (lf 10537345171)) (node (lf 31339772813337) (lf 900822190256504856) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 8265069186607118663734) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 134151828045866) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 927840490224205876) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 1080949679992602652) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 1135020369486250062) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 15570108504) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 1008919577168183374) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509461643) (lf 1135020364117164072) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 122608163848252) (lf 17248952553) (lf 17248952553))) (node (node (lf 702640716170477700) (lf 112161126023192) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619602099) (lf 1135019265948090384) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587159) (lf 1135026961187029036) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 108861046964236) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733705035399300) (lf 138549404860456) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 33539064422427) (lf 1008918476918358040) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 9298140900131284402234) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 115461069619256) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230797) (lf 927848737836482614) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 8855446047466539712540) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 9298140915524447191126) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 828755795293700138) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 1080987066810892384) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960037978252) (lf 927840484519739436) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007157) (lf 115455096979538) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 878300893853155356) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 112160386908184) (lf 64325524332597) (lf 64325524332597)) (node (lf 189122443157590) (lf 927840484519837748) (lf 189122443157590) (lf 189122443157590)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7896026202252887867526) (lf 117660831105068) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 1080949679992406044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 981897974504865856) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195149) (lf 111063828348996) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 963877535123947578) (lf 221207) (lf 221207)) (node (lf 13490495621) (lf 112161863352360) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388489) (lf 122604942622732) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162443) (lf 990893079265935416) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 945859281344397372) (lf 1204357)) (node (lf 1318945) (lf 131954482479168) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1008908577555300392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429734148749317144620) (lf 1826896) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033271307) (lf 837759150552727568) (lf 5033271307) (lf 5033271307)) (node (lf 1351139265865949196) (lf 927820693310341136) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1513271052884099088) (lf 113254932676652) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549813) (lf 108860778528776) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570256915) (lf 1135014318951071772) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 6715425574329711493144) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 8855401024664405458996) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 97867943788586) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 918834390011133980) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 1080981571735781462) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 13556875338) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 1098993765584666706) (lf 4630618117)) (node (lf 15100813457) (lf 113263389204558) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519692063694914) (lf 131954818023464) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 122606687289382) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740152582149) (lf 107212584615960) (lf 24740152582149) (lf 24740152582149)) (node (lf 1966254) (lf 900822189719633936) (lf 1966254) (lf 1966254)) (node (lf 1810643) (lf 131955086458924) (lf 1810643) (lf 1810643)) (node (lf 17248985321) (lf 846751503984590856) (lf 17248985321) (lf 17248985321))) (node (node (lf 1286291) (lf 113260637044776) (lf 1286291) (lf 1286291)) (node (lf 35737953542185) (lf 1008889885857677336) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 927843783054721082) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 108863597101106) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025421) (lf 1008905283517022260) (lf 33537051025421) (lf 33537051025421)) (node (lf 516155) (lf 963880281889751068) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 1135024767532761174) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 14764834908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652258) (lf 981902379597906006) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 1080983764853276712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095354028164) (lf 963877532842246168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213615283) (lf 702645107706527768) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215151126) (lf 6862999539014284247086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 9395961868) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 98966985670700) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 8265123213309972791320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 113263120072768) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 12348915768) (lf 3162371) (lf 3162371))) (node (node (lf 14832378013) (lf 1008906383028650038) (lf 14832378013) (lf 14832378013)) (node (lf 1614019) (lf 98959536521256) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 9298239996915272777818) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 828760193877082162) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816082649227) (lf 1135039058432458864) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1135006070465789996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798452) (lf 122609640243282) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361882121) (lf 878304192388087836) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622771) (lf 1080947480969150488) (lf 12416622771) (lf 12416622771)) (node (lf 1794139) (lf 1080962874132135988) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 846753703007846412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48932092911641) (lf 131952334995500) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548349) (lf 837755296490553372) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1080987063388209216) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8412634141899923931268) (lf 98960341893160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 14966669354) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 101162318233656) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1098981670956695612) (lf 1204359)) (node (lf 6509830173) (lf 13691846851) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147973) (lf 13690732584) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211047) (lf 1826904) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 109964250185744) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 1080943082922639376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 138546787123244) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023667) (lf 9127526408) (lf 2023667) (lf 2023667))) (node (node (lf 1269907) (lf 13086588968) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 7600869289869380583448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067610) (lf 112162400370742) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105595) (lf 108863060230186) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957988797898440714) (lf 1080971124630487086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570745373) (lf 7600896313666168111132) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 1135026966287581274) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 14764703824) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155205) (lf 3162467) (lf 1155205) (lf 1155205)) (node (lf 417827) (lf 119860459233370) (lf 417827) (lf 417827)) (node (lf 120410416455883) (lf 119860458373160) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926084186193) (lf 1004411580500721714) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9887652997285959254020) (lf 878300893584719896) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1966224) (lf 927851484065415184) (lf 1966224) (lf 1966224)) (node (lf 16443482309) (lf 1080977167783411756) (lf 16443482309) (lf 16443482309)) (node (lf 140753999134952) (lf 1098953083654373384) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1286297) (lf 119857706909736) (lf 1286297) (lf 1286297)) (node (lf 11511025036863824265240) (lf 927851484602286104) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103322218701) (lf 112163609329722) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067569) (lf 11946098738) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164998020239958042) (lf 837769597188259894) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564855) (lf 1135017067730141212) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1080987069562355808) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 16375513196) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 1135024764781297750) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 1135039055815114792) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 107759388057668) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 1080971123154092056) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 8043483061248158040088) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 1135017068938100782) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 134149814779916) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 13086752812) (lf 10268893319) (lf 10268893319)) (node (lf 103916399583387) (lf 85764860084252) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 131954818023488) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 111063291478076) (lf 3227907) (lf 3227907))) (node (node (lf 14832345229) (lf 1135014320695902262) (lf 14832345229) (lf 14832345229)) (node (lf 1613893) (lf 13422133288) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 9127583752) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 7231970454783723536440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (node (lf 837765199679471754) (lf 918817896531165200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 963870381587218476) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407238955302964) (lf 14966161496) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 10035389081661512728588) (lf 112160655302684) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443154611) (lf 819738698689380376) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357895706) (lf 963880283500363828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224522429) (lf 97867675353126) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330573028833030774806) (lf 878300895061114926) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 68723839311931) (lf 927827290380140572) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 117661436018774) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 13288210502) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 13423108160) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 963869282075574312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266891) (lf 14966784056) (lf 8255266891) (lf 8255266891)) (node (lf 3178833) (lf 7305793462074738245692) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 7748524327043827548220) (lf 286725)) (node (lf 1826971) (lf 113262784528448) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 100059853537320) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 14966882372) (lf 16846250155) (lf 16846250155))) (node (node (lf 900799099506311300) (lf 107212047712272) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538124898317) (lf 900805697044971536) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 112162668757036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549861) (lf 6789032397843495747592) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520417976457) (lf 963877533110681628) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675520925874) (lf 927825091356885016) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003407790235) (lf 927853685504589876) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 111061815083046) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12416393367) (lf 109962841055278) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 1134992876326191132) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 963883583377424462) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 13288439878) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3539291) (lf 1098986069003206724) (lf 1597579)) (node (lf 6509830161) (lf 119860190535770) (lf 6509830161) (lf 6509830161)) (node (lf 110514207752328) (lf 131948912050216) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194343) (lf 15571083368) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 981891930814890000) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 927820693310373904) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 123158724870188) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 100066497314856) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 819738699360550936) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 963880283634581558) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 120957688315946) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 107214463828020) (lf 12550627475) (lf 12550627475)) (node (lf 103916332548252) (lf 112160655540252) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876069) (lf 981897982155374670) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 14093746258) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 138552156905596) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243915) (lf 981897974504865832) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161132323209296) (lf 891816085010505788) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 112709673787525) (lf 107212584779800) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 963882480107700240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1135024762163740716) (lf 1761367) (lf 1761367)) (node (lf 140753864818872) (lf 101164465455116) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1286277) (lf 123158389325864) (lf 1286277) (lf 1286277)) (node (lf 101717040857240) (lf 1135017067461705752) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353181) (lf 1008918479200059450) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 108863999754296) (lf 8657838145) (lf 8657838145))) (node (node (lf 12684861595) (lf 109964250497078) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705601568) (lf 1080976071224852508) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 8855446074954330406990) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 846767996659007526) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666164741) (lf 3309941) (lf 22541666164741) (lf 22541666164741)) (node (lf 10920940896786378440712) (lf 1080983770423492698) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 112713499443340) (lf 98960341893164) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846315699) (lf 990900776048754758) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 89620667007004) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286643) (lf 819738698689347608) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553853078) (lf 9297996781644673400884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 7453313345080875483148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 113260637044780) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 927827290380107804) (lf 138001260109979) (lf 138001260109979)) (node (lf 70925010280529) (lf 123158993305664) (lf 70925010280529) (lf 70925010280529)) (node (lf 3293449) (lf 12617351228) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 112162669617210) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 123151745122344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404873) (lf 9396019212) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211591) (lf 882806689282687032) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 7748542341442337062972) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 123156241842240) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 1135007169977434152) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722662957) (lf 14966931530) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1138699) (lf 878297594512916496) (lf 1138699) (lf 1138699)) (node (lf 1351112876580225036) (lf 79169132494864) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 62128917192721) (lf 1135009369000722476) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443547829) (lf 101164197019656) (lf 16443547829) (lf 16443547829))) (node (node (lf 720655664502898824) (lf 1008913529384468508) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 1080947480969183256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 1080976072835465268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 127554489745446) (lf 1056879) (lf 1056879))) (node (node (lf 12416393353) (lf 927837191689322542) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311925) (lf 900818891990007836) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 1135020369217814606) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 13556711498) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1098999263142838352) (lf 1089541)) (node (lf 15100813469) (lf 131954818441328) (lf 15100813469) (lf 15100813469)) (node (lf 127556839309448) (lf 117661166649384) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943791) (lf 16376127604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 89620398538776) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1134986279256424464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 117661435084844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896681) (lf 8117396129536604045320) (lf 16577896681) (lf 16577896681))) (node (node (lf 12147957907) (lf 13423108136) (lf 12147957907) (lf 12147957907)) (node (lf 35737953558569) (lf 918836588765986840) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 9298167919530025418806) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 101167015591986) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 927848737702264884) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429913244) (lf 1134992876326354972) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852630117) (lf 981902380201885782) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 884824) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 1008919579315667022) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314768011) (lf 1080981565829988392) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541480) (lf 1098983325056270396) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7526974222789667537028) (lf 112163273506840) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617462112403) (lf 8855446040869469945872) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106488855) (lf 1080987063388209196) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 111060070252556) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 138551552344104) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1080976070956417048) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 9298167921729048674362) (lf 794719) (lf 794719)) (node (lf 2105585) (lf 12348751928) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730843) (lf 963877534855512118) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 9298167937122211463254) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 8117396148228301717546) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 1080987068958376032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 963869282075574316) (lf 1695823) (lf 1695823)) (node (lf 68727329415221) (lf 990907373118521426) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966136882) (lf 927825091356852248) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549291054346977304) (lf 963869282075672628) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 114852675792889672658419772) (lf 7305757406889440149516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 119857706909740) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1134992876326158364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 1008919572671742016) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326221) (lf 13153992772) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 981886984287633466) (lf 221199) (lf 221199)) (node (lf 15369609413) (lf 1008901980485435432) (lf 15369609413) (lf 15369609413)) (node (lf 15638241481) (lf 12819152934) (lf 15638241481) (lf 15638241481)) (node (lf 3195211) (lf 101162318168120) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 103359999246396) (lf 1335429)) (node (lf 2214830105) (lf 138549404860480) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 1080966172666970152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590572) (lf 14094426194) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885902347) (lf 89619861864464) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 963849490866176016) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756624) (lf 117653516058668) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443547829) (lf 111059801817096) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570453523) (lf 2953117731) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 810731500105793560) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 8855446060660679245876) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007679) (lf 101166478721066) (lf 1007679) (lf 1007679))) (node (node (lf 6107144219) (lf 1008901984982138926) (lf 6107144219) (lf 6107144219)) (node (lf 33538661785629) (lf 837755296893321244) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 1135024767264325718) (lf 1892515) (lf 1892515)) (node (lf 3424553) (lf 134153975529546) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837687255184) (lf 113263389466702) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12175256455500754599946) (lf 138551887888424) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 1044926379995160614) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 783715955561054232) (lf 24740957921293) (lf 24740957921293)) (node (lf 16107552912) (lf 109960826978320) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 138552156323884) (lf 16443400389) (lf 16443400389)) (node (lf 17248985273) (lf 882780301003620360) (lf 17248985273) (lf 17248985273))) (node (node (lf 1482899) (lf 113262784528424) (lf 1482899) (lf 1482899)) (node (lf 35737953542169) (lf 1080947480969347096) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305037) (lf 1008908577555349562) (lf 15101305037) (lf 15101305037)) (node (lf 1958079) (lf 111062620389426) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 1008913530995081268) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 981894680399265820) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 1008926176989413466) (lf 15638241477) (lf 15638241477)) (node (lf 3473719) (lf 134155183489116) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583015338118) (lf 1008923975214694486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1135026961187029032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 107758515585092) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 981891931351760920) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619585683) (lf 702645109048705048) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 900818893197967406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 120955675049996) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175943) (lf 100066497314860) (lf 3691175943) (lf 3691175943)) (node (lf 103916399648939) (lf 9298140881439586730008) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 117661166649408) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 134152767569976) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638221) (lf 1008913531129298998) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 100059182366760) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 9298240000213807661152) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 8117396152626348228658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167055019) (lf 1135039060579942512) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 100059853537324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675407238955417652) (lf 1098993765584617535) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10035172900632860393480) (lf 89620667170844) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 1134990677302902808) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1135006070465888308) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 1044912086343942156) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 48932092846089) (lf 131954482479148) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026805) (lf 85766202294300) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668512) (lf 1135030259721961536) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490065) (lf 13154222148) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 1080971125435793466) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 109963242799144) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 12819251250) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 990893080339775544) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3293529) (lf 103361341489212) (lf 1335431)) (node (lf 2214797329) (lf 113263120769102) (lf 2214797329) (lf 2214797329)) (node (lf 110514274869385) (lf 113254932676648) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 14765514844) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 112161125957648) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1134986279256391696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 13691846700) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023655) (lf 120955406614536) (lf 2023655) (lf 2023655))) (node (node (lf 1466515) (lf 95668450738216) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925158) (lf 7896017195049270280216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 963870381587300406) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 111062083518506) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 1135002774548742190) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 8264979100320919928860) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990851) (lf 1080987069293920352) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 15570108496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 123158993854560) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 123158993305640) (lf 129206509478091) (lf 129206509478091)) (node (lf 111225898279995991999184976) (lf 1004418177570586674) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321394720907) (lf 819744752580083736) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 963880281084444688) (lf 1466419) (lf 1466419)) (node (lf 1810629) (lf 1135020364117164076) (lf 1810629) (lf 1810629)) (node (lf 1153056760913526968) (lf 1098953083654602760) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12147957893) (lf 119859854393384) (lf 12147957893) (lf 12147957893)) (node (lf 101717107974297) (lf 963880281621315608) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709890863261) (lf 927851486883987514) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067553) (lf 11946262578) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 878304194132918326) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 927853683893977116) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1135030265090900064) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 6789167522324991524902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 1135024766928781398) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793849485) (lf 95661806960684) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662515) (lf 122608700719172) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 1135014318682636312) (lf 5301985295) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 8264843990133075312664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 6863008549512073887796) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 6789149493632830849036) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 13423108140) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393259) (lf 837755296490520604) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 138551887888448) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 12617121852) (lf 3260675) (lf 3260675))) (node (node (lf 14832607389) (lf 102265520652346) (lf 14832607389) (lf 14832607389)) (node (lf 178127595151426) (lf 13690568744) (lf 178127595151426) (lf 178127595151426)) (node (lf 1621353597059760168) (lf 14966390792) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260741) (lf 846777890384609336) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944579064422562) (lf 8264825971336519286800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 1008906378532012076) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549875) (lf 1044956066809110620) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512728584) (lf 112161126055964) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12685090997) (lf 837753097467297816) (lf 12685090997) (lf 12685090997)) (node (lf 138003542139083) (lf 981894682009878580) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 101166210285606) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330573028832560988168) (lf 878301994572759086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064504365) (lf 963856087935975452) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 119860459274330) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 115462009143366) (lf 3424537) (lf 3424537))) (node (node (lf 1826977) (lf 13423370304) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 981883680853491752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 12819333180) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 882808886426894396) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p35689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1062274c55b09d1139e2ad84e689cb156c272431d877a0c72190c3bd06410b8e12182e285bb090c16e42e184860b82142c2410509106e1eb841a882f0f5c20b441387ae104a20ac3d7082911561ec845488af0f6422b44e18ab61382271c55b09c545ae31490528a231564288450d8ab21432285c5590a15143e2ac850ea08f0f6482345718aae15c22b7c5570add15d62ab8574a2cb0f5c8b5513f8686459288dc2412235168e2d1913ea12f156c84b50b3848642ca84dc3bd2135421e11f9086a2f305f48bbc8330eff21ac3bf51758ac23d2a12bc5d504ad1e3e3c781f48f5f1ebc436885f0cf11e5e4358796902720e440947b590d61ed28b9c67922e30f9c8b7c7e110cd45b6029916921ad45ae02d85d5083545a607680e90059459e2ca802121ad45961de86a302be0c828b1c54f0e8e15a22b9c5390ae544ae8aa864e9a37346c8958aeb06623022895c33b2255458636a85350e09346e5988d1b0666306a8afc21b06f645760ca81bca2b706b40708212a2b3087441d81bd0f171f5c3c55145845245128abc6d706d915b62a7856ca2ab189c31285a4a2a70ef40af831ca2a300e4041514f8552192c15a514da1f21f628a5c71f0e4e1c028a4c55b20aa44cc35484e6a28f1d2c85e91310b4945162a787470ad24324828514387b218242d25141807a422a89fc595004209621b7c3bb06dd44f61198572a27700640108082a2730074041513785c600b413a81ab06e144d63908706a267013c12c51318ba6173c39c42c7847a0b1a897c6d706dd44b62fc823b0512429285ec74b217944ae594832f166144a64238767905a1d9a893c2310321449649b88d10676281a891c23f0b960952890c0db053d447611683a30a9244721b8c3bb06e1447e1dd86d706e144760d181e2a23718240558282a23316b42ef51178c6618bc2d244f1899213c22bbc7530aed445655d8bb1016e327a3abc28b0ead0f962d683e4a22741cc3b551118e4e1c743624db99b72370428a8dbca21f0584272510d8776196c32f837287c700d41f147578b6217e41e6823b012600d43ab47e1905a1f82885c1f704020642884c64d0c961ce282ac5d520a9441e31083b901b60a7242ac87310ea21521e3c73f076608a41c983c6a20b1d041e251038a9e1d0c247856aa2030f341f1c5b107c5185e2d786e90c2d43fe36887490e7143f635986bb0e7143ee15780a501e2115287cc86d0f5d43de65986111b7d43d611890f381ce043a878cf4504ba3c0a813cf770b5e3de2812d027204a16cc81950278b5e16c481350ef825612ba186c3b7061943b601983e300d643ae3b287daa18b0ecc86250e980660f8a12bc23f00b60aa412b50e786224152872c0a108a5438e2ad905f005a067c10950e18f961e8e43e87a2a1bf07f4107810ea1bb20c486dc8750f0d43663a1854f0c3e11dc323885390a61fd2368c6d30da2169206bc6010c6d034e069801301ad435e11f8256a1ab028422a5055847e4152869c1ef01f943460cb84fca19f188432344838aba03c424150cd8142115a865c54f045243142b590c98fa620de41c8836a18f0edc19790c584520f220f9c3b7048e188414f81f3061d430e01e811b00594306367819b06a542fe1dd86df217b189439c50bb8aae14ec2b950b98ab20eec3708738a16f01041fa50b58d121c12859c66902560b7a852c585214a185a68ec33b06663472858c5c300921002857c0a70b2e16542c88285034e00b23b2c86f0ec942b607982b68d8f1b5c39c46c38d8e1c7c36150ab8e961c02854c6d50e01429e373861687bf0f341ef50a5909221b441e50a38bee18521f3c3cd07cd42862fc828b0c29427e06681c503a2084a84ec3e30c2e21363ee879b90d22132083c1d7020e03323b0c76110ca19ea3abc2710f361d5c3ec83e6a1371ab40b58320a133062c0c28212a12f1ab40b584e4a12b08740fa85690f1a21f4417509383ea208c43a878ea1231abc35a8738a11f00fc1fa508d8daa1432845c09f019902361208e8a81170234008808aa113155c2bb508187b24202843c5cb062e015c12c5085a10606340a650838236084c0c3814ca10318240558454a0f71b7c1b64007800e001483d507f813e0a84140507d829a008c08d810b0199046e08e811b042541de2ef8795a0ee1e52241c63509053c9e1448f268e173c7c1448f5c8e131c2438e870aa0db0164016504b84860bf482540098012000c836507b8caa0b1a83cc55d090541a6834879a90a721f442947ed90da1fb23f2c7570fc941de4368840a0eb17e42fb8f1ea0e721b43cd50718fce1fba421c7bb0679203e3b0880e8eb71d6c421506f8bbe15fc33947e78eb61f9a836c5f7087141ae3f6906990da2122833c86d0f2941962e085dea0c70024002849ea0c320d43bac8590ee9417e0b28169005941760b381630059416e2ac80e701c600b4255850d0a16181422a505982ba056c01650578daa0694286505580b60962829c559087a120a828c3b3078d413e17a811f05bd413605b80f6a097047c32f82dea09307e410081e2a08f06840d28456a08b08fc010859504b541060fd820303c540fe81e9041207d410e7a58f5f05ce3ce2820d0411ed140f681e82ed05ce3d02820c2e91e6140fe7a1903d9eae0bac797503b9b02123c55d503980a6015c10943e1879a0f8281bc2290789) (ReplayFast.packedGroup 6 0x68c88f52498c4611d2923c6db06de49163318738a487188c14e52418fa620dc2b6523f8dbe0dc291ec6d50a4e1c1a91dc74d0ae548e606d862121d948de0ca837b037d47861ca91e0a46b146c39f856aa19f20d44158775105e1e8c06d8621219e215c13080fea4270e549095233832a1b341aa52318ea615d2917c741245548b61f48462a4574144914c6f3244f20a43e65225827204b4016522387d210ba910d16b087a03bc075850b095600b28c8c74d23211db63ad876ca43f1b548e7c1a5239d469e11491a6a327464c32251778ada45dc0c0521d886211d2902c7452409486e3a6853d232d4866830856c8ee31e8c3b85217878a1e040c05215a0ba0c8a8d5c51b2355484e10d851b241948463708510a357087424780b7220646ac41a81ef0eea03f2907c4a30a21135e34d815909ad483624791a6a417057c190520981b6481e82891b501f948168de9203a33219123c5c78b10f148060cd86cf06a947fe3428700a3fb0fa421351fb833613f28fcc545236d47de1f48466a3eb057c19151f38b9647b28f8c3e923df10f423151ed809e435a8f5c28106e5456e8ad856aa1a7434c0df51e983ca0d528cac7532329479e315864ea3cb172c86b51e382a606028f0c74120a1477e0d2850ea3bb175420c51db8a7e47661178570a3af080c08751d5832e146436584fca3a7144c2b851d1845e14ec2b851cf887a143a8e6c08121e9472e29e856ea35708748d551c9887a120a8e3c235238b14dc2ba51c3887a47060d786e10a1d46fe20184808c93100c242872f09cd190e324870f0c8546f610d91bb8e8a41428dcc235211146de1f4846ca36b1ddc3e951918a8246428d9d051052b0a548d8c7a10fa146be3a39050a35b1a4c38051aba20646a686e81bea34f1d1c82891a5a19215aa8d1c77501fd4686073916aa33f20ac323519d832a06fa8cdc0a101a946663ea885ca32f08d42ba5195846a15ca8c9d1890ad9464611785748f031e043e9518f83c215d28c6d105010d462e2b59189906e216a8c3c623053d46162e59132a30703fc3bcc7790c8d460640787de801f2074007517f8d9613ea8b9c639057945b61048190a2b71bcc8a4c8291061451e8819137a0c203fa890c23321114416025804d042543ee0a38135005943b607e86450ef31de442e50e98c52121286cc037019a006c04150d18c223d52865c5b322e5431e314864ea17b100c27350b581ba03fa853c73f0a3615a284fc7bf06a54276095866905c1425611f9146a0ff090c89b505b81c2416a83ec03d20f941be01e909ea09b153c84a5037879a427243fc5ab20dd21f61e690ec90f70f6487d4875847e45b2439c23f229121be2d790a690db0ecc865486b89124362434c219209915ce2ab857290cb15648ad43e580660f9242cc6d32179215e1dc912090a30ecc882483f879a43a241ec55121a120e63a390c6820f00dc083482d8e9242d2412c24120fd0f261d983c8853b0ee414e4271847609c2139c23b04e509be11d826e8ad7153c2b543fb879e0fea200c3cf08010c3e1db830e849b08e4126424b8472092a124c23904910a7e1dc829e88730f4421c42cb847a0b2a164c23d05910b1611e82c48faf0ecc81b43c587660f121e1c3b307850f061d983c0893f0f4c24f43fd879e0ff21ffc3cf07fd12761e9849c89fb154427e44758aaa11d23bdc7d70ef51f563eb87d48f5b1f5c3d647798fae1de20fac83903e91e2641c87888ff320e43fc47c9907220923bbc8390eed1e0641c87808edf1f243b747698f921da240fc82d103d201641688049057216442b47f790b21fda3d4c8590f511e8642c87a08f3321643cc47b190d61ec2408c86b1021046643a8118905321d4439482390ea208a3e0c8750f811e7e43a879e8f0f21f43c3475f90fa1d7a410c87d10411fd643e87f48f7f21f43df47b390fa1eca40ec85110c92066428882a9013214440e419d90d20672400c86910511ffe43488008fe321a43f8479390de20623c8c86f0ffd161643685848eab21b43aa478d90da202238dc87f0e351e1e43d871a8b0b20f42c24783907e16120fac79103e91dee3c981f48ebf1e340fa419d8f06067208cc77b0231003e3af800e8ebb1d7400747598eb2003a3aac755001d0ed610e854f0ad620c443a878722b90d4e1da835286ab0ed41aa44fb8aa213ea26ac55309a913662a984d889a7154c26944d78aa6135a23bc55508ed10de1e8843688770f4421d443587a210d2250c3d3094115a62a78568a2c708a48b151578776455a846c559211915de2ab8576a27b155c89e51358e5244d2899c23f2265443e2ad910ea28709048a1512f877644ba88ec0c92239439e2ea90e6a207089c881517d8e8e4312872c3d921c943be33490eea19b0f64866517b845e42ea860c3b5218143561ec90d4a1630f3c85850b787aa42da847c3d5211d41ee1dd907aa0af14d482b42af877e0aba243c55d090d09f6120827c85030904140427f848209fa1fac3d507e914262ac850888b30f6422c445387b2114a228c3d908a1413e121904e89031574240447f8aba11fa242c55d09090c7e1de831e86470ef41914325877a0c921b9c3bb06e50db61dd836c86d70eec1b54259847e096212ac23f04a9096e11f825a8507090414142db84860b6a16fc24305bd12be1ed84ae84a708fc129441987ae)) (q (ReplayFast.packedGroup 6 0xc4416f4d4d8d5a4bca66ad18107cd2fce10d925a90c7045c32b84a08f5f4d6438d400d801a0b22173c37d18cd0a161428e031bca0b9c3d788631bfe37ec6fb872d0e4a0ef45f982eb1c5e33541c182c106ee348c260870699ab37fc1758e2f0e5a0eec39281fd040a12ec260850d1c3e15d466a813d1a9a1c1c66f4d4d87760e3c1cd8b9699bf35346a78517174533561de834697e70eec3d78dff050a37dc7018de505ce218c99f8df306960ef466f8def077e33541238bf290c737dc70b8862909f20744274e179bf60c0c71786550b660b946ff933d000a045c70b934922e219ea9a4c6eb096a387a99ec34b0caa0b2487c885f0cf61ba4714514d872a323a3d7c2851c060b9c6fd8de507760bfc99e42e7a70237dc6f282e7229a4d22163c1170f5e0b1a8a6cdef061612ec70b811722990b9e1dd82e505ce4cf46ff5349864e4cbe39287330d81453625d8e170cae0b1c8a683dea64f15fc1634285a64e0a1417e8e2e90c74cfc6f94285a7063794993932f1c5216641428df30bf24d2470b865305ca0be46ff86e9051219ec431879b0c2d4e16833824aa707380c9c0c5b11c514dfe2fc8614a6fb006c068537b87ce213430a5379a302127a9bbc015004603529bac04521d50a161dd83bf050921be2fc886ea65713dc21d4def8e6e1c946f7932aa6e716fc31d85dca6e301b49b7d1290bb94db631c82b4a6d716fc2ee5071a0e210e29b4c65d0b494d9e0ed80d4a1d700cc1f390eb00d94d963f287d907cd4cbe1dd83bd023e0b8a994c655265d2fc69948bf0850b027c1425363812602ea9b0c3bb077e18240558284a6af17e42c24defa6ae37ba9afc01107e94d762ff8438a6b7203c3f553598aaa037c0fa5357877a0efc89153558be21af29a9d25903794d460bb806ea69f014420c534d813217fc21d534b8712320a995c3bf26554d261dd83bd268f04ac33482e2a68b108c9a1c03b07e94d060a483aca67f0eec1df9334a67b076c1d3533b86f6339a99cc3bb074d4cde5c68b8b06fa2e4a99ac09f04f910062df804708014cce2e48418a663195c08b849ea65f207433c532d8caa19e2995c64f05694ca6994832f06662c5a994cae506622fd2993c3bb077a4ab2992c3bd077e013c12953238c421912990c38f10a14c7e1be81590d360b04194830d10a21ecc3e5531d8e8a481e1129206957b4c7455e8d8b091a2b0255ec48f09122af298ecac31b1a122c6cf52458cce491298dc6cd0de54c663a99196a62f0804288524981be492298ac0a50136119a959c22701ba4acc2b65313819208b40f15311808a00cc037930fa1d60f82836c213025241b2986c1af0dc21432985c7490d121b02954c73f25514c2607080e30059067e0d0819f260f01ec03a802c8a7b08cc3a6853ca60b21a4981d1b507914c060ca86cd06a54bfe39f85150ad54bf63a89088a4af089c2459256a5f71a6c0ac830ea4670e741369232a5f3122458342cfa0ba00b41678320a187027c12090c2a5ef12245dd51a9843a065c28b91a90ad143de87b8dbc999b2e046668517170d2e0628a851b17014bd630886f4a5e705ac2745177844645da978c51515c1456e365915aa5df088c0c052ed8446478a63ec15102a631f2094c129024a084a975c4a309c14ba65a8851b15b5352e36686cb1a954b9e110838f0e820cdc1e252e58776068c10952e383460dc2970c1a50886143a96fc54501960fc423652dd8e86184436585150de549d6140862d24e94b6e31a80f109094b668b78672a547056495152d786f209b490052d585ca4ab481f52d186aa4b4482851af845209b41bc86cf033646bc969c35525a31f043e651b1a3620a4a3cec62106f209b4149879d0f421e8c3e8829d03d246ea967d0e10539447e1d1911ea59b08a48d7521f8a62487a965c26d06f20a4c3ce87a10f461f4414e870f20a14b260d1912ea1a708643bb878921a54b1e06e8219091648d4962d06101f949463a1822724a14b0e098814100594b0601b80cca57f128c27252bd8efe05e295bd2b703520b6a126c04504994ade85992b705b94aee3038282a5731b2c3795293a52606f295bc6670a194ad601c8084a56711d43fbc7f710694ac60a981f4a55f0b041a952ad823e0b6a955c16b09cd4aa62b491490de1456e39f915aa54f128c393850ca54b0f6c1ec850aa5471a6c18652a1803a053294fc43d253543b605b90eca53b06a4109529b8e3a1c8494cc50f252f080c83c52958f1606fa949c7890f8d4a461318646a51f00f406643b58a360ed2946c16121794a2e101850ea513128c84b5287806a0f9c942c0bb25071dbc3f152818e261bca93fc75b0fb5494e0649252a08341040f1927f021d48c61179230a4ff00e403b924ca48f0eec923527d80724414016527b831e00e48828082a4f30e4492d52778efe1f3c1e452758c1241e2939c5d1083149c611a8576a4df065c0de526d8ea615ba935c43d0ae215bc0fb871d0a1d49a61f48464a4cf1f240cb86cb03ea133427d5265a0aa10b2931c2352475498611a857089a713ac0a9856d09a62044419453d8a7a15d292fc823106142ee117875321754976117853f2461496e82881bf24b31e243e9525781ba03f292ac54308d9494e38484c308d9494630f80dd21d9493e12782d70059438e06290e2a49b067c0d0802ca497084c18d82aea23f) (q (ReplayFast.packedGroup 6 0x40da9ebc5ab0cf14bd62d793d6a2b714548ad52b389164aca928c73d25e9463e2469250845f08bc8c75209844a48221dac383076921ee1df887aa837049ca0d48d5843a2352a01c5172805512608492c08d8f0eec36353978b824e5aa23c03507cd4dce2d49372a6b30ee49ac51ad8a8646b28d5c39d23554836113920ca8630a2ca184e1784c2385a980c3892601511629b8570a5c314cc97051e18436478291ac21d2469473e29991ce8faf1d1c3eb544381ce43a282bc55920ad5106a20944313f20dec489544386fa0e54479544193be285c1c488f6a87f090c120943d875250ee1d8943983460dcaa1bc5ad107d50d601f845d233550ce61c848b187d50c604985f904dd50be2d983e6a08308b4820542d888203ac24052ab8d5a4aaaa15c5c50b8e1ce29c6c5cb27194d162db9344a85316dc84752318a5e50a23fbc529246111de2b587f708ed50a62519427834a1432a12c60108b1508e2e68416a8430154109541f891e360aa0ec22d01c6084aa0dc207040a506692282e0a82f15740738212a82b08840be48d58a2e15a2469c8d311aa1692290c4f71c821484406c8011019504e16082eea82318b42d2526b8a4a49aaa07c72920f149e610e874724f121b63a3886ca81b0374246861f08ed502e04f8282a8131c843948700a53b1d2435e48658462219498385592539501e11680c921e5501634886c2a807065c9fe5401843a06f29ffc22709164bfa9fec21d037d48de10d9236a7f720ec3ea917ca7f3155c2ac8d99176e146c6ce53f387d202221f2c4c307c94fbe28a8b50a6f30fa46c843e59c3a4fcc2ec84bb1d02381c1fb84251d0237c41e793ef1cbe37e470c83e50992195c08b9378a7ef1e3424f53f589924cc21f2c3e51bbd4fce6f8904b06224fba9f8c4c11c454fbe39885d90e461b129f6c48919411c5e27d87170ebd4fae0ed9140a7d32d9c2448b6aa7cf008c00a80cca7cb0a841b84e818ab61574740539383b64a3a164d0f9047a161416485f527254f8e01b8109010d387e18882df003a387a9f0c03b1cb5378e34483b09bc3156c2ae8de322ca378290cc55b0aba48629efc09f05014f760ed932aa73f156c2ae939ea7b7042404153578ab215740508458a4b71e0c3f083de9bab08ec2d4935690c70cdc3f9c17d0f020f123abcdd517a10f8e71687f3278a389c6fa925b1c460f8c70384b91c321d5c2618e328eaf16a4329886f109e4f5a1f1c3e31c6600d42fc828b012616a481b83e70eae1f643f183490f1a1dbc17e80bd1bf2146443193d98976386292dd3c51bea17e414585a9097e381c01a83e70fba1e6c92d8e14a23349fc88c53d78dce19ca1f1c3cd10de21341f153d5804605329bdc7e30ede4d8a6eacdd50a2e375a565c11f0299012623880488fe71fcc7138acb1c5a4f5470784bf1c0e4dec31d8e14a77717040228261049536ae25f8e06959738b41468e150fe6144c0578e270e6a084439185570ab607fc2ae863b0c9e12fc2338db31b5636f42458d831596043c04093bb09d645146b453d5897e00d470353a3831e020a995c2ff076148662e085bf1d0337c48b28e0a9ceb2f6c735c2290e8e0f24864916289371d5424d85849ccb122c06e8227243203fa3f9c7310fe61c8c35e4e358ab6157471a91651cc9397e01c818f1cb7013c0444e558ab615649d14e51823e0b82720c4f710c50bf632f811f05fa0b823f9c4bb098602bc39185570ab61cc42ac846b1c82397c72c8e551ca2396c27b85f71b5e36dc99584eb0fe62d2c40786c50686218c8258e3a9cbf388c1e683e30fb21fb470785f726563862720c0af08d6389c39185570ab61cc42ac8e6b1d0239f473a8e5f09ee16b401a8daf1b6e0f9c27587d916961e34362834310c6412c72053d38622412a89cc01522714f466c984891b290ffe2c0843a809301242e183fea79f36fc2a38bc4a2f3077c1d847f182a6088c275873f22f215a2001c5f7101a203c3f887df0876000c88053cd8fb20f7a9e5c1e10e051d863b087dea7931f7c1f0486f851621ba9e3c599095d4f162ac855d278702ac3048458a783197c17053bf803603329ddc7350e46155c32793bb169a4ef62448b4ea77715745a453b9903a19ca9dbc8290ddd2d5e91386ee96ab156c2ac90ee95bb2b749db8b550a362d5a9dbc5170a322d6a9dacb0b0a2a2c42921c0df248536d62ad85591b5e14546da53b3843a4ec68c4856aa59f1e4c3ed50c58e8e43146d2c0df0c464b3a563c55b158e156c2ae93b1091636929d8c5570ab636c29d7c4891b494eb68cf83c8a7571d0c24791032313462432353a98e8a0f0a8cfd19f0fa14e9e11487470d9614541c79321274b489c37853a3824212ba9d0c311068d43be1ed90eea73f014420a46f58e7e1bd29cec08105794e6e37081af06e1219e2d9885f10ce43e43f0800707cd48ae3a086cb24554dee2fb85b126f5477602d91dca5ef0e8489752f1a5ee2eca56ecadd25e22b7a9ccc74f0d891b1e3a586c6a72f16b412f85dea3af07dc8eb5395846a4bf29c9c34905054e46024824aa71f172c70f538d8542435a995c09526554e2e2e48416a7130b842cc8282a70f1ca428453838e9e4e0635e93498e5e193a99ec6d50a114bce3048456a4b718ec30a5181812a17dc21c4e2f8b7e011c1ff4e1f8622096270bc5c10499380e2df85de9bef) (ReplayFast.packedGroup 6 0x1d0c8c4519f8e8a467c8de55bf8f46490a69bcd37070a32625cccb9907220dec6424b9996f20de45cc555f832a2fca6b4d55f1ad156f61bd8391190d56ee39091b89a670e146994c8d991a2e141bc8ba0ab73005c01280d4ab6f2ee491b8d40ab6b065c28b94009aab356c6aa8d5cab6711c451055b19222145c53255af8e8a0f22ad6c4891af556ae3a286449aab12246aa51938e86464a149c79f052556a6114959d8e8e15b486492cc973f56745cf83791705569e3a28640ab4b1a2c35f55a38d161b02ad0c43d0901567e3a28641233246ea646c39106f63232acec39106f6322aacdc0c1018e4172a8cd1572a3244baaccc1f90412043aacbc3d707aa109a56fd55f0442086c56f5595ab2a0df41ca8b9eab2b353c1bd8bceab271b2c0cb851909f555d639481a72aea0dcaac8d2bf0a9555ae0d4956aa9631734a58558f840208240569058ab1b14b4380558b891635521c1c38107062ebaac4c2332389561e114856c81f303e42b545278a4e1c02ac2c73f08ed560e207805ca8e7085ca3955818f12060aa7fc72f29fe5042abfc121098955f600b8025019d55ee203805ca3ff1ca439091feaaf30d8c183557785824a4aa96d52d1685523639b87350e5e0c94109948d2aeb1cdc39a8123295d55ce3a283c4aae32eac69b83891aed55be1be8b98aadb173420d556b89561442ab4c65f05bd559e0738480aacb038c02e55638b624dd2ab0c4a709c9557e114821d04462b5aaaecd051a02145467f555b8b9a104aaacc0e302ce0172a70d4eb29c1547e1bb838d071e2e8a6b4cb35042e2eaa0e1c38d2a3e49640e14d619ad2359c2448d608d271a4ca0455578b6243aaaaac21b071a547c92c81b8aaa727fc47d838d1351554604e809b042550cea198a92aa9f00fc066554d824e0d6416d554b80aa105aaa4c6030501551e16092a2aa8b029c109412f825e00b2aa1c1c501a955061ce81c0a5ef0b3497b8201064154fe1ed83d5098954f6008801b01a954ee0b594e9064954e61018372aa6f14ac28455358a764c622a0c541263154ce00d8416aa63053c1924d0b8a2a342a826c517032e4132a97c04d02d954b62448b3ca9eb14bca7a552b92c2257c2d25529a23e2f62a93c24725f554961bb8bd8aa471c843979354aa4317142f9551f84360e341e2551d844e122c2b65515874e1c1a5bacb7516e60dec632550d8e6e1ca439a872f22aa425412082432a192dd61c6837716e91a163429514aa370c8418f816721ad54660d58280aa2b1ca43909514aa2f20cc2b455158a861c02a89c7290e5e0b64a86d50d0649544625284e4aa1f0804846550d84020dcaa85c40309c15426254843d0a11541e01e814caa0b0b341b75503847e090c18f55018c064f7a949d3010712065494954ff88065372a08c631282153f616a836ea9f72e141ca8cd2a9f3006401380d48fe70cdc3f954f787362ddaa7ac4a9284d53ce0d783ac8fe708841c687f2a9e30bfc38154ef894a53b627284e102d2105aa75c3db07ae1382a74c24307b619a42d248b5916622d42d2497392e225cc2d254e785a20c82a72c15f0686449aa71c7210e5e1a0c1a086c0a9c3417c27354df894a443aa6ec4a509c1536e2529096a9b308cc2bb5321866a4c82542c21d1509535e05182808f171b2c0cb86f10f1606f2a6ac54508d9534e3da830ca9a31cfc8bb54cf872a2e0aa66c2cd2135532e0b58324a867157ca1944d582b21352a64c7210e5e1af28acd1590ad52a9e2478489154d1bd641486f4a98f014424054c583ee1432a0bc22d282d51a628d839528d152ce24482232965530e29b856ea9830b3497b476584020c923acc7650eb152fe10e919d870a4672a5ec38b248146963a391a50fad52ee3a1856ca97305440be54b78f6a0c3aa33c04728ce4daaa5ac11b02d952ce3a1863f0ad91a5e1f586970b7552c62018636a42f1d0490b54af824e084aa56c51308c541860b5832281f3418407c53918b864e42a55c21b29530e54428482390461f320f3c48917cd07060cb92952571060e0e081e5038505fe0c181e702fd437628d923521ba070a1dac73f0769529e93f83dea94b15142354a95953a2a54a51c4891535528602b8258981b2bd461383311819527e263816ca42f088490b549d88c20352a3dc09d28f5526e84e8324a933013427454978c223612a4acd9f292713ac6ca5491835e0dcaa47c05b21ad51e602b94788f2b184462145dd8b824eec3ca85dc875f06bc0d283aea91b0d64170548b8a56128c262548989661382a43c01300360222a42c04f009a0c92a41c011277d52063e787b105e151fe19b8bdaa8fb4154213547b83960332a32c03d28c951e618b8258a48308a49205477813a072c06a53638f9e1ed497d5113a862444c9b1547586ba0a0aa39c17d03da06e2a38c11f05bd51be0f080d2a8db046c0a6546b8a86151c0695469a2c643243eb52418e8e49043eb5467a25201b2a32c1db029a008c0665463825212baa30cbe715c613ac5f1545f884201449c5545d891632f2a2dc45f21a9516664c8489192918fe41a882b0c7d323ea2c838f06ee323aa2ccc8307063272a2bc09f01a1515632a90caa8a7014420b545198ba0e4c613544f98520e745b0544d97d62d741ca8bdaa897006c140505b8406416a982c2252609493e121924ea4a7152492950378b62)))) (q (q (ReplayFast.packedGroup 6 0x1e3424e8e2b2d96169c01c808302de0f7c3ef88191012154c2a784ef2d8a39e425a8e6cad9703cc2d396c98aaa153c24996c78cb60f7a24ec6530aa2154c24e480d8aa2154c32996c5101a1272b62c5510a9e1b9c28e56c38f1a205ab60c09b014241e221ac5550aa217dc21a56bf812a10dab5ec12100595aee350910e8333360c6bd8d810ea6431a04bd073012e09c40cc8754ad7301d489356b7806201b2b5ac7430ad5492606f9248a34b08a48d256b3957636042458d7aad6319fc3439410ad5f0ef43518738a5e702ac97956a980b65aa2119c2330ae15ab61d28708ad5717ac2f285a4a073005c01280d084b740e412d56a98baa105ab53c6a909cd4aee1af92baad4b491416e46618cca198439c56a38b960962b50cb3b157601a4615465b8ffe1f7232cc65b0cb21ce2b4fc219073a02dc0df55098db25422b4ec6d706e55a6e112969987264142876c21921d95a5e09a814722d1461e06f9186ad2b0e54ada5693a1b61f341e056918d3e1a742d2568f8e261bba3c0c33b0f01191630f848d0c890c36112830ca307089406e87450c3e12348c1568d868647d2b45c5390add5a2635086bcad0f1d2434485f12a46193ab42c6a12d07100c85e968184121212b3fc5f127314c0e1128069061b4c0c07f42c385860c323c0c06925de1e048be567b8f0256bab3ac5e92ce915b63a1856caceb17bc36853cb8e921c02823c40325b515b6113848f0ad92166a21967b10b201449e590470a9211b401d813d0111411e073944310b20144b3d83d70c5241e42ae874b2cea411ab3ec02508ad411e01c80892132067c2ce9046aceb1cb4344870103be1c0a9e5c10910b3039c3149079045a043ca0393cb0aba18a442c874b2ce94f2e393874b0c9e1abc9e58700acf718a4b3cc74b2cef17c432748598e96216439c86d5219959d639681dd03b61c1a039c67f253901c635084e6800301cc0008070ace70e7c97156718ea215bab37c4132ab659b62e88738a0af415c36a84bb0e0159ae09c812d077e45a410981a1244959a611f82ae882b015420a5667844a4142b24d3a520a1492631192492c920a7ab32d30301f9598e1ec83d508c55986b2b847eacbf31a4648838f19555976b2e8ce907263412b2ec38b0732357a4b0c95f12c200b2b2dc08700960144242565985123d92b2bc41900aa41e2173cc6505ce31d2b2ac051010d594e10c839d016e0702b28c38f0e824e94973564f8c0a1142b26c6890a8e1c22b25c7290e3a193aa4dc5e70bda1b42968c16b2556425ca47949aa3771a5438443558d124a7214ec5eb0bca1b420f2c37904da1d1431081e5053a07a40f792d083cb1e943d187c10f960d540f291baac931fe43d54da59b4a4b321f2c3e51c4d565611992fca4071d1490183c2a7671d0c9d94b5f86fa2d7a608cb6118520e246084bd186fa2f42ab8d5952ae135e63a1873f1af1591e62d851916d5219682c8864aa231a94a8854e78d4e539aa6ec6a529b915ce1198572ac8b00cca1754f58db253d2a6fc6a529bd41863569060a91f1754a4752e18dba4b82964c3a32591126e1e9849aa0db0f5c83652678aa2499a925c3bf249548869529220a9330144a4c56438c6a18a415a56418676324aae0d5c1297558fe6cf8d9b0a2e2eeab1ec613109b21341ef537ba6f60f9ab1dc1a5262558e622880acac6f005400e8088ac6b587c7b356338b8a16dc2f95631abf23e82b17c5a5116a25cc275896aa337117c8cd562d9d960a2c78d562b995a32cc2448cb4ac53099cb13c7970f9d587eb10961eac4b180422855bd992656f45bd562385163ca2b10c28d05123b0ab0fd5ff1d91587631d8f64aa7754ec84b561b802e007c0445619891228bab0bc051284518de2e28636ac2b100c9555613830258463c083c0ac1f013caef560d84021432400c51d10021f720f3c1e717d1582eafa8c40abf757ec7d75605ac0a3d52b04d5c92bc93ece7d98e9e8b9f173c12a55f3abe656ba6b1cb3309d6358a8c5c7432316191231fc7430c7e15aab03c655006a432ab02cf1705163b1aafed60327db32a49f68ca6ab9357dcafe95c8ac0732444368ca6ac03324c1978c7a98172bb460e8331181557167aa96011d4553c6a7895c4ac03097478855ff85160a3478c55fd851657aaa78c7290e421a2ca7855f7abee3a12afdcf2505163b52afcced105163c82afbc28b1d15079e0f38be0abeb30fc2448c38abcb57947514d37985a30cc2448c34973f2e7c69b55f3a332569aaf8c231021d57be60d8bdd07222d8aad5d5ab237554b6a968b44ab5b56b46c155aba33256aa9aec09926b957b66468c9aabd73b641308ec09f673ecc1308f0c987730ec2758aecabd322bc49c84eb1285579e7c982611e0d579678882611f71578e02280471e09515601994549e1f3c3c7508e8904be3a3a787d5e304c6097478755e39dfe09847a955e18b6216b47dc55df8b9e435aaeec5cf0552435aaedc0332195576632990caabaf3a447b282611e01425639b87290e6a1cbc8b39094aabf0decaaf53b18e864ec2aeac86d1b3d574eae78f4aaba3354c19d8b3aab9f3a6412e8f08ab9b18b48669566ab97571c74c55c99e52098477d55c79f3e098478455c58e421cbcad140d788f2035aae1d059032135a62d890269a6f34dc5d54b9997322e9464883851a612b7e56f8d68ab83) (ReplayFast.packedGroup 6 0x3972107c49d101610f4277820308fa4a9c10744ef887a1274405880d0e5213bc242480d887a1274405854f09461434100880d090a100c6c0449d893a202c2a785530aa2372c0cc8a57087a397425b846294af202c2a9854f1b611276405854f0aa6154424e8dca901715bc40585231cfd202e2b7908903f207ec32485231cf51ffe0d786e106dd1f9e43c87d520a1070e19b81c28b7b17249a745718d4242f223dc5b50c9d083e10782090a9a1ce423d84ef880636ba23dc4e90a0611fa206c631081a12121fdc7210e3e5a0a0ccc1990ea20fea21ac5230ae10fee0cc84350a4615ba0ccc3fb0ffe11ec21a85530a9e06642de840309dd16f60cc84350ffe0fec2a78553094a13be24e84c483330fec3ff847b086a06642a685530a9e0f6c27784270946295c25584a9282211fc242844b0a0a07ec107927c89df0f6c3ff847b086a06642a9854f0806101452b8e53095250442d2844920f2080c287849d8a5636c21fdc7ff08f610d40cc85530a9e0f541fd849d0806101c52b84ab09520fb40169411089603ac83c449d87aa154c2a784a314ae12ac25483ed096250447318485089638121fdc5530a9e1ffc23d819909de10d471883fb093a107425283e91b6112761ea85530a9e10b42018407080a295c72984bf00823974286844b1a250fee2aa8553083e108c96d8e691ce2127440587e707f642c42de91ed1c6d3526201928d0e5e11fa3ffc47b086a06642aa85530a9e370c5268a4f0ffe352425183ed252e102472984bf0a1135263ff85550a9e293c52685531b8611ec21a819909460fb494b840b0812394c25f850d0152344e0d4802c8fff4b3c2a9854f0aaa370c23d8435033210bc21385c90816153c2aa8a4d149e394c2a98dc303d64a2425184c5246234b4289852d179637243ff8e570a2255ac6a481ad005a4a4c0a582c11a251ffe2aa854f0a5a37245268a4f1ca6154c6e19231179614ac28992891a5a128c0f590810a021ffc22a8599281e00540a58d1305be0dccabb8d48a81f15542a78a4f149a154c6e1905f26f31a8427247ff8a9e15545268a4f1ca6154c6e192311796128c0f580130046113c2d287ff29be19ac0a682bf05aa4a4c6a452cf8aaa153c2a98dc308f610d40cc92cf0946131498bc52b1b514b3e2aa854f149e29342a98dc3083e00ec94bc4a329ba4bac27187270d52080482f85a5089e144223dc5550a9e11ec6c54817888654da23dc43508f6128c40b528b8c52548223dc5530a9e11ec6c9522984020824a07851088f710d4252847b0e5e1ca423c931709c911ee23d8435041241e421e8daf8a9e360223dc4a5081a0f5c21a81990a9e139439386a508f641e42248a2b0b4911ee101847b0a21129627184e104121cbc24244358a9e15446d78a610aaa37142a98dcb14c612940cc9229086a53fcb4084e2a45336bc2a8854f1b31484611690f29b5f154c2a89211094a36bc29b9379098936be2a985511b5d48462aa855124224a5c9458da6878b48a41e2528ba4224a5c25284e10aa24a2a94bc4a509ca07e4a225211894a1c7c84481f909c615bc2a8853724224a2e2018d7ea42315542a88da69cf349641e24e73acfa1692252c4a51ce61d4473c4e7f8aa6154429b8dae9cf315442a994c31b5d289e3a6968a894b15542528e73144e100c2a88da71cdb1d44a614a27a5fa15542a881f903f6139c38f872f298612146d344a59ce6066473f8e790a6e15bc2b8871f0e4207e41ed85550aa2154c6c88d89144e12942739079081a39b273fc1fb0ae239ee29b8e798aa235fa739c5510a9e36642a7855114c215546e285531b960f6c0cc843529fe39be24282091b6e5a9c85e872f0d4a11fc736c43f0b49398e23f84810e524a2a72ec5090a161ca494b4e57835e4842729c6d90dba1692710c62920f138360738484902f154c2a78d92901b1cbc23c84e88fff171c35285a48fdf0a84a4744ef9c6213bc706863b0aaa154c2a78e210fde12fc40b880d1cda12443ff84ec8fdf154c2a78e571ca61fbc2764e2189de18ec2aa854f2d9238c42778e0d1cae388471892cf09dd38862588e789c1b16acb5f4e0581de00b240dc5550aa6153cb388dc28fff1ffc40d48179cf239bc70287efad8612723f4c7ff0fd113be73d8e310aa6153c27684ef102e1e3424e84b91ce513be72e8e310b56398a21ac5550aa2154c2a78dcb080637120ccc4ef1c6239fc0cc8e2b097e10d4710451f8f221fba21ac63b0aaa15442a786e709221ff440187ed103210d428f81b3286a3832b64c4911006202470256c58e9e193a6f3c74f2d113776028841f011106662db85550a9e38ac6f3863b09221ff440187ed1032377470683eb0332116cb628e20833315542a78198ad8f00ec20f96549d0711ecaa54e7f89de16dc7188e8307de5b1c73f880d097239c2b63c5510a9e0fac6c085231afd38162a9854f09d913be2778e04a59f15542a7863b0922200c40c96c49cc74b3c73156bfad8e15542a7863b09214f3640787df07bd4b3e2a9854f07be4b3c2764e638aaa153c1ef87db0f22124431d8e7a9bbb15542a896be89df13bc7318ddc9ccf07749474ddd8b4e20fc6ee4e638fb61e442d385550a9e5b2424880f322e513be7188e2b0b4e15542a984ef008601441ef87d90fbe1f943c6881907fa1274b628e63096a399a277c5a7279a)) (q (ReplayFast.packedGroup 6 0x2864b648a150e7a23e40158021004e0f5400c83d907b6395c50681970a3238244ae8611257221dc3c48467015e4ff40e08a11042e565446356cfa94a5b7c50c88f9073a2572b64c2b12d915b36b6696cf12295b86244918aadbf280c1ea83d90a86118aa52d4a52d915b762a28a02a94b280c1ea83d901925292b6dc0c914055b661ea83d908d6280ab6bc4eb29d629228bbc4eb22ed5b561ec83db13ca395c514531b8c224c6ab69d13b2b2d5b3eb678a72ada300ac1ea801907b61314348814cad9f145c53548ad89d622b2b66d6cd0a32146c53156cd921e145448556c994060f641ea96c908c55b2eb408a0cad93151401383d500320f640668466ad7f0f5c1ed816109c553ae35094eaad7b1d342b956a78d1254fab47c63507ae0f640788486ad17063c3614fb59ec63c9e7938fb4ad0718a423f5681834a4a92b3ec2cd1a2559ae2f88de6aa3f59ac61f4383872a0e0a99dc3832a3e4ceaa66c3412999196e32d8494acd72d94a348c42acd312246165649843a145c8ac56178a621162432c07b10c957860548458aaef1744350934ea95318a4b0b4c07866e0cb460346f58a3652a41ca86f50f994da61eb840926d24de2a9dc6ad2a7536c6351930a9aa31d243624bd1890636c25d0cbd117420e546a84bd186f62f42ab5c1dd23b15176556945d199d312e625848b18b15586967812b8256425aaa2c16526f154de3509560a9fb1cbc39086c4a9bf57847bb85a91ee9536e33f86870b49532e115966aa96b0efc07480a9042552be0ed9506a897106c2c88458a8930bfc0a651cb8d460c923b5c3d70812536c2d2427181ce038422a426f8e9a472a006c34b001a09c205dc035012602ec3b5876f20e61f8c137857b07cd51169ca95950105503e314956ca7af1a8436253bd81ce38829a8c82103de13ea99bc4352d11215642a8640a62f057ca5052d397ba2a8c0348b02a59f1ab4a655119a23250da95ec4031c194a9e02292a69b6336c48b252a784ba4d4294dc60509fe115a94bc5eb2d211e3e05586090501046608c878ea52b4af43e7528d8d465a328dad1b501f54a160ca8389037d4a0e28c81c0a43b18a42078484a4071a243804383a66e547c1c18b96a3131f4c3fc848d0c3e037490e80dd091a1f4c3bb80fd015e11a28b7d24505c506a60d484ab0a15432615390d6a17b039c32484032b32109c22e9566820300e4b5e40fb81f607a40804e7f876e05443bd4e7b969a39c69de8b489cdf1d040cb851917e539a62b5925f09f939761bd91bd032a4b4a71bc6db29f9094e12a82530b22512a3dbc27d014655123b8c24701b6188442b877101fd1e663cc87b69c631a8c3624e2b8c421d0c2b6848f231138962c8859905c2546a704ca03140200b2467c8cf119a00b20bfc17f1c0b088493b4dd9a96a084a6e5d28301713726308922a9b8f0abc15a4dc5a2660aba6e1c2412cd136c684b90549b5f4aaca4790609b4f0efc3a9862b0e7134b61de8163295e344e3518320979758b47bb4b5387760ef417a82da94ff08841128a7e94af0f7c8b793d6903708ec0498754901b156c2ae841d03d5202e2e583e90be51c562468cba8e2339542624555891e31222a6c4c91b0d14a6942883e89df132420044a58e821844b47920288fb15b486495ae88f71a8427044358d1a1a042d2420f89da13cc0a984d883d7172420941998332083c2aa855103d610d429b8da6886b59c40cc41eb833207ac2518199041e148c40d43fd8a5247620f5c43503ee148c286871d0add066610781990aaa154c2a78dc303d611ec23e840b081212942aa85510a9e37145278a4d1ca6154c6e184ef16a61a041fe44ef8946293c52684ef035a4b0a1fec54f0aaa293452785a50aa6370c2a88dc50946425c6968e5307fa128c2a686a10d724afc6ec82012122180428844ef89821432252c1eb041e15542a8854f1b8a293c52685531b8611ec23e84091ca6102c0cc84a3094a12f41f6850d095b06b468944a58aa6153c2aa820f1b8611f42a88dc508f6102c5278a4d085e12940d681a9007200b2252c5530a9e15541078dc308fa15446e284a303d6293c526847b0812394c98b850c88f7083c2aa854f0aa6370c35085550a9e154c6e1855125d637121fec333189107c6251850a83d738ac0cc85b503d618ec71241eb83e2083c2aa85510a9e37140cc85b903d636a4222846d08fa293c52685531b86371c24887fd0fca1294065847b284e12b4016804308160ff4704447b8e3a1ca423d44a58a9e15542da85b91b5211b4a24842e83d7066410785550aa2153c6e2866d0e2a07ac38885131b5214cc2988bcb1b9235bc1ca964883e306642dc820f0aaa15442a78dc50cda1c540f881eb0e2236a423184670a66144c29880af17963724252839d1975129694a86f088fb083c2aa854f1b15083e107880b07f61294277854f08fa10f46c0447d894a083c40583fb0a9e13bc23e929a901713bc107865d0aa6153c2528db08cbb14ac94f44ef841e13bc2a885530a9e1d446e544ef894a083c39085510a9e5a146cc44a58ea2083a24ec53724c111f62958d80841f0664260849d101615442a7820f08fa12740cc84ef0cba1292277c80b041e15442a78d990aa2202c2a7820f14c6298424e84ef282239ba277c1990aa2153c2dc85b5084a366223ec4031b31083e24e820f0946) (q (ReplayFast.packedGroup 6 0x382452d47178a42065c4df84fb0a2613ac38b89af13a62344510896911463bbe040959692d31d1c174896893a75a3c44c888f241a38244ce49af871a26bcb4788b9028625f238bc4eb13a61c5c1c689af1dde039c440814311213bbe1eb83d9090126be4688143135d1c5e275851307aa0f5c1ec871701b212044688a211f56228a506c3d707b63bbc2648ef28e2f1d1c1d9821d032e4144266c55107ae0f6c3e987cb03ea1c5c266900693a713ac10e851301b6274c5068a531f4a48347048a76941b0ecc10e81970aa2144c2a18a0d0ebe20bc8818a451c1228da506c4cd099e2832802d3532ccd274e1d9926713a526fe50489be9f5702042134fa5872a0e3446f8e41828626ea4e9c7d323c126fea75851312da29022b9c59f0b1a166c2ca857293670f5c1ec83db200a1324807496d832e0f541eb821d12da26cc50e84fb02861d1c4d5838d22b2122c2138081114126ce0158021004e0064467496d89d628e23dcc39112d9168e29b853b120515ce1c889728a43148417285732d7e168a2b9c52105ca00ac00c89b303be05341a182e50032077c015814d09f60c9c1ba85130ae6241c10d969307b20f6c8af8f3d13da395c52a457389f60dd428983d907b615cc95188f104360f043e9878922be3cf44df8e5713a515ce27d83750a261ee43d987890f961f5c2b98e411e7a24547c7c741078515ce1ba85130dfa15cc296890f14c63cf610d926e9c830dd427d8e4114aa29ac4e992a30f661f2c3eb94ab14c614ec4854f3b8d961d0437848d791ae13ac5314e4187b20f6c72b852f0755280e2cf858d0b3616544698a5514be1b2cb2849b38a420b942cf802b03be26cc16f8db1076126ce50189528b4700ac00c85a292a70f541ec84671471148628984c103be254c4d982f91e82077c289895313660be41ea8f330b66148432986792196217c00293f69c5714dc51c49b3805600640a696bf1361254e1ba859f005600641ec83db14060be456588ed05c2395c4d98e2b032e154c4d495970102224410c8953037a1e1438b875f099a2832715c3b3077207044be4a0d87ae0f6c7bf47179042154c26484cf0e2d280e1eb852109923cd2290c3db1e750ba605b8bf28593144c4818a3d148e086c0cb935323c10b1e103873880070ba400182c705923d3c178830329d61a244d8818f13765b4445e968123a226cc50189b6859354fc163c003047a0bc401383cb07aa16541eb83d907b613042908f731f1e3e947c08fb1022e16cc16386790612217c8998f0b0b86161416485ff1e49148632b86552069000e44583d907b63e3c7d280031ec20e5c1cc82eb0a423ec42608faa80070ba47a782e505e200ac00c8003031e168e0ef814c80070f6c7d283d91f1e0f540018f7285d30f541ec83db05d23dcc7c78fa51f621304001cfab141a39040018fae85d30f541748e2b0b460c2479e82c71ee53cf61ed8fa4858f16cc32a82c69c570ba432a83d507b63dcc2d98f0b06160b1c7d24a198d460c7a50ac1a306d525de158916692a703744a989af2d1e25f21c1c383267525861ca84fa92a7036c06f8891113226ba445c59f0b1a166c2ca83d707b225842ec8f8f1f023e6c23889692d1e2264704847f0902254c44589770e4207ec715908912e52586013802b004200644b083d507ae1092506c3d907b63e3c27b8fa494130f541ec846685e30bc4acb8a0d138e168c74e8a150b1a565c2ca85f31d3a24c45048345119601a444e82b11312091c7854a159f5a24c4508c2611e15283674e82f106822826acb8f4f126216342ca83d707b2098c7c78f811f5a17cc7cd8e092b650bc6acb89a90b3e00ac1ec83db1f1e3e9417889c705be3cf416096d509ee3eac5068a111ec213ec7358a0894233cf417584c11f612836194830b0382411478542f1ab2e3a744d482f109f6281e19a893085e30f6c1ea82f10cda131427d8513140e39ac7b08a09945a077c29c83b085e30f6c7d283d91f1e26a417884fb06ee281c27b96d4940f26a41c78e6b2aa628cc8c88a2c85e33d3c4d484fb05e224c43d88a070f9e227496693a9145a49c45184a0780d20d0c4654a038a2a1fc24ffc5b1107d2786310861f13872634b478a36930b1c9c38e86c092bb1d24ad148f98e4e1c0a44cc3d707b2559a27dc4fb2dbe286229fc22701f913ee44c895d0a7e284427d88f90a261454b6548998a7e28441ea83d9130a22644e1846714052616247848b142a3824503495d89f623e4b6e853f14221cfc0e089852db202bc4e1895d1131270e27d96db11f1269e2f8842492bb036c463c227258a15aa29fc4fb11f2280c29f966289f725740e089850772402c508854f0e7e087428d94eb1412269c50681970d96231c93389ff10b6270c503862309a31c6c26584d1212613ea4e1c3d507ae0f64ab3842508fe22642ec85f10c3228542478646918f53ac50481c1130a0ee4826815302b2231c4e186a322ce5a324aec1c1130a0f5c1ec80db01be257444c49a7a016284450183d507ae0f641ed8e570a56142495287290406121c50389a70d2213124d3c9e10712146c0d986e507ae0f644d383ab076a40242389010a017280c0d987510a6e5624b684e0987ae0f64b41495daace281a0e0d6df294a28640e096cf2d922854b478a0707ae0f644ae83ad0c22402c809847120350706b6796df294a) (ReplayFast.packedGroup 6 0x364013859b07ae0f6406d80dd12fa2644b3e82cd0bf9168e2c180d9064e009c2cd83d707b217ec44788912cfa0b342d185fd8402121c39491ea8bf7226449085a381be24da2c1c3d707b225fc06d80df1126559c4e6457b8d460c8a177c16f05dd15ce39f8568819f0ee406745218eb201ba268c2212b5d133e39f839322c6452495c44cba7f6561a235d5f71d4510ee0a9941486a702e417842ef817208ce89d82f082330e248ae40d18172017c17840cf8c461eba05cd4eb01720f541ed80cf01a20464119890f098a050c1a9866d136e29cc1cd82ef2d9a298c21d878910ee3cec27d443b9e7a13ea177c1190172033c119835314e603444878143136e0e6c1ed83d5098a19b42cf802b07b2395c4f982e1227e275c16093010f861ec4a09832b128d06d619595268233034406780b907aa0f6c08c84c502860d4c471866d11da24540da84fb07b20f6c1149321066a1f3c9d387b112160bbc72b82bf11ea44fc16088f0823304644b084fb071a0d4c72080ce823302e41ea83db02320d4c262866d086e28cc08c80b907b60f54262866d086e145c0cb940121b620c41a9821d07ae10ec4d38a7688775ad488184891156226452944378a2e087439f878a86a702e4b53411986a610ec08c4353817254fa08cc3530d1204621a9c143019d046608c80cf01720f641ed846b1cae4a94284843705fa064c364851b227e26ec4fd89dd0582056434d894f06a60caca6987c288d7087406780b907aa0f645148a6b09964374057846b1479132e1ea83d7084a109c2f8808114ce123c45344378cda0f641ed8e57254a142417e81930d9244fca0087850f121efc43b86f1137627ec95789dc8233034406780b907aa0f641ed8907098a19b40a189b10232296410e868914be146c39f839b0f16295472b89ed05fa4a4c89f82c1139d046605c823281a304f4067c0cf01725b4405c83d507b247442318a40819f02e41ea83db0abe131433680cf09d65b4434486912d02237c45e88d709f64e9c19a88b0819f02e41ed83d5098a19b4b6886890d225a0452f89b114aa145421b40b9a9d6046406880b9099613ac46540b9819e034451680d1017213ec0a180af04521d1c26783c90fa61e2450e85450a5623ecaa994031451133e50389a88997033c0688a2c87f3130436040d187f202e477780270032034401380190a8a03321fcc42b29d6046426784eb11ba033cb6988990996187c244851307aa0f5c1fc84250bb24eca267c0cf085629bc06788db29d6046405c80af0a26167c2c6859b0b2a0fe452082170a8614ac53988d712e61cf430895408997293cb6b88d088570f541eb89a6819f14ec29b80b9004e00649ca80ce87ff0e54737411989f602e40ee811914be02e42a194f88233241c2cd85950b1a167c1ff88d3044202e4057851307aa0f5c1ca8e2b14b2228c5128a49023243721ffd59514b2050c4d880b90a26167c01583ff09960b7c4e7842b06ee0e344f692c9120d132e1a18db087ff2964057851314be077448383ff144910ae2658a2487ff0e5445195971492020496388a485935b0c24f40b994120b2426784c70172144c0158021004e006452084eb119e287426886e50d1214b41ff8a3d085617642f88a4513c24eac450889912da28da215c3d507ae5a2c21544d1857e44fc4e484d1027a152a268c3d907b6395c4f482c1028626aa164ca090a4214e426782c90ae62824a6c8a471dde228452289e10e7a148c51e86cb0af6154c289853b120608640cb926709a115ee06e80db13850b2616485738a6e2872290c3b3077207044c644cfa9d6254a266c4890c3e18fa265c8a31492565c04088a51276122c19791a48943436c3e692cc88e71e24ada443b8e8e13ea08ac7891e7902e6a7581150172241c2a28a38886f280c27d40b9822a02e41ffc3ff0a8a151c52343ff9206150c48a40b9822a14842d183f9017206d408a85a3027a0fe60158021004e00641fc8545148213ac46743f9915a243a05cc573141a00d44d980950a2604f448789030a560f8448587d90fc61b2c27d87ed0ede08a405c91a7245e122c8c043cb80d21dc2164d3952da506d627d838f028623b208ac1b5022a14dc29c84fb072a291a0dac1150a4614e429b84fb03660b2208cc489084a17c452d4115a9d6144c1ec83db099a045452c8a55043a395c29689ed2526297a08ac4cd0a421c5c08a83db02321324769411987ae3b3208ac11502320f641ed81b509923e320dac3d707b23dea08cc119098213241ea83d71ed602541eb803507c21f643ef87ed103a10ec2bd85811f12432c1cd867282330f5c1ed84c11efe02540da821d07b6133c08c839b079600d41f08fa90fb2432c3f683fe87970f541ed8f7082330f541ed8f71012a154c1e583db006a0f843ec87df0fda207421d84370af616042c183f908e619cc3aa8e77023104561eb83db136602542b9803507c21f643ef87ed0f1a207421d84370af616042fd85fd022a401c2389014822b08742a985130992132c2508e47022a06f43c284c10f0e403439f86728ae70f541eb83db0ae51c5e531852b148115ce80084c91ff91336a7585210a260f5c1ec8197137e1c5c52c8a4f2d1e26641dc84fb043615cc7048a6f0e8a414426680d909011c5e4df94eb0a2613ec38b8a490f72228e1eb83d91146559c45248a3a41a))))) (q (q (q (ReplayFast.packedGroup 6 0x221e11f82410c561d4c15781fb2389219e11f87b1abd63a122bbc1190aee0394add8dc28f4f0904b1889628aef227c08c823f04824744abe87a7148618ac15781fb0aed1e9e3d3874514011e9e47f8119094228d4246861f01ba09044b180b721da588498e8a008a7b0cec98144a181e218d46e141199316261c25087b1130614f408c8997228a1bfe28991b6823309bc08c453d823214f413789968a7b14f445b886702321e9c014801709d6264c3509449261514f637f8119094214f44cb899b12a20904b1882b9091247344c746ff823212843d8895113060904a6c9631132e158496687d30f921bfc2a181190e9612842348e2322961c04a0484310d8e1b2436a898123f6265237fc11909421e9c37f91b690cf04642a488668233221c4ca81190a66219e2508866910f04644cf88870a2a476c4cb4887933e260c3a087b1110e41443e987c902321e9c4a8922b0c22266c446889313020e7ca1f87292cee261a449c99f0d96046425091fb086222462a28468911b04643d3871d11030524a1f4119933e221c3d387b112a2260c47583ad0382265428c8119132e22043a98dc9133522064a889830f621d044ca81970a320ba48e3888c823323ac4cf8119130512863d3888b09422204447c1c10759128600b8025111603343d889832436265c2508017004a222c066921b132e23ac05788870f62500c4ca81c1130206540dc488b81920aca443c9830452086c4cb91db11d522064cf8995130602bc3d888811cde23aa440c1db0f4f0acc3d387b104822544b1a80c913151e9e15a87b104822544b1a95b9002e009406680af11d61e9c4cf921b132e090c2ce9519130204247488983043608fc780891f2bae097432683c10fa61e24a5f94030a2622023d3c7b113061d04737899503822604aaf87a70a36265a3d8c95113060de41c9838b1302267c3d8897a91031c1c36a899490ef02bcaaf4867a36e261a3e1c5f1218d1ee639e86110ddd1ece39e931a823347843e98789023107060d781c082330e5428d821d02325a54a008981132a064c0e047b1848609041d091568f5f10f494c47a784360dec82887d30f12457c11a91d28f1718bc1574785800608c409c9225261202fc087477184661b0c35183468edf000c14e91088eb3085c28d92928e2f1a242a396ac85af0b5c1b946f18caa219c33c45fd80061a2439396752539167e1b7836b0c0e4f7a2cdc2290912187c013459580061d3c2f8912a887713ac21d458d85420ad22c1cb230c222c9227dcda1177214646cc44cb891e2a92215c69f0bad0f6e01d808687b31d049d283c287af1d1c18643d5871e2f221a9c0030db61b7cb5542f188be1312177c21d0436086455c41c184860904370837281a3146c37940b981e2039c15940278e8a4eb2010c2212cf65052001c0b905e2000c31c83d507b20084b4781c1057a043408492fd08ce290451b848905dd00869b680028033089c247923880070084215802100320f6c001802707ae271c44e9443056228844c480df0c46091c14f87a70f6a4beca758a24804328c400c88a9000627641ed80d1004e02e4a758eef272a296c46e8a6f0d360564977877d0efe1ecc3e78021061d0066079801908560af2010c247133a20e40e0401980320084079808706a50f6e498842b12950bbe01380b9005508ce3a793548007006417780b90042000c11941818fa20f02001c42b000500ae3a384ca8007000c27d834105de0f5c1ed8d4d004e02e446e8a5b137208840a982f11116017c1c59612800713ec177858311ba0f5c1ed8d4d14b6054c05c82f100be009c0018fd511161a8c2cf802b044206043bf858d0f9e27dc170837912ba214453b458d85de160c46e83d707b6353452d815301720bc402f802700063f5444586a3059a26e4985838b242e29da2c1c0b905e21a8c01080192cfe0222177c6a30172008400c8343251a0bbc178967f12ee021a177c353273a28c2119c08905e1009e05c80210032009ca2282f0804f08cc05c80210032009c04382f0804f10ac05c8027273a0bc2013c027017222c446d888111ba15b424782270e8620d4867882b11725a3c46885830c3e4a42119c0270466163477788b105de23022c6c2331262271c177c32f09f508ce9ca84fb0d46009c19380b90b1a165411988cb126228b489f928d066a08a48b389a92d1e0b3451089e5056228c42f984890b4656741be8a328467009c19388991dde22c411983350be2501445e42338d46009c19380b90b3e16342cd85951162236c46888dd066a1d1c11484890c3e22f4a5d959d106a20ac32385d90b46237c1c988b4804f0d4c0b7802100320224177810907aa0f5c9ca89a70466009c2cd828307ae0bbc1ec956707aa0f6423389651482291451b84892c61168e3a495a48b07037424591372a3908ce27d8331067624a427d833706762494119858309f60cec1108327059a59f40a786a325ee0f6c1d983d91cae02e449f8887129e1d043659395128e413428a88e3073e247418383930cda4aa2119c16f017203cc119458389f60cdc19d83310b065a3c2d180dd126d168e27d83310676168c49445fb8a8620b22d1c16f09f60cc419d83370b065a3c19385a3224a221c15886a325ee253ca02894b0c3e02e42ec9395128e52cc308891c8b4713ec19d83371249160e19385830b46) (ReplayFast.packedGroup 6 0xacc98c851322bd154e07b83b9048608fc123829912ae4b3c946896b1166154c95848c381ee0a5c15a48558e7a215245ec7532985209e4bc824304820dac0d188bd11cd1eb63d68826917b22f41ca895a917b03dc45e88b91183091c48c48bd8eca255a45cc23f1e011d96121823f04820db41b587270ec9215642a92b8916f090478c48a5848258d244dc32f22a62752449c25d1e1522163488de68ef30d042bbc243047e2862250c16100e10a5634486c282331d0c30f877924ad03de08c80f7052a15dc250889b09162212250c4a1056224d424489488aef0a5407b8119048215dc44282b101ca370c48c892d1292186439087290452224c4958379234e56ac28995f90c2224cc064894d29e25452449c1c11126224449e837511c2145c8d345778aee03dc49645778aee046407b88a5052922d607982bc914b226c06e8747048224641bc88b5240d15de07b81190aee0dd4449892a8aef046407b82950aee226c06e8747048608fc12092cd240e1f4c0578837114a18ac49582af0382080c49e969d27fe2532452c2412c6225d244dc4a1126915de3a382270942090c2bb91a7259a226c4f581c11496145c28a89052592294244dc7d110561f4c3fc87770a26187c8c490b5281a191c02f83f70bb210b450d457789420dd444989eb12b209042bb918f05123c822bbc241050e3c8214ac0f70aee250a07bc5770232090c11f8241052a18ac15780d90406082407b889b114a25c45078225116e1dd43e888b114e25a744f8837907820c9c197831d13a922de12080fd116b02bcb1848a5913603dc11f824102320a5431582af01b2089c4528747116a21b42b595cf106a017c8d148b58562090425085a10b1e00942ce8597002e22d4066963111ce146c4b189792a56219e1f48866916b08fc120862b055e03643a3853d116a58c445b80af11260dd490348b58b42163c2ce8597027a22d245bc2412c6202bc90383790716230c09d89a2914b046414a80f7114a22a62f889fc914b08fc12082b10c560abc10881fb04060efcae5927b1149226e08c82950562226c434c62b0f4d03de08c82950c560ac407b87a71135219e012859d08ce585c23640f7847e090408c82950c560abc06c82b10aee12844548971141e28ac07b88b12cf229c207bc11909420a5411f82b10c56090415780d9115215dc5158869141e08944b887d30eee219c46c806901ee02bc44f48678232128414a823f056218ac12082af01b222a42bb8a2b10d225c40128017027a033448680b70be2219a451d69d074d21a614a81190562007c00b805f010604f408c823f048215dc507822512e218ac15780d91146243443487750fa2414439d967691631d04b4d48a9803e08fc00b848b146a259c5028a1f0e8e22a402f8083251a272c1979305027a2412455c74b0c9d22a62f892228f4f1d3cb3b4295852a22ac2bb8119147e22a481c87a69153290c2508a350c3e08fc50088a90f4e08a41938109004e1764ae548ab8aee04642508a3f146a122452148a9847e574c08487a6914b3e7c11f8f4b04be3c22186c0dd061922061f48424852b0af42bb8119048203946e18729052a070445488b1114a29b44ba887701922204b1a487794261d1c53a89f512ea09041d689112c6a146c43b48a5823222c40e08577094222ac45283ad116e259c4ad88e712f225c4244851b234d22de08c80e51b8618642bb84a1047e0904b0f86110212285c5288a711226575c24485d9233d229608c80e51b861cd41df80c9045a14cc0d2810f114a11b2458c375116122ae0728dc30e5222ac7b388b1914614ccb1d48ab838222041d648a9852a070408c80e51b861ca439094f10a6222a445548adab4e46649d448ab8e0e11b406483a691530a54298811901ca370ca7881c10e521cd439083bf0e0e0e9c064822d034a043c452c01f002e42649f9489184860904a1c42958232229414a80c9004a167425084591121229e11496e0852b04640728dc30c3215dc45188a9052a229c4558a6d14ca4b3408ac1150fa522ae10d811901ca370c30c872f0aee567c2ec88ab14c248ac1aa8a709157186410d959f0bb2481408c84a10912292c91594c90d122942453c57702321284482890d122212248d34295852a02bc012859d0232128422c851308d10a5608c80e51b8618642bb84a1114e22ac4568971121a0a548de48ad8e8a08a4ad584890ac224148d48a4a915315dc08c84a1140a284c47b8a0b141e122428b821d2315229608c88a5115122aead88a6c914f15dc4538a6d122229940cb927912e9229e2bb811909421d1445392cd234e1f4c2448789120a500c52548a794c2229c48648a58192228c05780250b3a128422c88ab08c6144c2a188a491570324451810901ca370c397858f047e165c1f485f31e1e575c1aa932a91530464012859d094211640728dc30b1e165c2348467097a0fa42f994c8910f58bc7b04577823215dc44380e51b861c848e348a5914a284c4ad8611142d2296452891114ea39bc53248a58e8a22944898a69114f065c5f948a58c22239c737896e91470dd444988a112b623dc1c289de91432284473837b12b122861bc839111e5227e120846a913b0894ad7488d848609040fb81fb111a0dca44cc95b142e0e1c4ef4887823215dc44382bc9127090c120836b06da080c446c7291b85)) (q (ReplayFast.packedGroup 6 0x15cc0e0851512dd0d3e1a4819501a205241d4419581a20dd407b81950aa6150442c834f04da256c4b889670c46037c14c824712ae0d448a2851312be258c06491b686a3000c121823f259e16842c7859d0b2e4a34b17434f8aa6090c96489e70a9203248db89e2832b03dc14b82b304864b2406883a506ea03dc2a08859032a0d441a7895b1b4a259a1a7c0d104864b242a08859074a06541a7835181a20dd407b89f1141e293419a92430f4a1e8c3e087cb11360f0438691e8869f21643a580d106ea03dc1a78a0524861e943cf828f13fa02bc4338a00869f090c96480d106ea03dc96687cb0f46490c4f58a35235e152482b8a4a832b03441ba80f7136a26946d289ac81a303dc1a780d1110e1bca068c553032a0d44064834f04860904068915709f90d3e0ca8243048203448ab85530de60d3c064855106f2279a2a8c553032a0d3c0648a00869f1bcc07b855101a2090c120915713ce09b41a746f392c615460ca80d124a6154a1a7c241069d0d46121824101a2455c4f3429f81ce41e20fbc243047e05440a98927259e24e200cc743003106560fb88f7053e03440ca855124360d422a8c1f70f8a239a1a8c1f7004a005c47380cd11490a7e121824101a2455c45041f7832a03440fb9195118507de14f8243048203448ab8025002e222444a80cd03ed0a7e14f80f3048609040689157004a005c066835109fb58d44ac435189fa0d4414f81950f52065c2a880f70432036c06883b9107a1d7c0fa86f30f961eac3e389572cce0f04860870f0616215a41ec243047e21c44ab92cf12d6054c41e487182a220f6b5e88b289fb065441e80d1048609048ab84fd13dd20f61a887a9032a034427e896e8f5303cc0128017019a086407b80db048202dcb0f92ca8de703dc06d83b9048608fc3af87cb07820c9c50c44fd8e9a48f21a8c0f304860904068915713be009400b80cd03ee256a14fc29f06f60e144ad429f8486090406891571142277a14dd15311890a6696690e1053d065637981950486090406891571142256a0cac6f312e2239c10e8243048203448ab8959032a13f4121824101a2455c4ac8f3106a203dc11f8f0105320a6c3d4895712b6153c07b83b9048608fc3a392cd0fa61f2c0fa88d10f0d1ea646080f68ecb145c41e46f389fa090c12080d122ae03dc13689f10de6090c12080d122ae03dc13688f3114a02bcadc8765259a277a3b2cf5f0486090406891570fa61e24a0189ef0daa14c4383874b253e27d424489ea8de7090c12080d122ae03dc13688f30722277a27ec4fd0486090406891570de6256a27ec243048203448ab84fd13be1bce45088b689fb13f41c288b689fb090c12080d122ae23dc4508f18869f587c1208f2a83ef09041c2963481a303dc14b82b310e2127437984fd01a222e41a780f70eca21dc13681f70f5121de479851b13e11d9647b851b141d07de45c86f309fa07dc43880d111321d941a748718de622641a787c5848256e4b1a47a98de6034444c88b9069e09047e8861110ee29b23b2c0f70e82226c3e587a30f7e490c8d089eb24662412379c6f301a2279c1a780f701a2277c45c874109fa144c44c8297048258d405780c9112a0ae4904925d13e2233c24589eb23e2278a27ec0d1069e03dc14b824109fa1bcc3b2961f1116279a3b2c34f09fa2264120963503ba4082379c34f1132221c07b44fd89fa22641a782410de6587cadc852b1ec51bce44c8f6689fb0d3c45c889901a21bcc07b88f7121223cc365826d25ae066c0f287c70f8a1efc48887c90f521f2c27e9243110610c49de89048de7034444c834f01ee090437989ef04da3c62379c0d1113222e41a780f70d96065c37989df04da48cc3e387c50f7e1e243e487a910e25a7c27e87b3112e10c450993bd24862812379c197113222e41a782410e82086c3798bf281a3226445c834f048609040e0836b0eca068c46580d113a223bc10d85191cde1bceaff922a81a32364121824106da1c741b581a3038222e40688513232e07de46b851b11a50346121824106d6068c06880af01ee232c45c87410326226411f8bf311c2091c78040d1869e232c45c8741048609041b581f706da1c7436481a303822264b0f80d1245e1bcc10d887911c21f541978f8e81a31d04289857511361f3441480d091b30d3c46588b90e82090c120836b03ee0db438e86c90346070444c8025002e0334441961f0f9a20a437985130aea034606888d79212145448640d18de60344469c51914c1232e3b289c1113208fc78080f7048e24b244cc8b9069e090c1208393073a226450a88f691730d3c1218241142e22e41bc839113f2285448948b9869e03dc4a688b9048e276c3b289f9110f09b445b48838e82599c8f08882904f13ac52e455381ee0a5c159434f869e232c07b829711ce0acc07b82972a6a0ad21a7c8cb104e03dc14b85a10b1e16742cb895b12f22464473895912e20df411492cd0fa61f2c3d188c305660d3c8c389672886154c201952a8aa7154ca0389628aa7000c00f8597083216842c7859d0102221a1a7c2411e32090c2a9834f1e61234634c9530919f27e428a89ee9137090c11f905107864b3411083271286226c46c48cb904e06cca2089791196256c4ac897123c2065428d87d30f125002465c979104e03dc14b895b12b247843e987891186) (q (ReplayFast.packedGroup 6 0x6c2492c6d50e05248604e9542923f1cbc39086be8f0b148c2ba81f9257d04b609687848bc7172c11f87788bc3178c2bc85e090cb1734b3640cb8a8a06943d5843d01961192001c00310c9247600194ca922b000ca6d491380064a5a488c003266d04060018100886b000c21a490f800639ca485c0031ca512b600184ac9213000cb4b49078006438a482c0032499240e0019674853b000c14e48fb80065a4247bc003242923d600196b091e7000ca4d48f180065aaa477c0032b8523b6001959a91d7000cac748e3800653fa097c003025d237e001941091bb000ca8648db8006410246cc003260d067e001819e91af000c98442cf80060b3a469c0032585234600190fa919f000c86148cb8006445a464c003249d2316001927c90eb000c43a48c38006455245fc00320fd22de00190fe8da3000c36848a980064172452c00320b12226001905a909f000c82f402d800600b22d2c0030b49209e0a9874722ed1de600190910c0e10d2363c4b709c10c764138a70853721bc42792f4811b090c11f829b1381005e07b82970566005c012808d065e256a0e0c43d053d065635086910d810236012808d063a070400b80d106ea03dc14b82b512b6065445288e729e2086c1e087cf0f961ed43d192fb230e25ac4b392bd12bd07060688375073e0e840e088e712f225bc4ad821b23c2154628c819726a50c7600b808d004a03441ba80f7052e255419582b50566256c0ca88e704360f043e787cb0f6a1e8c0da918712d6259ca21840312bd005e04680250486007c11f801712ae1de44aa8551063a454c459833911861b1c444808300d23a9a3bcc0250ef2255a3e1c74f0f85229606881950759226e84683aa912f287cb0c8a2a8d8f06541d380d0811b03dc123802512ae02342bb855186861b1a046c025047e090c07b824712ae286401280f7048e0d044ab402581a2154417f80f7004a091c44b88c3047e03dc01282470aa604247878eff065e22a2012c025048608fc8a985530aa2090444d8efb011a02044e2489b81a20dd407b826d137a22dc1cf81c111de274444d89c0912f08fc12084548aa303dc14b82b3004a090c11f88a522a6034407b82970482154444b88bf04da23144de82b5032a0ec4885969c918b03dc11f824706563bfa44bc551004a090c11f88a522a6042444b8335065627022a8c025048608fc4529153134215444d244559d82115478848a58482090c06880f7052e0acc15a8195074e0ec4b4e82070dae0eec452864b21f923062d8887c914b034407b829705660ad40ca83b111431d2c327889f8e5e0d52012c553114a1b1c01281090aee228444b40258aa622943638025113d22fe11f8241011a3bea44fc23f2b8a090444f889704ba22ee760845585163bea012c0af114a1b1c07b829701a2090c0128241002e0ad40ca83a7076203540e0831d2d3a486c22a81930aa2274447789d51173145c93c48b781a226f41d089da914b034417f823f114a3bfc2bb84550aa20cec45f48a581ee0a5c15982b5032a034412388a50742070418e8455117e23bc4ed89d106760ffc0578896863b03dc14b8243047e165c120831c914b03dc1238243047e2864452408d84823c5c12e808c914b03dc1208455137a22fc136833b1e2d1b1e07b82970d8e0aca450c8a1117e0ce44d048a186660cac45d46c781ee0a5c363819505691b1e00180f7052e034415a85a10486163c11f8347074e0ec4351950d064a0834363489b843614641ff828b245522661109612912f0904b02431d863a546c100872706e5154607b823f048e0cbc77f445581ee08fc4e088c5048e0ccc77f434f806a0f820cac195069e04f400f8017011211542f8874f01a2193c39494c90602224222ac017003e02242f8822d01a2090c014823f1432041422a816d0aa24b942ced4050751154611f8dfd1be2097c71344558be21a849cc43519db23ca41458fb8858f0814163434f827a0d3c11f824106a217c422a80c92c1113f6121823f239511561a783510be21d3c86380d101ee090c012859d047e090422a95e50c9e572439481cb03c213f41b991df1402279c8d78a3a86a30d3c11f824106a258240648a1a86a30d3c2a883508f670e1c3d948958daa563223ec22908f90b0e0aa82c28e1f1a743874891a87e034216bc1a705ad222e1a0967c910f03bc90e488382ba5ae243cc22914fd21de2ab8da680e71a7403948718e8e35e2433c52b2a1120f604f92ba8f8f047c5a947c58332384a3e0c003052e03dc8b440f9844e03e23d5c52b24411ea631590948f4b573470641c38442070a387c59329dd1c3630f94b28de703bcabd45518b2e007c1208a1b0192501cacc841700e257ec46484eb14450d4685d84fd0bb20d3c116819501a203dc121823f14e2283c1a887cf0f961e5c3d18551149a490c8c3826d048e27c44ea8891073e1c9c4da8325066a566402f82688aa3176407b801f047e005ca2190f30842017c044928d13aa091c197826689fb03440f080c9263228fa1a8c0d106ea1d0444d434f869e42ec4b8434f81a20dd41a78351259a256a1a8c0f7048608fc9678957048e16842c7859d0b2e1f2c3d1918712ce18a495e952a869f0d3c068837501ee25ac4ab824702b21a6c4ad92cd065e52dc3e7434f832a03441ba834f12b608a496687d3106e157c4bc895906a2) (ReplayFast.packedGroup 6 0x38cc1e9865710fe1b943398e2d10be185c2c247118ab21cc419387230d81156610693f087cb33c4679851519ed0d2e17c8986841b0d2c1068e0709861cd44d6434b841a389c2d683df069637f43ed875b041a389c9cb87df103a08341f28e33135e26e2119c0f51c290836119855d0ab20fa44df820d0e22517c70e8e071d02377c0bb825d26211c461068e0a8ab7156c2ae89b6841b0834119855907c30fa4a56420d841a39542cc935704661bfc2ac420d9c3a1c442ac851304660fa426283e1069637c411f85cb041a1cc43f583210cbe169408f83f7084e08fc11983e90a26013c01c802d088e118a3f5c5590a2608cc1f484c507c237c482591851c32381c6fc8ddf27ea00cc40793c887c308cc1f483e11c3a26c470c43e18a2613143f287d907c239641ef85b11cf90f863f287d90fd6203c1a58731041a0914191904b07ee27044d38e3b1c7e0f7c1f0857d20c527063f5880f27ea38624dfc34b1bf926de2e4841a901b13244d8935b266115661a58dfd136e38744df834b0e624c2c2ab8559101a04f45a08b430a2a2d1a4dfc34b0e62083419187230d824c2c34885570ab61564aae832d1a5213ac69349bd937a0ce419a8b30937b2bac19b8c1a936f1cc41a5930b101a051c4db813d1cb51c462da8710936f26dc12289bd1c3a0d2c10681ff03221c8c2ab855b0e621564360930b0d22557470a85611686364c61984c9067212ec72249bd869608340ff81910aae390c71a8e611bc215840bb8b42937703248fc47118a26162c2db87109367172c2f949a19b4226ac5a3434b9366381c70e834b048a3a0411983e9097226824d9c3dd0a2626cc3888e330b660f7c3ef881d0ca226e697a8e2c93670f7425d834b048a144c26286b907c9218e9e38458869737c44d989b9273e382c1a58e1d137a381c4318e270b5a0f7c3ec87e5137526f64d989b9273e382c1a584b71343386426485570ab626846c949b9869626e42618e06937338746ef8df113660d2c01983e10fb21f944dc8e27136e382c4ddc9b127b126e690c8623223126de2ad855d03d521fe1f1887e936b14545b449b384660fa4289846310c608cc1f485130ab615642ae846d085e10940508051289526c626490b090c71ae41a5480d8aae156427d93f90a2e14545de4757831e022a382c4c91b250d2e391872b0a261c041a5855b0ab238cc6f88e2d0b5e26bc11c86e70c2e2034707875707a21e0c3f087051c160f7c70384b91c32218c70e84c91b991c1611985130e0920367198e2d0dce26bc2d787230e56144c3808233278a37d44d88e0b101a11b4388859926ad26c630b8239079e170c89690a51c020a2c43fd3dd1bd11d5e11985130b86382c382c80d08c5185e2fb85f91c1e4f146fa43cd8cf6160430b434b9be226b411c8e271332486471987351c0e0f344d7834b03b638043758e2d225a37d49e28e0f0bee496a1a5ce271be226b439a8e071c6626643ab834b1c021c140c7862310fd1c1617f803d041a1cc45658325068d0d2e71987570a261cac39183750e0a0d2a4d7c6510ca6395470c434b8a261314700872b0aae081c2ac8b551caa37e41b7859919be502c1a58df48eaf1b94375932b1c011cd67198e270466144c39a872b0e46155c2ac855d07d23854380864f1c5a2af4373863b01921d5a4d6c3e31bd11eae3d58bbc935713ac6cb49a984ee0e9a311c2611bbd0a6606f86230531269e71f84c91c7908ce11984bb0aae15644d38db7196626a46f48863278a38b41458df49353155c2ac89a71b6e157487288639c1e13dc70c4233934e08cc43143a3832e066c5e283a31a8d08ce2ab8731046636024d3c9a11c39268e85b84c49343158470a499d9886145461e497d8036021a431c5570ab226844d18db9027a269c4ce8871134a218c0a4897c90c736d40a984eb0ab215744318dad1ad6122419b94bc90c7088c28a839910c635924d3c5570aba32cc6d48d6721ee36fc5a6861f07260884726959f03b617641f18dec9347144c4d149a5a7de2d2a4d0c5131342268e3958723240526862ab8559133f267c6df8db70a322f124cfc99f179214545e1499f8a2e146c6dd497d8aae15644be8d10933b32c428a8cb6933700449be49998b5638ca4cbc5430d12452a4cac72f0e4218c431689938d1e1b023d5d56f1749135634d84d4819706943d583f101952646345874921511a3e34786830b49263ea9d948f2555262e4c585f1131b361c2758b3c931717c46c5498981d603bc4694987823e52ba3b0c5b30dce1d84880498385c60b7c17d939a8d4b1a940b284e290ff0f7c3ef87db103a1d6c43f498188be51ba4bfc1af0dc24e6c1b7878f2166395a4becd0b1a1925ee251841892f31a8436049779e2a0a2c79f497385163ef24a7c519129d25be00b893292db005c48c496980b250824b3c5ef0bd216924b2c5192ca5258e34489618e9222524adc71d0e520d4c32747718be21dc24acc0ef0059255e2a1870892a702fc06288a492a3128c95f852d2a1d252e4a5930a929f065c8bf88232955252e1aa8689281243f24a3d48f09065aa249fc197043a39a249dc48f044e451a49cc48d294524de2db803f08ba10741fa46a589c24aac35282de9263117486a90e50dba50d429784b9284d01762cb85cb0b920174016492b8bd60d4c48581b092530d841d5436986d2)))) (q (q (ReplayFast.packedGroup 6 0x33c4e085071481033e4fb83db05624d1408484690f1e10c4326926128be0134038819300ea16dc2118a43003a007c34c872722962724359869d11f6110c0cc81c7019e58c4afd8d1b144a3d547e7828b1dd5066650982df0292033c5229634819f2b7c65584ef033232945818ca7194231843658c7d0e7e033a522d6312bf628947934a13a0f60c1c5094a438c965482520c60508b127de211875713ed28f655a8d3f0916350251dc50708b128e64cb880e946f58a41e449fd865e091c4fe4a35ab162ada4fbc2bd0c9a130c4fb86c089df32ac2778b811f3913be63f8be7197613bc63149f787b6007c2db88fb0846022c09e804f0096006c9a2928f056611a44fb878a9467242c3884a3187760d4c3954a2d875240fa2e3d09d238243ba22dc1ab138d0f6e25f803b084602240c784c308b6171c2cb842307b600ec044934504621b0439288d3030a03040708213015211a2515c4450a1528a67668f8705163c72512c56109f5288e6818cfb09123402510c51b0a2a2eda50fc1ab143b069c0164a1787761cb438083ac88b700ec21180890b6e17cc9a28a1708b6130c3a78143031e26143608701112223ec22388d2942f108c1ed93450212285625f8468942740fc6348ce919fe335c67291af1a01283e2db8423251600ec4fd4a0d8a864d1226fc4df24e5282e4e2953c911314bc4444a0991ae043a503c3bd02be084a502d43b06d9280e11689b0940308c4072821293fb099cb13917c93f73834b2d4003821a041405593c3000602244d381af223527e661a8a9118663834b3449f78c12090447d49f5a286119a40bc4a3102d27ce3e082ae93e30a843c7405780ae014c10949ef8b5641924f6c04d00ee012c4cc49eb821a084a4f4c1c50425279e01c89da87a70efc1de83d31bdd1f5e19487d693cb029c10949e3993e2786a4b8d8293bf084c48289da92d31ab40b592d12ac200b446b81ab042501be03789688bc701bc2f1486580de21924a5c06f12951de603787788edf01bc3b749dd80de5a924edc06f28d9276603794b4923b01bc48e49d780de37623dbc06f0f6d2756037916e93a701bc69649d180de50624e7c06f2aa1198603786608cb301bc32c49cd80de59ba12dc06f04b5272e037918c939301bcb5749c780de42624e2c06f2839270e037942a938301bc88449bf80de49124dcc06f20d926c603792e4919f01bc467412980de04a2462c06f118926be037924a935b01bc92349a780de44124ccc06f20dd261e0379130916f01bc87e480f80de22da400c06f21211f8e03790be8e7301bc842473580de420a08dc06f02351cc6037907c8e5701bc39c421380de084a391c21b06f639e48af471180de1984a31462380724e8a2aec8fb0d81156e01b93da8ab3120c93a455780de25a420b427180de180c3bc412580de1e3c072911b26c218240558241021e084c152803b220a22940168089024a107c9868e0d08b10846037911b0f1e18240558241007e1174866943528ae4204138930d035e08b483692da841b158440083de80df084403785b11c5901be10883df0fbe2074407806f041a388c2608e330ca619e2278c63b214113be123924887c7164c2c585f287a734a41238cda84d31f3c3cb82688467065cb2442118e62381a103cd5709d62cc20ffc461285101be103806f03fe0f4c172820d1c46077c3f58df91c16261c1084207841a388c6d58e1d040e377c39a8e1907a637e42ac8e3300de07fc39182e5041a388cb2287d90fca26c42778df11c4e4e3c0ef87ea80df387410387350ab20834711816f097e01bc7198e191c0e377c2d9803307ce1f643ef87e5101226c4278406f840e083471184bf02de15647198e071c16377c74080332c8a01143f1876900de01ac31180f31c4e156c119801b1cce37a2108cde90ab60f8a103c1ff0e460f4c172820d1c46077c01c818f159637e20ffc5591c66380440786530e460f4c172820d1c4637e408f87311c0e16cc0ff83e31bd20774a83818f1bbe591471687df0dd24ee20ffc7311c0e0f4c6fc872304221f643f282071be2172c188938f226600440ff42118b660f4c6fc872305ca083471196451bbe00e40c78acb03ba511c6f442079c3a203c2ae821103fe517c10342118022156c103c9b11c1507fe6ef880f0e62381c1e98df90e461c44172820d1c461cac1038e1d2c8a1f8c3b489991596151c0ee854503fe37c4188912327ca4ab20ffcde91bbe00cc10682110aae07fc1198e15021e03d45638ac90fe22b324cccddf2c8a1f7c40487e30ed21f643f2803302de04f42788045136208cc0358e0b1bd203cc9df855a90ff1ba481b44f189e23a02407ce190e6b083425a8e228e471c446fe461780460a0a1e9c3d305d6156471943d39c021c446fe820d1c4613041e98e3303be12d41728e191c3a1c8c6f48735097e381c2d980350fd6156c30b8e0a8fd7004495047359bd2083471184b51c3205bc0c78ddf00621cc470396450fb21f8c3c6876927ea3a04119c045046601aa398c20d097e388a391c20d1c4638b42d7872302de063c6d58ddf041a388c25a8e1903be00ccb2287d90fc61e343b493f51d02382c022855b00d6006c079928e8e47083471181df096a3864a8384bf003a381c2ad8e0b279a4fd230bccd527e90f4e3888dfd041a388c2608e271332486425a823d1c32) (ReplayFast.packedGroup 6 0x475c86f9599024a17949c58413138a1a846d3498f84fe04942358a29008e510c2f8802521be56642f585e50c9a192c158927100e2263c1e980a58d6622dc6d38a4d045a029408743d3ac0a449c1e9498fabf62f2c235959901e6119c6c08d7d09d62cec460898f224d398619889269b4f17ac2f2864d0c96369c3b78e1d13172e8cb1a427f931609fc0c785f11c8f01446f2c0390111262e13f945f0be217949de8051004a04942f58105021a193432582b12c0a37944c5427f8be200942f581250bca193432582b1288613bc13f86b324e2369c723818f290e29344e4834705fe58d466a8e429c8f57ec8f984671cd2360494692ab1be72cec2758d7c84ff13bc2f88025024a17ac15891f3020a04342f2864d0c96581413f898b00ea379603d8e471be63792723c5f10bca17acb02898b17da02a44e34025804a24ba6d4cbed088e244c47886590d812fb608d802c9317586c1e9cd1b1392181472c427f88ce2ebc61541258562192c326878f277a09ac12085eb0bca17c42ec898b064e1acc9388da704fe181c4e4872b21be049402f846717da0f4c66c8e611aa5262e158864b0c9a1e3c9de827d0bd617942f88e472b3249c489380711cde346c7a78da9131539be12089c90c0e396250aca15216d09f612085e50be209f420986a11461391e277878f08ce17c42f2945323e635ec6158da9175f354cae8832f251a34925d1ce4717462e5c1c38bae80d700cc987806a931f21f42d986b91f791ab6356898f0fc64b4245dd60508d6097445d95c49be738a41458df29cd3017c2ec8c2b19b2354c6c08e6193fa349272cc3bd0b4a1aac4df951a900f014408047699a1a39ac67540099eda3dac23884950ffa201c3f68769001201aa61cc6551f452fb660e8c3f187243145f64e578c0e1caa72ac4712302147c24a4e539d8e0a347a14e138e9e00f417f81db060a261436095b901aa384c4894e4f814e00b2726c26306a1392eb118ed8985f30cc57584eb185d0d861b0870107613926aeb95e5051a1ec25d1c37907262e8a723c391073a0e1469d427d84fe09f42c895329c87390c6af83871a6139163a587029c870e4c1bc8d449c830e2c1cb8399175d34f66bf8cd91b02354c8d78d3c9c7f4dbc0004e3d9aa600ac6c040ed83f6082407681910072021a71dc0a728e938d632895da9c67182c2d24df9876237e41d64e2f814e0a0a716c4a709c5308657484eb184138ae11681cb018a27145664e27883a50d4ab346df8dbe1b6c4b34e2387d2522a6b6cf4d1e923d446d484f71ad938762f28a31101e0eb270cc5b31ad23ef270ac3730db635e2097c13f025d248601e8920946728cc3954e138142182a707c0e111a1382e6e495012ae9382639787210d8104ae095909a9b4f0eec39587e31b4d381e399820b09cd380609b802c9bfb1b6c1b94df985e60dca483c0bf120d37d609183da9be31b84a484ded939e03526f4c625086a548a685c01b1a15378e037841a9bc30dcc1d64ddf888241e26ecc06f08311bf6393835b06491be637c86fc9b9b0ea416c8a049b930eb4a7883a69b8f5324a7e868f068d36ee3a489c89b734ddca834db58c560a5c07b83bf0e9e23ec395433f867e482a607c331181d36b64c382589b570c643954da99e963d1c2388f488d4b42cc3524d719ae235da6d3c6db0b49369628d8b90899f14542674d71967213ac6b84d798dbe169237ec6fd0e550d761ae81cb07591aae35586a70b4935ae14b80f7077e09d41ae88a50425359614b80f70c6618bc6a6c435299134fe302872a9a7312f43614d2d84ee1692694c35d0361349e35886b70e55342e011816c99cb0a5c07b83bf0506213c6724cf1937e413a672c35d0425081e1038d5a99bf199c3714cd7873a2ce266ac0d10da22d5226fc05909bd2eb65d683851a7132ee01985ad28cd32c65aa85a38e4e168a61ec6d716a9167e04f859f04f92ede04e80cc970303443a588f30e052da60d1950484b709146f782131152096a5aac68b16a71d243814acd84b22414454821295932fdc1cc8c36958f1d1c0e14ab98b622ade32d883e956b1c9c38e86be94cb2ad45328ba4956b0e4c1c88bbc8af300cc022857894ff2eec1c88d5c94ef513c1c8839316dd15e603690eb0ec615e49c24a7588e229ce71787e98fd21252538c16d042529be08f83da94d723ec4074a698cb21692533cf5d08e23d6a532c39d1abd298e02285c126e12986482821294bf047c0164a5d8216040c1094a5b8096531a522c3e9148929667c18a251f0129560648a4e94a71d24368870094a31cb43054a4f8d22378a526c90b1481291e5238aa2949712b42864a4992161422375c6ed0dd640ca523cca10916329a522ce6d157928ee42784e2942703040164a0d8d4253b24fbc4350ab924ae05480a5138d13be25f800287b726fc16f412580064d142a28a0d08460eec1d68b991bfd000e4fb810d07b6000c4d387250e5a0eec0848423268a130c2348701024a13bc9898b990e5a1c943808e4f1c92392cb1a86e7195513be9a083a8800727dc08483db0b6e108c521801f00364d14102800310021a0427784690c0a23c2277c5f30b2228ec2344199803a007c00d85e51255033e3298fda800716dc21180cf13ee0f6c10281091486013c025801f268a00ec23480031b8d033e10289f702120f6c00d934508d2)) (q (ReplayFast.packedGroup 6 0x1d3c327816d23ae1ca407982850f1e11acb188e4b2b9216a42df93730cb638fc76088411d8605bc2ee90671baa09b470b8651061210b46098d1b06e6413cb024285850a3b0476880491d9d0a162ff87a10e22572c53a870e831300c43db416d80120ac43a7864f0c4a05b4142960f0c4e0a3c76d872f0d8a170cb1a818906021af20c4c72f0d8a0414086872903120d1c44f83a91b9a2814189948c83131cbc362803b020a043439b80810312009450b819f04250a3e00482b10e9e193c39b82850076041408686270e5e0a3a179cf1100923e52142c16d1f0e05b4004863929be0a147dc8bcb0b7e176c42387e1288e3b6a142c00929be05b4158863901e61e3c7d08fb90b7e176c4238805092a11c47ca416d80120ac43a7864f020a043431387370e5e05b4142803b14520a3e1209549051e1b12142c16d00120ac43a7864f2c1e18e4a6f8ecd1f0a3c147b585c114a105b69388a1d00120ac43a7864f2c1e041408687370e521cbc31c82850d8a1404b0f8e4b0b5216fc2ed8841108a1f9440e816d14660ea450283b12aea0d6476089b1134e42c40c48313293d05b639786c50e6e1ca41458efb2162131c17983a9140a0ec4aba83591362269c0c4831302d90bce36282e506020bcc796932d1e29140601d82b1020a0434313873704825524147c5011bd2521a142c0090c720a14a6f962d1c9616fc147428580120ac43a7864f143a189ca21824104d61e3c2338de9050929462ed927f288d0a166c082851af528ce17f961e943b00244504a178e5e009448a86bc92630e4c8d947e98fd23a2a385c93113fe1c2c49b8e7693ff3a2c1448e9092b7596479449378a3e11c45398f2891df3e7c7a585a90b7e098c71f81771f35126e7cf8f4b09363dba3f4c51f1d2d1ede1308a628bff1c443d080310bfd1e867cf8e551f251c4674b8e551d311c3eaf38e968cb70a2c0188f290bff16a4a3345f585f237822f1d6351db6170e1438f2a8a03090403a818904261edc0538a1c833f01d40cf84df943e0eb224dc26319750a3ea5385da850b33646a98d85248643841e3427d8f1e58c2052c4590a0211b2004c64b05620024a4785eb0bca17c43a780a5015e0424012827d126e0a141478a510e4e1814485895b053a433472180c91c3a3d9a147c0a5015e002413e8937050a0ac43c780a10e9e17c401281090bd6179431c80f3051e126c3938605149a242c4ad829d219a11bc72180c91c3a39dc55c8f58893717942f8874f0c7203cc4e489c1116e1a8426f91270826346c2378f4515723d2a147c0af126e0a142f88025021217ac2f2874f1d160a24748828f0e4e18144858e1d01924332147c5f10e9e27244e088b709be449c68d8e8e84fb1d3c2f88025014a042c00482b10bca4ef49c5841304fa006c00e80590d4228c438785f1001217949de84130d424e2c052810b015e0a142ab89c1030307140cc40098bd617942f8874f014a510c0048e290212192c08580250302028452689c9116e3d540928d1a830302940048fa11f0e0424751810b0c96040ca2182b10be218e40798f95051e3ddc01f942903fe032406093190a3e0604795428f88e238a455b851f009216cc7958f110bc63ef2004c64b014a02bc2f880091cf20a14158878f0142510c2f585e50e9e18e4084810b004a29344e489c1100222dc48985f5024a346c78b8f451eae0a2413f8f431ea2117c0f08e131b71049601e88ee8013192ca2182b10bd617c43a780a50c7203cc084810302160094004803f285207fc06480c12632096c117849b03021fa40928a55142e39f20c0c74f0be200942f585e5015e09ac99f93df266a28e43038a31238229944e488b70d420a3c47787110f42346c56f81811ad9126e2f585e50be21d3c7088f9d147229947af8e1d075a1c9c48986b32382182c4778e8115b908be0798e991d2a3a5c02485fe80131d3c2f88025014a042c0818109056217ac2f280af0c7203cc142865b09360024393890b12b60a747218a671c3a03241178d3c8013272445b91232bc600240b78d1b1e923d1c0248efe893702bc14285eb0bca1d3c7b78f7d1f1616c401989ff008e17dc3ec88c12aae1fb47408e771e4208ec04c934d0936448c8f280571392072c0cc449b8fca3c24ae985c321621acc24d84c714663e62740d3df0c0e3e6c45b81771e95196e08581030212510c15885f10c7203cc74c8e931d2a3a5c23880490cb635ec744802f0192030412d4a518be21d3c4e489c1116e1a8426f95c5224e49c46178d1b1fe91c3ea1480c9257e1c3c0d888f114a2155a13ec5f12716006c3a7954904f9096e2f2874f2246479412d8199139139f670e87270c16244a32dc65b220139e622e94288a3f11c424a851f26b939de79082891ebd0026460800894cf3a447ac8a67157139ce25f8f9c824b0a241e98f5d024a3d6a3f4c7e91df539be01f83e901a90b2e00282ca8fd33c7c0248f1c8bff04247444049809211c43f441258bfe0492734c3b1075a369e1798df0931f3c5c1448f4287a73bec1448f0084ff16c4373963c824b02642389071009102962f8802504fe566409285eb0bca193432582b1131e0f4c4c78da70be2009413f90df024a17ac2f2864b0149263e2f885eb1b4e39a450a898e9b4f17c4012827f21be049490890f51b4e1a8c3598d1b2c0939a62f8802504fe) (q (ReplayFast.packedGroup 6 0x400480990562523c084874f0c9e189ca80822f0e52189411c80d12bca3d9c53b92e31bd2390a136c0d107a627fc4ad82610bc221048338e170612371a11cc0d1122a1c0a117c0090e9e193c31390c704da00040128099045e08e452e81cb149e1af2117c00100120ac43a7864f2a02189c31290c704da009404c822f00121d3c3278627218e09b4000810b0212009404c82c503960f3c004874f0c9e000404c8109021609b48638627058a072c147422f859608bc0e58400845f08bc1b0c36107511006004809905620094000826d0e9e431c32786250c4e540416583cf87620d8635e830129f90b2e39482cb03c20d2e34493ca859700fc3948dc9045e51dc2308a4f279508be394810b14ba01bc1b9841b048608ba162c42f0aad0a3e004874f0c9e53c400082b12a02009404c948f1b92293c3a786bf0b760d1ca8988dc850b16a42e08e3e84e7076c2fa83b084db1c9439b864e847301640b0841a80030264004874f218e193c00094a901020622000c0090e9e193c863800105620264a47863901e6566411c95e51f7211ac2f088470ece09b40228f1084db5adc76d42398c4a0904aa4801b2ada508c217826d2cd5062631386250e9e0ac4a47810d00a252a4ab6807d27ae59ac0c4858f01a254ec180834683131cdc34789691b8d009638f9348800300241588099291e18e407981890e5e1c8439487370c4a189c31482392b3209ccae495f72c3e392c01285e1108e1d9c000816f29fa1af4180834709fa37a2012c09900122734012891084e708e4acc81890c521894390872f0132002415882412a92006ca11956d085e1af4136c5b926d108e60c486290c4e189439b87210e5e00241588099291e043408294a900a2020403e956d0472587ca7e86bd06020d1c356858f12d108e639b82412a92029c109822f82d6371a0c4c0092d8905b61d683b1059a0dca04cc0991f0e00240b680990e9e193c15895010c4a510c31c80f303120a147958fa10a3e3e520c4c00902da042404c863901e6537c75180471f723e847bb943710fa1f643ed87e50f22100424b84eb1f5d0266004874f0c9e0ac40b695010216040c08486270e6e510c31c80f303123a547c285a9045e08fc12285cf2bbe0c240b380110086006c02b81931efa3c7411d85f905123d6c71594771b920d241ac81af1e6a50947bd83d1013208e42308f8304da11c487c82cb06b23cd41a490f90eaa0b1408b82e51efe12dc1b0426d8ca2195446185b91f1108e67bd809907a217e411d8f7d0b523dac2318033157250dc28987d90fba41cc3f687550f3609cc9a681170c26461c3d6917e845f00243a7864f056205b4a8081891f0a16a40848e950216040c39b863901e63df478e8f052bc60a242e082610f6e3d6c71f9557005e05bc7b581db0696276c6e48df1097e53c4938842d14b10626004816d02121d3c32782b12a02042c08186270c4a1cdc39794430c7203cc0c4823f0b9e577c0b380110036007402b822f0b5208e4147870b050a38aca3b8dc920ea11841ac81af2a3609b453a8f1f1f223cdc1e784718ffa212424b861307d228821e7c5bf079e1f946ea84010ca2195c26384af1f1909b62df83cf1e423ce413690750b52212430986e527b90a3e0798639001205b4084874f0c9e0ac4a80822f2886189c08186250312577c2e7816700361cdc08580570b5216fc11c801d08520a3c24a90d5284a03240d78dc9173211c47ac449594ea16fc2d48f6d08e350dc3ed82f38eb6176a147c0f30b7e16a411f83cf0e6e39dc7b78f21093638ac01983111b920f9c79c8df10fb209b63f28dd50802194432b84c7095e3e6211cc23f0e6e03cc4ff8e991c5637240d794250fd108be31c80090562510c3a7864f0c4a05b408481890e6e042caef80570036173c0b395010206189c7508f9f047e1cdc079895b051e38aca1281af1b9106261e7950101e606242d485bf04da1c2c142822f20ea0bcc11c826126d638fc420816f20ce161470b830908e229d41a58f37098619547cb447191de117617f834685e73c2453a8f0684db06242df85a92a02042c08180f308520094179845d04c232ec2ee8e3f185a3dbc78d826d02de11c41448c131eda3d640509425069637c222ec0f30b523c2478183d31df629d465d883f0bf23c1c78787dd01424354a12879b0192184c3728e6885e754043948e9313fe08bc74580a128b64354a1285f91d3e0324063827f1c1637240168ea5035e0dccaac910d13050626a8080f31d423e7c0c48285051f24dc7c9428588ba43520c4d5011d42011c7cf810b020603cc21480251e52147c4ad8f751f26555c46080a121aa5094787816f0192031c7348e0b005a53c4aac834682db06247c3800902da06248eb95990e9e193c39b8729056218e407982850b9e577c00d89c52a9211ac7dc8edb0062170cb1a8dc906e60c4416682d91eaa0ec43d48e4d0b4e519a142c3cf2bca0a147dc828f08d6011c76d8f111e5600c4b5b87b70ec616ac833881b1f7a385c25b83091f4e045c8258f3e851f1e3c1798fa0850b3ee47518cbb1eed06260b680090e9e193c158863901e60a1451495490036577c7c28ecd0b523a540c48f04850b0024158874f0c9e05b48eb95990e6e1ca414285cf2bbe004400d8057138a5524118961f1b920dcc1668aca850b0f3c31c80090562) (ReplayFast.packedGroup 6 0x60600080e304b6275c00080e30302096e0408bdc8303038c0008bdd01c600045ed832715c608841e087cb0f4621343e7877f021a017c4b682b1272a01dc03e825b03020d04142425b97ce2b8c5f1946125d90606571832717b60d1c5eb8495110a5182071c181000600044b682b10e9e155c325887d109208c40cf88d911de448c8f286a3227e004400d801d01c628c44e8813b04b523be748825d1e0123660c080031e8521f600082b100be155c2ec85f1109249c48f9928d11dd21262ab85f10302000c0008c9116060cec7a145578302000c2ab86659e863d941318e908aaf06043a780030562155c8f6869f0d89155e7a18f0104be3d92178c44308c50a161de896883030bc49388343000600044b682b1109221f432585f11bfe0a1445b85e50be208c433284172a96155c0c0810e8ccb37fc87a93bd0be239e42f286b90bd622dc302890f11e2117c33284c490fb000c1588001139a575ca47828490930bc4938834300020ac402f808110921764477484985620204938800110920a16a218284909302043a7887c834f069c46c42f18e9e0c9c000896d0562261c32585eb0be21acc2f2927105e20d1c35683bd13921dbc4858ca7195632944fe851510910bc64c392710be20ac4000834105e20a166488c6118f2329c1428ca085e300044b68987277a000c4eb92710be2192c1788e7921be566445b860511e219949bc89fd1ec10bc6000896d28864ef42f285eb0006275c93886b90be2192c6ff88b70c0a243c478866505e23d84acc937913fb2c0c65384eb1945243e4858605121e115c8668665003656649bc841893af00044b685e50be217ac325874f05620424a4389d7068e1ab44e485bd1216510c52084ef13b7119c64f49d7856200042f8805f24e217641a088ee93071d3c4c149cd885a523caeb49878e9e00044b689870d461af432786278c4a189c21a49878e9e00044b689838c9e256e31286271b8d01ce10089d68007000400180731146247a423c0011146211a426c001056221345e948a38be22f72423c00124e24e64350946088b70304092427b81921cc2097c8a30761000e0398003025e067e6f78dfb04ba376a097c95b0bca17ac325800112da211c51c812f12b6000c423800112da01d624d83b08007256c039812f000601d439983bb26160ea203ac07b00ea041408685e50bd6192c000896d033e0a74407880122962fb42a3845b074d067e15891f3251a01ec03a8105021a17ac325874f000225b40cf83a904260d4c04c8bed1bea09eca1e40038bca17c42f5864b0e9e00044b682b12c6e000c3518e5914623892001c109108e260c1dd83a9074e152442c800308d9260e2f89637020a04342f285eb0c9600044b68a390e9e0ec41d481a314621a8419f495b80e6247e3a788eda9fa193a426c245291e461ca218be08c2b16c44268614919343c4755428f851e537401684470b49137e48284de825f01cc158874f1192192c2f2812f13921a8ca8d82fb13091fa602f91ed251a41845ef8c93160a0cec3f4412f825e232403985f112ba1a840a192710562448c48f412fa4e223242f285f100e600044b688ed1306256c4418419288604ec1d683bb025e13bc4c3412f9106449cacc80c1025d261e44182310c961d3c000896d0212041403d8da908cd260e3a7819492b70ac446491230be201cc48fc001123d24de5ed8ae306622f5a48fcbdd18c2329c63c8ca31606346c12384eb1f8523be6488bdd18c2329c4fe8c7891db2324423c5f1108d2326039800112da1d3c2cac64f0c4a189c347891e86c31a4c2ca43019bde261a039c36111920c04000896d00e516568ff88c281c3038407188d280e71d2c1a283a7113e01cc32793830d0e230a22ec07327061a1c2ca4361860200044b6836108b923766489241194d232618083a5000225b41b08347000225b40c781db038e04b40c390df13890d861de86a30ede4a7403986f70d0e230c6dd4301a65604f41b08300909332447358ca686c321241b0800112da126a402ccab19222de41ff8ca4860300044b6830086c32014464803b05320224a21804d09de1d3c082810d000225b4180864f004a26c41b048c990920424000896d08da1514180c74f07620eb41809381113f1d3c32586b3146121f6a54864e90932014423c001193d206e5828caf09d632ca402c00112da1eda3f4cb05195e054c3f047e5815200b23f0cb051132324a3dbc74f0be21eb632787a98c4e37a2377c7410dde489c97347a185aa0b641a3471186de09d446444fb89f628845de85171b391c2eb4484b726f1196e11a810e8caf080405688a8869f00d46e5834e8c270e441ce8d708bff39045c68393172517d6054833e8bc30e145c645dd86f20e445cd45c3ad82106a2dfcc370726306a2d3c37907222e2a2c2c3bd115200b4109812706490a1e7b08ed5050e3c9228fd2710a95140661483331a45126e064822d21be56648eb810f138a383a24ac151113111c6040842e8803475c86f90f31bc50f4e6108c24879f314457b84eb18b50cfe4d38a7085970ec41d682cd067d0b164769598853300ec6ee428f82ca38b2142c247053109b6315960e845f547c60e409991f628c2004c3bb04250006000800905621d3c32795010c4e18940848099291e18e4079822f051e0f4c4ff895b04da09840b78284851f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b60d68a2a8b7b10842de4a6382ca54da530c0010aa50c06122830094af086480245298b66295a252c0330a5108ee1c984a4812f08ec04b48a78c3e229a174c39105d11bd610e86f491b7034446d42cfaa060b3a52cd4f302d92956a198c3e94a3426c12894e8909300042a988489473028c05389c6814b0294233445988ce1164519c52b08d925f6009897c938b34744e24a21866a0ce459c4a1d86762c6250bc3212a0622a2508c5110962143a502c9bd17ed23dea8188f6940729ac48a932e9403049c10949d7925e04924e6c34d0c15264e2f2874f1226264a4e2cb33065e2caa4c3c0d111ad260e3a786be92d3146c6c2495b92d2256a280c501167125fe6078af692d330441ca837b1831256e5b78b5f16c1243e3d0836c878b1d041e248d9a4b2060a442c74116ae214243ec84f09c921661bd8d44909b08b429781e29093230c719484784462cca3f4c29d1c891f5e5c78ce9072a34123c3c6a11aa11df61c78bea88275aa42e4906108251a56461872a8aaf0a7445b423998ea08e463342e7991e0b9a071c0e329ee32722a0cb791956329ca348c908a3f4c5c11880571402435a229c77d19310dde01e9366869b02a422942b18dd23af20c4c0bf018a00b209dc189160104b61d88a030751037e95589fc80070cec1978afc80030004001837501be2f6c3c382b10fae2fac34a83bd12da04ec0968bd503465492158c00101be2f6c001837515c6147c5f5869501be000428f8beb17b60ac45e980030a8221645f38be1069a2f541bb833717b245f488f85570f950d3600080df17b6147c5f5854117ce1d1c1108787077a000c1ba896d069a0f241938cb10d461dba1a6c0df0002147c5f58bdb04421e1c3e987cb0f4621341a6815317c60d04830451f8002037c5ed851f00051e1e06f800100062f6c3c387d717d60dd434a80df0002000c5ed87870fae2fac09d8bd506ee2f6488e8bde8faf0e3c1ca8bd502762d723c3c0df00021e1c3eb919517d51f5e00080df17b6000c1ca953516b91e1e06f800117ae2b8c0a88bdb06620884001837517ce45f43e987cb0f461e1c1a6869596ba0dec5ec86d7071a1a545ea434d80020ac406f8bd3000621645f0924326b209ac1a695288f0f000406f8bdb00062fac28fc38f072a2f540a48b5c81bf49c406f420584360f22096c23102be281c4e281050259037e000820501be050c6338c910002000c4b685f10a3e2ddc1cd845d19391c1e36b8b988d2b1a54722455784d656fa1bec37b229908160018375000225b4102837d053a1a24722437d81be000c000851f01c6050c1be451f827a037a102c00306ea0814238c68907070d543938e44840b037c0018001040a04f412d437d98ea08e61ca8b72840b037c001837505620004040842d29ca523c78786ad2b960d1409e877d070615844bf8fb32446147a06fd2710002037c2388c9081bf037c3268003000225b4238820506fa0dd42f2829d1c8a08e435787e317310df610280df0c9a000c1ba8471000225b414e87070a92327a102c4710006000412d80df00060dd4000896d040a0cec19a832f06fa2bec57e835316d1081623880df0002329c326864b000600044b68747040a27f43508cab1462155a2cac6a113f911c62f880de840b0dd47358513193e03242389313209208142ca40df81be247a1becb1106fa2bfa3bed4cf19a11c2e1be8c8a8b2b08b402f8105042606942ca8e6b02fe4ed22cacb0d0b2a3342363c22d020a01dc03e8a608d5b3a745088fac8c4b013c21545958e8205fa2abc37d19090626588839515a9037e0c480df000249c46534495845a03240874471a62603248eb41898312379c3488347050b12ec84b425b99560e545bc418981be0c9c0008c911606328c8be81818f9e1dfc21d40e3871e0e345c340df84b61d3c000896d0562037c071966b085a0a1421740e381be0604000896d0562386c216842f291e1d3cb258025218e193c9c18865083618944ad85b90b4a016432f832481bf00044b680df03120a64955898281bf0414086805f0a9e0604193800306ea0ac40008e1b08e2510c0718b0118be325c64a82230772054c06f92ef0efa1e8c3af91872486064c1a6824704d6084c6418c7706260daa238c0770e9e503c32740e380be000c00087472d0e05fc0714285881216e44c183410d5906060c0825b80024e5464c80032d0e33441c7839518e205245c1418185620604216948f2b9615847d9842f097a4e0a0c0c74f0002060458084eb192e5a240c486a104b506060c086a11bce062412dc2990d8d06263a7842508060624327418180060004b4380e309d6331c1c7839518de05245bf40e396220e3c1ca8afb02922b52001c0e30002228c48f80030002038c451400383020c9c1a283430002038c5ee80e3000249c45f3874f08e2000c5f181610e15000e00080e317b62f545eb87d70f9e1ed43e587470a9e1d3c1588bd30772000caa3869b17b25a1c4bf8beb17ca1b2c3c386190c9d060600080e317ba000c7b0800101c64e543a7818112da518421684091bd2193a0c0c00101c6096c0c081090002038c5ed800312da0ac4571874f108e0a1432591f30bd617c42f294871fc20cc45eb86a31392396447b86050076119c3f442858002038c5ed8ae3030225b43a78847050a0cdc2ca8bd4850b017c24a8e3117ad) (ReplayFast.packedGroup 6 0xaba1acc2bd00fa01dc086810506b234fc1a343598d2201ca1a6c6b90d62109401d85b901060d34341865f18950d36041804f22721f0435c85531196349c15786070c4907de13b95390f1501ce03985530f6e07da18bc7c10f1507de15e807385760c9c0008105021a01dc03e807306ea1f8433c8347272a07dc2568359056a4b6c1a68213062e0c4c157878b08a21ca4b1283a9074e14d49e544519be20b5c22887291c190d660008105021a01dc03e80730fc219e41a3832706ea4e540fb84ad0d4604241ac87e5253a108c92a44ad815616342c2435986b212b23f2c10923f20eaa256c4ad05af0dcc16b87e4904f1a84a7887490bfa1caa256c6df16bd0d36256834c8fc301cc1ba807d020a042400083270cf20d1c9ca81f7056a1f84351807d00ee04340828109253a108c48188b708ce0a946f189de8fc304b41d48dcb0cad07de02f823f0486005c49688af259e07dcaf488988cf30bfc039428f89d64ebc6d9407380fa01dc086810501a20a3c03983470d4635ec4268213115202ac039834700fa0344086810500ee0a3c3518d7b109a084c454808f02d6053c9ca8109000203cc15d832700be12043f081b311b647e425f88270cf2379c778834f1ffd21361008325054242bc8f647e1820a043403989e68f5b0a347b046d39f423b441468f5e8d8f49dc0bc45e398723ce2039c10d020a0a3c03e807705760004068811b005a029c109834100e611ec15a827929ba12e44b38424851f034403e8077021a0414084800105760ad496d828f120a046c01680ad0bc60d1c69f91f9109a1e2c22845e382920a3a26ed61f0bc50a3e6ee80d1051e17f45aa428f85760424082810d00ee01f41478001056a0d042fa80d1023600b496d84dd0d4201c497582012c7117d62c891330f15137615d8109020a043403b807d272a0a3c1a080d1023600b4193805f067e06ac4c58b0518fa56f440d87e0851f03441f4842508ce17bc2f4828f09b913f676b8ed50ac23b4226ec0d10682046c2fa802c876b353415e42bb876a137435b84210576479c15e42bb8aa61adc3d682ba876b137435b86b108420a64028800102120414086807d272a30641a38c6f080605ac84b84fd042604a4363802d1a7a029c05481ab1962095c63084670da624a44c5962b076931be60c834700fa041408484dd084201446ed8de11baa371c6e18d270d8e22a463783171b51379e6b08e7b044258440bc4de392de195a6f0c4c111b5376e0828c19021a279a6eac0010569306634884dd88424e0c15e842116be532426e83471b7630649c1829900a20c9c0848105021a01f415a88911bc2376c363831702d622a4157808f1b5202ac2338dd49bc313746eec10d020a279a6edc24306261b1a1acc31306b2084a413cca1104d375607989e70366236c28987690cf2375476444dd88424e0c15e834120aa1084a64829927060414086807d056a0abc21094c91b860d045af85bb00a2046c0168279014e23ec19f8213081213742d282f50cd534f60118d3d042537561a78f588cf319e41a78d099ef20bac79946799dba0bac76240cf8cf24cb406743d5871a0f523b4cb1b1a12343427587689b53000415a83a9025a09d40b58da9055d3736b0e8f66939b100c4e6876a9b9709d44544dc78c6a55b26dcd2f3090536a6b21956c9af70c4c0918e4f042535b60008d4da3ce0aca0ecc43f0b49073e0ec81cf042535163a28d9e9a3f0ccc68f4ab78902568422f8ab68b0b1a8c2c24c8d92161432280cc0d0c2214020ebc0d51a1637b20e5c1d70396084a5e8cbd1291d28060168123824628025d6cc8d175a57b269fc23f062e277a392c7330e4a1b1268bcae706522ba2603c339180d34562758cc49a0f345c59184eb1a290b7668382dc9a7b0c940d593c099fb340458c84eb19f92bee6338afb06762f5216ecb1b067633aa093cc511c790026093812300120b72698c60108ad348e19c83351601347619c833506562c9a687cee91fca02ec7e646bf8e921afa5c6c6c31c122e32683c339066a2cca300c6011a7d32ee30086311a9932c60388409122132866838d0f09123432643d47f15c532161758f38943b30045fd84891805281614c8a0e937b28144de8a1d19d131de6dd834698df1bdc5af4c61939236b25bacb7513f9317e1ce839119ed31466f98d80987730ec61f4c4ba90a0d1a610c6070c06349a60cd4c90ea21b0c5af89c9068d2e2e5c5878e9823037c001497f91f6257212dc25b19211d665758c3316c630dc3ac8c128a0325fc2804c0f960a59045ef49378d460b3a001c003126d302e19d8be88b1316442c4859913e92f662c885890be52e4ea73896696d31a8ca738b69059d2e362108e0c97174b6c8404003800631dc1998b0096eb0fa440d4b69888e259a5afc7270e3a1af2265ccb5099632ca5abd5ad1b012ce647d866a96574bc45dc4ab9872a34c24e2c9c518152a567a589398ac23d42312c553010618942d24555952a312c54a89390aa92ade25784c494eb237c2424a73978e2efc2448bc494e31aac47b482799d6342468688271635299e6388c6f09d62bea1daccb7196631ac5bd83b5190d28c63a78a3093db006c4f64211a6c20842278c5a909e124fe28b893e8233122408c45a78b4e2dd2071ce4101c5169e1c585a69457087485348178dba205a507ca0f09dd)) (q (ReplayFast.packedGroup 6 0x1d2413285831ea9099600b8e8f00ce01d615e80751e9615847a884bf096a3d14aec8f4c80eb33cc24b8d19072601d47a1411181ea0444106d67f0be21a8c9328f0e8223044407a827b022205c600b819f01ea0acc2f485ef0d021a2421a88cb04e220047aa8f170dbe0a241d48f4282230af43618f5701ea17a42f78111056603940b891751ea23a3c25f820d00663d120b8c0170d8617647048985166a2d641c593a91e861f3c3cb8265048a0abc8688b5b169a280c9e585491351044608882bc824309943cc830e822303d40b88e8f00ce044400b80691eae08340908749092e126c1d880e31e85125e87b8f5482431b0c9978e09130a2724395869d0d420482106c4bf096a3d147a685b3285e194c3ef881d0ce61b9424f412194de3cbc090841d09723d1c7a684c926625b0c27641219e963d447ab8f45098a16cca178121095e1f6c27a8791041a434424b411189d63d5c08887491e9615847a884bf096a3d147a685b3285e194c3ef881d0ce6127e1cc86f482233d5c9978e09130a272454a84bf096a3d147a6942f0ca61f643c69331093e3cbc08883da82e303d40b8827b898610ba0b8c0171d1e01a40cf80f50bde1abc2f4817104f60adc3f0867f1196203a3f0cacf21a22b4213dc5e904f61eb607282b284f71a2421a82711eaa581413d90f682e345d42608f5081eb03d45ee80f518d205c407a83f98a6a3d3a0b8c0f513fa1a844af817116061eb43a783f88f5b0ce465382230d424c2c2898ca90f5a3824648965f2ae648343e995fd15461e2414f8c9f087a126c65295b516f11eb634684b302e611ec33c8f0e8e4b4e6415e471787164512382c17323b903d64de80f51e9d138e0008ab081eb05c428980f5185e2bac61986a104464c2c61b8ac909c61b0c36085d90e9e306c2e98c3481eb05c428984e30d86176407a8b1919fa340435082230d821d3c3a48ce92cba340c68285d38c220e6eaf98713078903d627186c3265e26140b88e8f002e174c5a18705000217942f589c114f61a7435089131e96122c07a8b3b167a3b1c2a2843f0736520c20c4705968a43445a385431675174e27186c31d1e4cbc4c2817100d2174c00089c115821a842758abe8ba7174c6ad838b1e86077c1d885431b01174e27586c30566174c35086c10e92597437ad1791e85174e2ec8d95040e0e2c2cd8f431b0e077c96d87eb2665138e260817082e7425c82a84e109c6174ca5041718e2e19b44de817117ba329c634817322223d3c4fe868919563244b2f93a70cca1eb465241738e2e05c45ee819f194e257c4de85b502e600042f292d31d5e1a0434488c31956200428a890b194905ce38b85b502e226f42f98f4f100e27f20b8c9bd0e2e1c140b981711e9d0b0614b82b282e34e643508699222253f43a789c9000230bc67e8f0f048a081c74782c110f20e2c1e0806902e21f3ca5b8ab282e726f47a78705222226f438b866d02e630bc5fb8c33186a1a846a88c37183618449d386f5186248c45b141738e0a1c5c78789bd0cda3d440b98b43168a1584160874916622d1c8be922704750b0658c8725222253f436286591392318418086a11652095482a801d167e0a847a3956909923cbc7a682c1095e37c459641738e2e26f4747866d02e61f846cf8d011ab60e2c3a2948107911f864de8a948e0b26f438b86b50d5e3d3c38280010bca154c3f08c2f17ee30cc21a8a630fc64f04609909b18120b047eb85611fa51f8600087e08e0b3d3c2da85f3109a1f943828b450c221a245a347058b923d1c40384bb11261c147a648078b92201a449c4eb1b2a184434489aa909b16d42f985c91e9e30bc403c4bb08f51f962da85f30b965712321c6110c851f867478f511e9615845a1806915811c5e4de87171e9d1ede2eb86c08f5b48c41d84717937a26149e58f571ea23d5437391751b4119e62e485f28cbf224c74e462595ee2bd45798aef15d21844114861f2b3d175e3a782bc8b733d841768fb08b132b2c81f42e182460b8229acafb1a46321a1dfc79518810e6e46f847e851f358c436828f1cf50db636f836c869b0d346af839b174901ce0398369877e0ace6ea82b28577446c241407380e6022c000810d020a58dca43961b06d21a8c1a082bb0d121d2494e83e3112a14d40b592ab100e4de229ac5bd095e283c262854713cd0aee1b4834100e6022c08681052c6e521cb0d82bb025a080446242bb80e6391c039808b00020ad41b483410d464e540868105021258dca43961b0576283c01d8d65005a396c4d39485055e0d8c9c442bb868214d464f846d0576279a2a0d4d513cd0da61a382ff00e658dc0458105021a000415a8541068e53c438b87490d22521cb0d88c51cbe0abc44a836916a915061a382ff00e6391c1a3807301164e5400082b5021258dca43961b064e4b6c2c48a0f007600b402680710a8211443698d552a5a052459583911ece5874a4a458980e60d1c0458001056a4e5408494872c3614d42c486a1007253822c4c3270a8327f40a485408a6b4b6c36984dd16ae162422c44ff88da119c27f8a40895b1b5c6dd43599b0239ac6a9434d871e0e345de42bb83922312039c2bb00e60d64000834d056511467d787ad1da90d6615a807305761ae421285b90d6e1ac414b80f706b23084152858d0bae29a21acc0730d720af408283591aca) (q (ReplayFast.packedGroup 6 0x6d695e82bc833f45f43e8882b0f9a20a430886432be61584940412d8bb225044a28c2518b2316c1c582212b5e18443e787cd2be6204441487190e26187c30e861b0c421ee41e28c4917de19c4337851325b61e0c1fb841d103e131424c820e811b14d47a7806715c603d45ea946117b61a849858beb17ce088c2f889190bd24b9c3e9883717be02343368435274e205c5f2408d97ce1a849858beb17be0fa4704948b17ca4bfcb4281e680cf03d4033808d1e9e3c3c29a801701761b0c88894fd0d4636ec159967f049e0a8415382bd050a0a1c08589d3085a10bc0c484b7286a2f42046c0671e9e023405dcd1d01762c5c1978b1481770cec1998ce0811b1a8c033808d01ea3d3c32f823f0bd217c42f78e1b057a16348a780bb101e200436f8faf0752048679282891ec102ee70489851b76197c11f82b30b1a093c1538285050e042c4e981892a0d02361fc806781ea02347879265011a1b0c03380f50176048484b40bba446206a046c19f01ea17a42f885ef0bb2019c29a80bb0d5e1ad4096808d18e225546398c670d0210d42cd860118da08ec15e412d833e19fc4b681b4811b04b405d866d00ce14d40cf80f50bd217c42f785d9011a22cc5878b0116224e9c2cd8b0b160e242cb218800811b04b405d808d00ce14d407a85e90be217bc0cf868103ee04444b682bd056610d413880e50f1507de275866d0bb20c3c6638c9712d64e9c2cd8cc1065632e2096c0bb0d5e019c0cf80f50bd217bc4b8812d03e719fc0dac265101d04b603380f50a6a2c3404680bb19a217c464c822118fe333c4b885e9086a0834263931f025a1b7c64540bb80ce14d407a85f10bb2382405d8a6718e231cc633859b057a4af463640bb9c1202340338535033e03d42f485f10bde176405d88b3161a2c3c5808afd045256bc2cd87cf0f962c1c3da87a3036a280c40786990d4207cc5848af92a8e4bec0788aff048a09dc15741b58be22c3c29a8b01161a08a4ad787cf0f6a17642cd8b0715fa22cc582968516120af424d92a307620afc81f40bb80ce02ec3a486c10d42265c40d412d993231fc66182212b5e1f3c3da9547036a4bec9518c8b18c6091415f81f681770234033853501ea17c42ec82bd06720c3c09684eb01750ce62f885e9130a224415e8e09033e17bc0888a630566039415783390b4a54440fc816907b3233c087412d8be204b466743398b3209dc16f8a2c825b17a42f88c9918fe0884ad787cf0f6a083409682bc841b334466184ed02222024ae287df0c1a43dc1ef83e9119104b60da92fb2546318c12282bf01ca571481f90f7092a0ec2046c0670a6a067c07a85e90be217bc2ec86a30aee0834046866d0d6a04ac340868913ee09c4300812d161a2c3c5808b11274e166c5858b070657242c46f8800825b15dc15e830f047604b2187cd15199d04b609684eb192e166c65c423b91be0a7a096ccd1193208841c7823b0d921c4c36586cd2be63324645812d21ed08ee44283d907c243da106ca6718e231cc63396150b3631b2046c577033e03d42f785e90d46382440780670a6a17c42ec808d161a2c3c5808b11045256bc2cd87d3160e1f2458282bd09360a7c56a8431087a4754585412da7364b8452c408d8aee067c07a85ef0bd21a8c704880f00ce17c415e808d199e13ac662812d1b5d023607a85f100ce15dc15e808d09d6083205dc0bb0565083629a82b3033e17bc2f486a31c12203c2ec812d017702ec663412d81ca38244c285ef02d6426c9559097251204b43b5909d04ee0dc497189cd23ae031c2c440bb81ca325c657917d071e166c24a87d319722dfc3c491c92b6a3302046c0f50be20af42bb819f01ea17bc2f486a31c12203c2f88067011a15ecae282c521ed023615980f319a232641c7853501ea0a5c072808d21ee0fa424a8427076216243f78fcb1fba031c05d8ee2811b3f8c1d8812d03b6566203ace4d08d5019e07a820d00ce01d436194fd22223c3c15e82b30b1a0a9c046823b162e0cbc58a8dbb164a0e4c3328285a87a0c6c096423b86760ccc6798ce109d60a14677408d80ce01d415e8f0f222253f419a832b06722c9c59b8dbb14420e64308823a80eb019c07a85d9033e01d4336808d061e2c845918b170e8a08a43448b250b060e4c1e3959f0f9a1c4c9db430f86760ccc6798ce109d604ac677408d80ea067c07a8067066a0cac19c808d166e1a2451083990c2257147b3914f061e0ea203ac5d900ce03d44c28e09093e0f945908b23162e0cbc1148b151b762c942c18393078e01d4acf43e586760ccc0ba8cf319ea33842758dbb19de33dcb0a92890c2233b41f284cc893f3824033833506720cac4c28b271b7628841cc8b370c220af44c28e092b8a36ec11dcf67056616341d883a9287a039411681a3135d05c68be87cd10520e4c11d856124a1019e03380f504f605c4033412b8bde15dc8308daf213604ac84b8a51278218bc187c6df1001099646582b2824312dc217407580ea1f42088d055294201c203ac82b0e26190c2b0922e80cf044407a86c30be238247ab82650d821a8468385ef002e23ec34c89851392176415e82b301ca019c5908b17162a2c7c2cd8159163a048412284830c120aba033c6c31d1e019c07a85f1002e04447ab82650d821a8403a830f152a144c2a18768861f265c68642658be2) (ReplayFast.packedGroup 6 0x2fca0dac1b503d1099620e81f7897211ea0f4d0f703d2125a0dac0670d2238242ec80d907d205240da84c7291613b440487930fbe2184b4281f7067635dc6b78bab1ae6184430f839d0a3221520fbc3e900ce0b940fb8eb11ff659147f341f78c22183c33e83df1fd106d603380d9036a18440fb833b1aed07de03380d9036a1844307806702922f3c10b8dcf02a60c741f485ef0d220b9409b814b084e0fdc0fb820d12ce23ec6b886132b5e1f3c3e988110f120994289852b1e7a374a132c4c508da126433480a109b2285c34d8d2e841b16642218609095e58148cd84c483ef0fa42138463096a2f4446483df0fbe207433e8f56836b05240da833b02ee2eac19983e90d220b9475b8ebf0b660f7c37887df1d52207417c867d073a3ad20dac14907d217a42f7869105ca06d44868eb11ff63f9caed86510caa194c2d28fd91fe643bc25a82f0836b0fa434882e51d623fec7f395db2c8a16cc32a87df1fb2207417c867d073a3f8a0cdc6111d4505d6322885328190366033940500ce08340ba819b01b230bc350895d1a360524a66909b057e1d620cdcaf509d6313c350895d18ba30346139451299a4a2484d83c7182e352c62a82bf0f96066c84f40d980ce03640da895c81b303643ca820d15da07a60bb8ea281b317640ba806704ca07dc57b83e90c22109c14383f715de21ac244861f01b207a431f84950a362b4a0fbc26502ea083411184eb02ee019c1f48e99084e15840fb828884cb05d4106806704ca0c3c57b91ab02922b4a187c48f02ee3a620bac067280a30cc61f820d15e605dc033817504ca316434881491d3226147048b6b0aaa0ca4629830f0657184439e8964865314ac3d741758bb2083462c83e900ce05d4187cc5b050b265c4ae417580ce05245b58af302ea18441ce82851892187cacf8c24850b0a1c033420d80ce501403385d9041a0a145758223185e30d4350874312ba30dc60d819f8726067a142c20d186509961428a9a841b22d4106830f04ca10745498067188230ec49986a108f609ec4ae92eb096257d44ce8fec84cb0c3c0338427188230ec350826512ba0efa187c20d07d2019c142830f15ea0a1c57784891e950c3e033828509d6088c0338f4b0ac2159c143869102924cbc1448949189e2db4413948b18ba31541ce95b5184e49641e142898d224cbc0a48489126a31145b38827291631346238611073a48ac60f4287884e07de85e95e903ed0a1654e8a79044613ac54b86a10d2205241f4895d29162a0454f8a99073a146c308922b151d083645a820d187d09ee4ca8e0c84cb100cafa8fee841b0fa474784271536250c0338dfb1e8a07dc1068eff291e41548b280e5058a222c413909b092a55c4107c2f91e850836160857883ef265414f8407088207ce0a58e0083df145497f893b105e07bc410917e8257040c39840f5a22253f436289c90d3e23eca5082770f15019e03380f5011b09ec361406780ce03d42ec85ef0be217a4046812b1c3607dc0f98c0112462b946018223041a1abc107880f0c3223d450e95c0841f17642f785f1041a300c57289231c3617a460286110e1a2fec5fa9643099e20044858bfe841b300c57289851c122fc45fa8dbb139230143088393099e1c348a28bff17f6144c94f8bf883e707dc0958e1b011a03d42f485f10bde176403382710d46540c10681f3041e2bcc57a8ae915ee0e2c38b95a90a36123c576826515a5083e19b820f184e30a41cc86110e1a407c60e8c1f057a501c1d8420d80ce07dc138812b011a03d42f889851c1236ec1064271980e345a106c5b906ea22441d8820d15e62bd457495a9091e2bb4132c49b14f1083619b8c27041a30a2107cc5918b608363088fae83ef04ac7a74171813e04b615295488257023407a85f100ce04b40958c0115ca2fc4275817717fa585450e8e98825717a42f885ef0bb205c435a812b115e2bcc57a8ae907164b343e8882b13ee1a243408af7041a190a095cc07066e0ef409583d282e317c42ec89851c1205c45798af515d20ca41c592cd15ce1f346dd89c910522bdc31292dd15da197457841718be2301c0bb833707a6309c6129615183e122474c412d811a03d42f88067025a05c4601868921a230120b8c12d0d12083c096866d011a03d42f8806703ee2bd4574817115ed07de107812d0d6a1abc33680f50bd217c42f7806709d607dc4a48c2718ba313c21a93a718aa242c95f82010416180490741f7841e04b4336808d0bb2019c07a827104ca30a42cd8c4d129a088c2f788e303ed09c61e98171079d099630884c11fee15847f7420f825a19b404680f50be217640338af318b23094107868918b5083e110838b0c221bbc38995f2841b123c2448a7915da2bbc21f823a825b4cbc704808d01ea17a42f885ef0bb2019c09688af15ca2bcc57a8ae90e8e0e2c114819f15ee203c4cb8aec825b382407a85f10bb2019c0968c0118062fd4275859b17fa5a145fd412d80ce04b43a486c1036b1a844cb8c3a825b38244c2808d01ea17c40338891025a088c275820d184e514462e8c4f22fa1f4c41b8789036a083c97f8c411c463152107c5552c16126c1f48b6d291656d462a41b58be206d2106ce09130a17640fb83d318520e643089685183e1224266915b0a36308c9188b6083ef17c443885d90716166c0cf83cf189a)))) (q (q (ReplayFast.packedGroup 6 0xd7619c82b300ce0a3c183811f007a38240078369057a042c18d96a300ae346c0e2835c8637093c18d89cf126d0d762c684972d460fa4a9e4339851e003c0cd80d900ce1a447048985002e0da417c803d03b604dc1398a190672027c8458377005a042c19984610a860d7403783a28673005c4c28e0907a209ce0ed813705f2172c2c68339007a0acc15e8273018200b402d824f0747109c68d427383b62484a9e82731b76096219cc5b7286a12e419c85f2851f0364007828f065313742c6830fab8a23bc1468e8504ba3b02147c0670d2203640cd800f07460a3c03382cd00ce1a4403382f9130a16dc033858d048228641f48bd90be638ec4bf85c9097212fc0a4847b0a1a0c3c56e8328851f0e8c1ef828f00cd0f7e06c85b7101622ea1e8c2b3057a039415743a381b2019c1d18e090b8a16d417d868307a2090430185a487a3171439788bb0552546c89143a381b2003c1d183d10b1a2eba1e8c46b02ee2cea1d1c06701b2066c00783a306d217a41478241059a2004303868e859b0be4172858d059a09748788efd28aa3c4a147c69108d60b9417c83d11796576c32a8977051d0f4676e89731e590e8e2db90b7083a0e8c2c684bf06650e8e235963102ee39c470692db056d0cceae7856106533a7c12e8f0c863b076c01e8273075a080408e888b092d0c3e275833b1a3d0b367498e851d4a581c746428f9dba3b2ca2a8ec4850f16b42d88ff8847b1a44033423b9c120acc15e8103055d075e30186071001003e007805da80a019a007c05d03360364033800f04761a440b6803d01aa3a3c0688369060e047c11e809f005a0a1c5ec882503ae5712143c04306d20a1c142914101e61634ae288c111910a1e01e892128ae282c02c8426847b03541438307023e38240b6803d01aa17a411e8285059908f608f816d007a0f9449081d105660af424b80e5135d08ee25f8a9482db394c7aa40d596aa1c9c4ae400f80ba0364033800f047605b411e828f07c62f640ed803d21164f7c0728e3b013e0354033830506d2163408595d30236233c672952d00de2ada147c1db007a027c06a830507c108f60b6823b03b600f40078067060a0be402e80d9026e08f4143c1d71ea908f61d1832882db08ec0ed800f00ce0c144c2819b01b216dc25f830f0b9617cc1f4831d06ee248404f816c8477003c033830505f2017406c82e52c0a1634ae28ec714323a3c7ab8f2f006219540eb831d219623220ebcb450c222d1a007c067060a38244c282f90dca0e941d093cb12ba36ec35084b5001e00f44cb81d6801f0b94b02858d22363b1c7478f571e5e3d247a68eff00620a2411e83d1012a045c022800e841b043c15e405d80ce0174a02419f82460b8a02ec0670d220834147823b033613ac033814b02923d544f0819f0d42522c27d805d1ea20af40688e53096a030443e405d81b2066c275823b041a019c1478f55033e052409b814b17b20be4199805d27be027c84587c1021633920cfcd970c22365202ec06701b2066c147820d1eaa08ec4f082f9066604dc0a4814b1c1226142ec84eb044621c414382b304e61f0410082af1a2601740888d97033e081a199c2e52c0a16346b483de841b0a3c11d819b01b2019c2f48e0906d2052c0a481371eaa0ccc06883071ca61254166820d013e422c295802d0216109c037836303610b3624b82cd17463d0a24bc2b30f8251f4157449587ca0fe604f80d487cb0344b0280d312420acc46b810b14ba0abc4d794a0866704dc0a4814b05f20ccc1d183e1826e05240a583690482083429583e12116027c016842700b234a452e43df91920f7c3ef8f5726523cba1f0c241075a0a1c2c682b3057a00b413b95990de61162106c24104190e8e2f78e09130a581400b820d096a466c19cc60b06710836106846286670be40a485ef130a0ca412082b3075a0ccc13b84b506732ce44b343338b1a0c3a194c9852c0a2484139428f930a08ec0cd80d906d2019c1998329060e17a40a484bf051e3d44166856117463f7a199c5b70bb213ac11185f30b92270c25c873b08f6355c6cb819f833e3652194c06705f2010411d85e9063a1a8c6898a172a3608040a483ad04ea05b218ec5e903360364033828f82920fa425f830f22460964a9e82a12c0908ee0cd806712ba1d2434587270d3a1a84351914b0e06144c0ef814b0a8622540eb960504824bcc15e8df3051e17bc11d430f9272574a0ebc36901a6042c0eb42f18142118a143c3ad057a0acc13a80c12c0906d601e8e008337019ca02819b1686019c34881b503362d6c27988090fbe2d6430882871d463ef4b228f76850f0fa45a64285857a06f615980e5092906d6033895d03361c9c34593cb0a862d320cdc0d900ce06d40de8285067635d4142833b1aee05dc0cd42859b3e3d540f4c6111b4106f6348898512ba1d2434f86a10be646b462841b580ce03640da828503d206f419d8d74837b375c0a48bcd073a085c348813702960a1c289852b1ba2065c0de90db0f9a47846ba428794da48b4106c3e9098a109c23680a1005a102c203820d10c612a44b34285836a019c1428dbc836b03640da8db1050e0cec1998d20850f019c34889850bde17a40da8285050e3d52144c67d0afa19da143c7490dca1a449e58cd5112a144c9e78375074236dc6a38d6707461b3c72e87450516) (ReplayFast.packedGroup 6 0x83a09fc13f00060da403381b505660a8caf882b3054a005c15e874f0bd6574c52384830c12026488d413f80060da403381b503ee22ec09f823105660a8c0a183a7028235aa09fc2b3054a000c00b82bd0bd617940a1813e836b0acc01e82330002220c11880e5011a06d2119c2b3057a03b4845820f8c960aba0fbc30f02d9057e2e48dd882bb1d0c119408d9c1216d4a904067811a000c1b4910b00ce172c28f805c827f0e9c1d88277140504e67918ed305163e9a06fc4b508d9019e001806711060172033c00305660da42f882bd224e08c407280672b32233c1e884c31c11019e0018017027e17c415e82b30bd217640af8067001e580406f400fa24e05840728231001e049206fd1cd196a32b4649859b1965019e2f882b30bde0af42f4912702de037c03383d10e420572033c2b3057a0394118912706d2233c194806702ba1d241d883a9027235aa0aec01702b9057e89381610462116c200413f8566057c8fa9153224e064439786a7023e0af40fd85ed055e1aac0a58277005a04fc72841b5919e0f42033c369060a019c70488cf055d05760ae820913ee234c317814b84f20aba06fc8c92b8a03cc74788c1008a3bfa007c00f084d019e45d82cd061d003e2e4841b1b8e120c05582ae8007019ca0280df0006003c7a78b0317ba0cec64840df8be2003c4b6800300ce052c20e81b504f6037c0018f9b00ce06d40a5841d001e25b413d85f1000607dc107945906763d3a107c00f07d232d20fbcb0d25f22c3a0dac0031f36003c2f8814b083a0adc96d83e92c55052e0da85f10296003c4b6800300ce109c7a79165291e415424182bd181e0b1421f8b92836b003c00184610be217bc15e8bdf001e2f9c5f4874312da019c1428f9b16ba079c4ca829f086210fc21e897f17ca2fac46a925f23a9065696d82b28297000c0ca806704ca17c4107814b0479065600782650be21184213840301bf079c7cd40d5818e284a001c00f00ce000c2db80d513fa1a8434886c10e9e17cc2e481f681ab000c007826516e901762f882bc8007019c00781b513fa1a84159805d059e3044001824f128e5aa40ca8c0e80bb019c00781b513fa1a84159805d17b203542e58111049e037c2098947193e0656220827281ab019c007869113fa0acc15e80e51c12131c4b68369055e327c06a819517b9035634880d52b3211b4108c4b526f1035607280d50216027ca0580c700de3394abc41b5836a017418d82110297019c213905504ae016c1ae800f12da1a444c282bd2b32539c4b3860b02962da4607431b884e06d402e800f12da019c3488e09059e000c2f48a190af6059c16882090836259c83c860907a10b3e830800284e7052c16741b580ba003c033842704e606d4a30840303ce3d2a139c05d042208f6033842720aa523c14b825700b60d74007896d0d22261415e80f32b32343ca7389670c16052c49b8b69089a58aa108c06700ba083e21390550d462574a47825706ba0da43488985057a042c01e831d06360c1a0dad5c5119216c41728e8f107e1f7c40e86911eae0a2499686e9041e3cba0cad5c5119216c47478eff1e8e00cc9b290b081ab027c0da405d801e019c32685f1032a27f2007c067280a0174007806701aa0d747a7812104e657ea06ac3df0b6e0174007806708c21a4470480d50be6172415e80f313f23e6a06ac067001e0f7c06a95fb0482118402e841d1f36084413d83e084230adc96d855481ab003c1ef84610b6e017401f823d130a382406a8bd903fe50a42f993cb0b2e172415e80f3018227e45388feb0a0240aa06ac23d1c12003c1ef846101aa017420e83d1130a0f7c01f8067013e08449e583a5293908461ef803f00ba003c1f494571716559c1df40d587be00fc2db805d001e019c15980d502420a9425f821109060efc1f485f30292172484580f314ee27e480b44618cbe3d3a200c401084d0f7e007806707be0d7423086c3060a0482230c3df06ba003cafd800f00ce0f7c1ae8f4f00ba0484139c691047e2614704827287bf003c02e83de87cb076c06943bf877e582c81543e187d2582a1efcf4f0cbe0af40798e9d1ee63ebcab18f0a84a718d41ef405d80ce501402e80010aa6003c03385f10bca17ac4c9859907c2094cafd914314290f861ae95fa84a7019c0008553132617ac2f285f100ba003c2cc8f4f2bf6197c4fa8c2a80bb01743a780010aa6019c2f285eb1326192c2cc8691130a2724129412182423eba1efc0f1055d0e8e91f85a480eb01d4b02435d85420aca19cc48305650b8e1f4814901a5003e0338691001d094e0008253060e04dc0a4814b05c645045db837084a700040a4814b2726034c84584471091003e00786c30be21d3c70489851392346c033869104a50a3e12a828f04ee59ca199ca1508cd094e00786c30be21d3c36086a1185e1a7470489851392019c000855313261794997825306660c1c09b814902960b8c14795c502da422c4c743339c12261403380010aa61b0c4c9932f0e9e27242f281370292052c1d6828f062f0acc13b8316851f00046d68255290609dcb0242538e9e1b0435086c30be2265c628400f847a003a0cdc9ff1d45003e00786c281b30a84129400f80ce1a44033833901aa0a3c007819b01b238241ae83d105660e8c0ee833287470c1c06888ef17460b5413b896714c9)) (q (ReplayFast.packedGroup 6 0x3e7a287c7290a1d098e7a58e9904c63e7a1ddd2d50c1e40fc1dd89be8af7101453a426584ca15ea04cc5eb01311916505899a8197298406543998732323a204c6a9081107f629781fc82971d04b4c40e981d2052a156c6030559190e1218a5e8c7f154c0008a2e8c4b154c00089748c43154c00089488c3b08fc566461b8db6243a04cc74f0131185e38883708a6314c44c8461399a2332428c8b828c1f51c481f460d880e13ca305d45d154e1c5455544618402082423045e1920a078a2eec3970b4e0dfc5cb45c398ea2dcc28d8c708b7f004c9ea45b9825a1caa1ccc38b06fe0e6469d445ba7ce541a16dc11f28e2116c16d43bf877e56f2190c265064116865bb8b83170a11f454143d987b21caa2cdcdb904a516262d38ce30bc2319a156c2ad29ad0bb67a58fa305da3d7a2c1c425085e01448a8457d844e2a122bcc12305b515dea5884e0881310242704567a0f2120431884188aab2ee45da84eb15b11136241948f0899153624a88df20f115264c490788a772624242451f802e24ba280c039031e0212279c495090913661dd82da899b00b424a8dde897b0eac1dd821312521caa257c4c52afe12ba105c1d1041512de36f836e89571514824444d890211fc07795de86cf0c4c18a8367058e084a1c4c7ab089a2ae41a483890f5512a66ae8da3072a2eea24fcda31b4212246c744978c421c6a24ac0eb12b111ae81d8d82879708c4070810e843f087c1e542dfa85e16cc96c41d585be3d7a0e4c1d50392084a230c0ad109d116e33392e286cf084c1b382e088a722a4192444d90b2357a221d2bd177d10de0d2850a88270bd49d0417f80d205fa200cea51f76098478943e1868a01ca16fcc851f45002600482de87bf4b6c82a825287b3181c1b2861713a90efe2ee8d33174d0e8e5dc848b17650d36229834d1aee0e745d5434d87260e445e740a381462792194c9ad07450c764e7928e8637047c4e8428f86360a3c56b431b8722335a187c5bf17b9096e532825a859f1d3c6b641f783ee2f543be8bda859b33446bb83791a9d0b166c78ac509163682147c39315c104fe1b2813e85172e0c541848b16f90a163a780010aa628c44e8427b82d209ea11ec23d17cd09ee077958284f30d343eb4273a67e395ca054271946a356a132c2090cad08f62458be083ef07dc614838b180908ee6598cad09162a92105c135038a01bc01641fd8956509a0fbc39907262fd20c8c51b136902ee50c807480ab10640f58055087e41e203ac0bb04e22fc2007d65703d5000e03a800f0416000a0aed05504a205ac2e188a880eb01d40ae82bd0566064400182352476049493080af0a4614ec402415d801e10ba03ac00300ea003e001875103fa07dc001819102ba0004a6c91d1181e034c007423380021d4c8bd94c301a5082e10586c2801f4454007420b897a59c20c8c0030ea206440fed1b905790646001875111da000caca8003272a4bf40fd81f923a207f40c88751144e0af42f282b3052e03dc1b483b1075a264c1a9888b04ee1e2c68d828e83fb000c0fb82b3272a4bf48e881f901a613740b682a10af627120fbce6d00050646001875102ba4e541da415d8be2000c0add395057904fe30386e282730acc092c0e50cb503d685d82bc80eb0acc033c75323cd003eb508e868007000c09e800f29fa1b0c00180750322449c1598dc300ce0c141d383b10e921a1c07a4067801e53f4001807503220acc6e186c3097653948258231110644440ae813f00ce442c1b7813907a2318482a874912b6043c118910b024a5b0421680c10142582c288815a827304e40c8c2bd02bb003c48f40ed8c520004b60928e801f03b40018075057a08c4007810e82b730cc61a8b6302ba30c2007c00301da064415e912702c208c409f8075221607f4007808d02be1212007c00301da064415e94e511065a8c713815b2b72003c159415b80ce000c0768191057a08c4060812511c2250c893816102b601d406883750b4207dc22f843d127a12bc262866d0d1210dc4a641f788c641e42608e08832306440018075046207dc08741fd83b603444a941f78322000c118806703ee275c0608c2a83ef06440018883224e05844db94e52d4607dc0768427098608ea0fbc191027304e400141b584821de20c8c0ed057904fe0fe820b032103b6000855300060da432580ed251a07dc12782b281db000c0338075027e192c2f88001036a03b482a848517ba58c4107ca91185a122c61941b58006019c03a813f0c960da400085530bca17c407681f72942006c4cc413f8c960da400085530bd617c40da813f0c120ccc615413f848200f404f933f114a266209cc23111060da41ec807583f645b2033c003027a0acc09c80030d863c3c150911129fa019c1b4910b00ea0af4a728883209631841b98749075a2e643324075856604e478782a1048a4444a7e806706d200043a7939913923184350948300ea083a09cc0030566005c0338369221604fc12285cb229e0a8428f9317057a06442f5822b03ee006c00e805b049e520c038820f25b657ec51496312d660ccc5268db50886218c09c84c90a9a364c2458abe841f32446538c7919460cbc9b1883883ef1d3cb518c61227e26141a982fc827f000c03380ed027a04fa0dac74f0bca244c3bc86c081db03b4000808d07a103b615982bd01da) (q (ReplayFast.packedGroup 6 0xf021b9c00106e50b46046896f021a4bf405381050212000416883e102da0cfc1b9d62b1e950cfe4ca848485a3029c0468109008601cc0b68c6a81d301cc7a740a780860414086808d0b7217742e292fd18a201dc193932f023625bc03e802d014e30ec7048e0d01d2010c046810d25fa0424b18881a81d3010c0008372814f0c9c704932f12de4e340538447067e1c7c18f82dd05a203a44b345dda55627122e2c327011a010c0848001138a303c16e86a32bf611442c682f9063d16e604680430b71170e084807d12ce180432d45b98d220b722a0c68114e9111e7048985265e25e44e4833e86e739ec19d8d60865b4aec2dc42dd85ba3074576833717f10c1e4818b52811b0da41b982b3052e03dc0868105023600e40468043140a04242338447060e521c05288c4860f00e4159829701ee010c502810908ce111c039832d020a01dc01680ab0bd2259c34783071c120b446e2437385660a5c07b8039008601cc086810502360cb40468a0502120c1417c846d03be150c29583ad08ce4f0c22395e1130a0dca223c00117b2111c03b802c865b010c502810d020a04241b48540811b010c502810502124b6c242942d23e61714316808d00fa01dc2d38b8d0d221cbc47b87212372010c2e1802d002e22bc4938923065a11b47a794892bd1170e01484348b4f010c039408d808601cc0828485000202322cbc5971ace08845a645978452211a2c7c88f01a116261fd96850c62238c31685ef122115d604580028a77148c25187850aea1c9ca62450799522a8c2478ca68a0b005400e80868a030144280431986320952123ccdd048e34aa257c6071c5d127664a8489193504ae021812a88ab01b48948e0285034f446c34081975a02045cf41c981a223420a2c607050104ce11681e3026605140e4440b8b6e0fd21cbc3911ac10e166ad839117710e066ae8bbb1b360ffc6d1437b8d424a721a8d4fb19350206244808106a22e741bc8ba886a30e141c88d34858f169c2ee83810b1104fe4df813f0e550aee9a58c9c84f7469c67541c983be261c0e440e390ca1062054c0a901c60b1a12fc5970b1e17ca11cd60506a2097c22a423185760f7a070c0e1072d05be70c9026828308fc02d802c825f04bc1b540e38a0e115a040cc9516fa0dec644407b855236aa021c13d00f60424a72807b0212000c13d849d084e02040688369046201ec0c389cf11a6102c82a86f3028237b408181430e6a10bc35c84af0a86010c035c0e30471010e13d8369046201ec04080d1030e273c469804302de03cc03544af82361314282846280d73d640358e90893b02040688187046201ec1b489cf11a6010c081814102861cd40c986ab093a0c9c057827b02de000407982b30b8619e429d83e30d72255c2fd92db081e12ba2fdc6a9144514ee6b2853a8b872e6412d86d70bf514ee03d80af02861a7c04080d104f605bc00080f30cf2575c82a853b144635542e187471a891a7e60d8bf718662d8c3a39554895f07ac24191c908be12ba33ccfff00d63aca2ffc0e116f20e5e1c68c9086ef1a244ab41a7973244bc12d40e187160e5c5d2408180f60424040409d9a2236946864081800601ec081807b04620204009809d02864ce439a408180f60ddc0a193dd0a86293c33c407b8dea034407086f50de208c4441869f00f603440d383bd17da281c05384dd0152020413d89da834f1a7c37888830dea034400081a70bfe058443984bb221e1cbc399865707a117fe0a186f111061a7c04082b3046201ec37a80d106d22fb43868023034e09ec00095690e2a06142ff84c120864984236962a8e2b000436984dd0156119c9ca8b568bff0344469827b04620da4159865713b213742338c6a834f050c378823111061a7c03d86f501a20da45f682b304f606144e3865713b2069c26e846725aa31aa11cc5ff04711bd634f86f5020a1c461b489c68e1b159c05583de8d9b000436646f58286475c1d382b3034e0a5c07b46f1831e1a7a1c0cc8307022dda377c54b095d1b8e2fe8b528dbb10d426246dba3ba0abc129955a8d9b43cc5ab45dd8bba1622282c0a90a0a218a33bc4c30d8509ee366827b0986000404086770d851b3613d80028d8b4c3444d46a786d2084a160c2c101ed072e1b481ca84f704f413d43cb8b5616a47de427b831e1a9c068814104f60fa41e5818704621aae1b48dec84f7130c25f86a7031e03441e580af028204c446b9261028608c4000943504f61b143e3873503261c2407186ab1ebd09ee0c786a701a20f2ca1a84c3097e49840a180010e120acc2418a2304f617fc7af46c5831e1a9c06883cb286a130c25f8709015e050409888d724c2050c118800103aa0da439a81930d570c9c15984830d53170c6aa87450e82368a353c4bf0286130c33c45c39aaa5554595427b864e170c638886d18cd05ce0b9827a8d4b4c3488d82830dba142233cd32b0cf20e9a34fc2310d331eb40874683851a3b6206cc4dd01b2392233ec3b1074e150c33cc6d7279519de2db8679141d184e6668612834f06ac0d346738a32146c6294671a1720c543ff45d18ba2106a074c0e9056519be2f89382894f008c253887c8cd34aac35246679a123d622ffcc5f0bfd13661c9922e87b713641ed465f838e053232ec011003a183232dc46100e103e606e80f88caf28e4469460f84be) (ReplayFast.packedGroup 6 0x8fc630874909be50f44d7800881470c9c0218077011a0f6c1b480bb07c201d4a788425014502ee02183db05660da4193810d020a01dc03e808d03560b5c15294050d861a0403a80bb0b0a0d9c17042d783560c9c046800129fa0f420d5c043064e023418c80010b1a0c9c04681ab280a010c0848420835701f402183db00ee0434082832713a600b415982510002163408495dd011a06ac4d780ad05ae38543468ab4884b0c9c3a483e118c2168c03a44218a6a0ea426e43e18d463542051c04306d20434082807700fa0004a78882707a2028c5f643db864e08fc1218017115e24b450c8e608633501403a40f5808603d2051cd0b01450c06393871f06020c6218ac71f062a0f6a1c6d11129fa31821b9c11f0486010c50481d315950d9e011801304ea27ca1a7c5c9083a17ca0c7c18f00e50cfe04684212ca90c8604682bc825704ac22d431f8d461afa183c1db02565192043c08700860222168d6c7141d0a2e08289ea84d300dca3d897d020e272a133c71f11f10996068830683c703444818b54839316dc4d941a183c606840e441d9956a1c020bdc3e90c52100c212847f29ba17b42f381d882f30e341c5806282ab0d9c004414f8b16161c70f4145a1664c3495b40558002154c32685b7083a172433085a50c02136c20c805526bd046600085530d66155c51883a881ff587431d868281af010c15e406380c62b5402180ff0579019e344829d2155018e5bc80671706035c4738b5d16ee0cec5bd8063023200ac43684eb0a2633345bf84a3102e0fa420486dc80c7019c5c1822301fe2e1406b8b8716ba1cfc5bb80bd0fa61ddc19d8b7900c62a0c2d0848f00d242d4275814f16f904665bc80ff170a035c0338b8300c612245be814501ce414c66640ff96f2018c3d340d796f2239c2fe86892796150c5bd40bd86760f22033c0670565025e289967080cf2de49ca9173170a17c40334095864e15d2031cb7911ce018c3d48b8480c718e45c28063017a2e1439080431506035c5be848d22420252031c09715aa018c39094c316f502f656a806301fe02f45be40ff95aa2d740319395150601a42ec918316ed02560318ad500862a0c06e8b83170a1d0c30c80950a26025c2ec86470232216c05787f908ea10c49348b7a812f010c6b282b6812b018c56a8b5d17061d0c0218a83044e1864b5a93ab219e17646b28b7080c72e0c07f8b85012a2a0c2478062812b02545bc4063970a18644738b79012a2a0c0318b7f16f60fa404b86330c5e359421a85d9291605e49d54097970a2de404a8a8300c62dfc5bd87370e521cbc5b880972206144c4a58ccd102e128c2bb40978e86088c30c88e911ca20bc41a883b02f61e8c3ba882b0c8e025c99140ff91ce1ea45bc40d78c5218d405e8b83215a2a0c021809515a9018e2758062817b1c8405e91b9150502f63148635215902560008b850e6e1c8439788e7012a12245be8b7b0c6a18c431683e9086a532436085ef011a259c19388e323fa219c5bf80d7017a53c42a1812b08c902f65c38ccd0fe102560008b850e86088c30c872f012a2dfc0a984eb297620d441586470bb20d54a7e8b87064e53445bd805f2445025607988e714c62dec1f4809500fa01dc084802d1da2023c1a78f6e812b00045c28b7b0c32000c19392230bb2009c5bb406384461d0c30c88e911ca123c2b69193105e20d441d87a30fea1dd441586470b5205ec04b8b710c6a2df473292b3281a495c03180951c061db405e40978b52123c111854f0772036c42b91070a7e03fc02285c10bf200c404985df1082419c3aa8097049a05543bd417b906a1dd403490cf216a2dc431a8b7c82f31ca43908513240633320a2cb8302f22e143a1848f1506010c95e8ad516fe088c27581530ad220cc3bf817d02f60c9c0a2417980020a2c3e18b78829f5a145bf414580be000a074c0ab09b9029e0a2872a811b010c046842128be16f42078de4811b0434021808d014e4bf407492ab00e6053c6288f4e829f010c03980e90d46023408692fd014e010c2ec805f00023d2c1328b8d0d82582c73d873b0b2e35841e487cf0efe1e5c13382450646053c0bc4265811a25bc0868105014e09947a585ef25fa0004340869114ea3282132c077011a25bc03e80e9021a04144e9802d0bd21a8c1de810905ca09a435a843503ae180413280ad064247cc15481ab283509a60538f4f00ee03a4955810d25fa029c0468109008609a49c6833e84d3043497e804301d24aac04686a30d82165c39d8b8d05ca01dc4b7807d020a274c01685ef0bd20ef40538a0500be0004191831f029e279c13481df05da39ec3638d6084d313142e390ef089e53a2074c08d12de043497e80a700860414084826905ca03a42d382d118a201f403b8373265e046ca9789de86e74bf40218c510bd210d46fd804303ae0cfeb02881a85a302344b7810d0086381c038816504020b44340833f290e231219fc6b50d42381c046896f12ce075c2e142d180e2053c13482e50cd2010c05385a7011a043497e805f000238247a5903d1c1a379a074c0a7008603a2134c08d12de043497e80a700860414084800100e609a467c85ef05a20dcc2a08b8c85a358145c5848119423d2a134c04305a201cc046896f014e041419f8f4b014e02341ba810d25fa017c000960b0bb2010c2cb8d6104d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4afc251960c85f745ec03142d9995202dc5dd42cba27e0b2c17e82fa85970b2c1a186a300860b644c182bc85b34a3435180430aa6453c1af42cba27e0b64165928d0686010c2a9868d06fa172c1b785a51196180c91f91f322150df61a186a300861c921b7c3690b9635e4400435f94620af2165c3430d4604f498582ca85772e8c15d42fb8d460d0c02187b68577018c1be82ba84f70da413d42418c5626b42f685e71a5a0bea109cb5700025aca106c2172971049e053818f05660a8c1508213068e1acc19281f902ce0db410682b30542029c10983470d660c940fc82a302ce0db410092cf0d720c6c120832700020dbc3b885eb22364bf42b383332d66049a109c36905660a8c1208043031a061c15e8213116e227c257431b86d20bfc0c782410d661aec45b8119065a0d7c41e82bd0026008c1d381d314110c564fe88dc814f0da408f82f5062a1aec25380a707b222dc18d839906261bf2253c2a505650e661b486bb05ea22dc18d86d706d20bd408f831507320c6c338813e892f0da43258284890f088c10b8bc488eb18d4317896716ad118635092be87b7054c3a384eb0fe509a61b48268807700ec1ed410da5b61e3c0864301a3ba298c0a040a786d24e34150801b0602029a1a7c5b7069d116e2ff8c6919d20e445c7445580822b2a146cedd1ed20a347de444f8c52003cb4141158a320452195cb4b169e2b6c53e832b16a1111e0e0843d270d0ee61dc849682db17040b644259c0a5052210c001000617c404542058e8a081220fc08d0846021220dc04f1cbe002431144178e9e479a20ac00100862bd21f3c6e71b810f3614683cc86df0d4c1b743cd8dd216bc1e640838012020a1f0c5a70579011e0238454801b41cc87c865500190f6e028841f010d0ef605f81c51152297211dd62b000208ea1ccc7c719e102ee30180ba817b088405e417b94c205ea00ac015094d0b9e00f82e6870f00248fe437f86d227b21bcc00924450dce00490bc86db0da446742d18e9a0b4218ac72f0629014e02990c886af02343ab4339811a022a194c0010aa609146f7874b0d29033601e80cd064707441b489e882570da4095431d8452157c56f80430af9057611f815c86330ef469f41ef891e07ba105c03d04150bee068832885e708b448342e780221832170c0d1096d0a3e1b4831c801f1724007422b81a20db209dc28f0275057e57180431519032e0d2852f0c7e487c8e7843d24d6032c6d187270e3a1ca439684370352367c173873f0382126425182e115863654243822707ee057c11584d31689057e0af84bb0d790b9e29782db157a473c21e87290352414c170c14709290b6e24d81050112414c39491ce85af0dfc90042d18daa149a14ccd0119f6288c24584e28517010c1a342819b0a14546bf4089808601cc14080890012010c046810906d20a2ca43800116ae11b40b486a10d86522420b859108b10a2e0848089050200040048b5705161a8404680090086521c14c84e92932105c2c880a4853311b425986c281130024140803b0086022414082d100860a6427342d18d420a02044c16901110a0600480011aaa00040048281008654b419d8d368503002402180012a5a3554110828102a6017c94a84d122fa367a157c68d0bde1b0a156c51308d2267a143c84f292509ee45b800284c302341684243a3ba094c20a86da83571d3c360419f857a0acc31582ae82db098483b8e1682ab0e640aa8cf718ea0de467341558dca0b9c1c3839319c504a613d8d0c823b068c16d836a821b11fc156848081770a9431b40ad823a197a051c2f906e5024e1b4866080fb16cc33d4077800600262d38008809326fc0aa400981463d5402180bb0532024c00480a302120434082807700fa02340248ec72c0a09ac7a58f47015a3cba024cf2f00923d2c7a380ad1dfe3d4c31d85a902da13c2056c0f3025237bc7e28fbf0c76090472a80ad1f8104a60798f531bf63d3c78b81ab048202ac0168129101a3d32024c0f31dd23b9477685a90c763b7c6f580491dce05b49bf8ee1048202b20b6c5c105e6212a05dc0a302123b1c051808d01763d54091cf530c763d2a05dc08d014600247a28287006a0f9c3ed875b1ea63bfc2e085da815b02ac5f640938146010c084810d020a01dc03e808d01e6090c16b8299015a0c64b0280bb011e00b40918deb012638e205dd4df1d8e4a1c7a240ad85ae028c004807700fa0d5c19c8243008604140868369024600b414c810908ce02340cf841b0402164c056832305c23d2c05d816d05f61b0a05dc0bb1ea90d5e03e824300ee010c082810d01460da416b82990212119c00490610806067c23083db07c20d5c0b643e186d2042408681050af20be40b643db811a3d5405d8f4a864709d4159419f8486084c50f819f20c21744191419f833e4d1c2c9866309ca106a16bc2d7014601dc03e808d1ea63d2c082810d0632042407981aa8633090c9b080ab14010b5e0518f4b01460424b02808d1eaa220405dc001196a18ec7a9400985660b5c05d807d00ee0434aee9325020a023415094052222002216bc0bb00fa01dc08695dd264a08fc082808d0b2616642c591ed04b229ac15084df135e38542ce41ab9eaa3b1c7a38f490c76395205dc08d280a023403b810d0212028c03e8295047e1b0c05d84c10bc102ee0358f428013) (ReplayFast.packedGroup 6 0xfc2db928b04ce0a7c83c800f0aa607220d6c1ad09de000a0d6c2ff052a06b42db908f03fe0b0c0008e6d041d07fe0ff8709035a093417e901920361b9c61b42fd83fe1c240d6830e85870d3c7368a4501e627e215fd01b055f1b9c80c425f88fe41e400781c994c612520d6c261000606b40a481c9007e553ca41908b0136067c1a096a2839309842db908f007e000402180c10192072412f963317b20d3cae988fb1cda12cc1e894e11f364aec2aa820716ea0e447af41ad84c216dc8478e7903fe00fc25c8149026e39b40d680010182072412f9633069e000c016829f05fe55942dc8b2b1aaa1c2410083910a1613ec7b141ad8b6e423c7368149097207fc01f85b505fe1c24947908b035a290cb608a47024228947da42958b6e290a133d28b08fd093673c8143049a052425c81ff1f6e3e5c7de8fa909ee099c7b487090dda0e249868d9c84cf0bfc001424d807e13bc52d841e843f419c87c9327049907d635885c50cfe1a1c46541ef8d5e155c27141d9806a00cc74241a18baa016c29a4141807a046c0a04181a05a1ba48174095800217c404a4159864e1a2403a800102b105d60b082670d7d058600085530fd101d619382bd2c9a01d40adc08d000501d61d28689064e0c7c03a41598a8e1d2438081d90aa60a7415e40bd839a031405f88a90a5d0246116813501a206240d0407b8e921a24030c5fd0e0100ae0ad8061178e1d0c0488adb16ca00ac42e87d5017900ae03d815b0abe01840ac802b01222b6c2758bc11762060447f81610d420c9c5e387430c8e17641aa817510da2e9a03dc07b02b600ac0488adb176213ac5e08061178e186430f8442830317bc34683eb0b7505862c48a7280f72d940308a8901222b6c0ac832700d201ec1868ba680f7024456d806902b601845e3848f005613ac5e086a11762157c24388ff2c2a542c5ca84990946087c5e18b8903de18d41f18bc880570584544802b00862b6a015cb6502c22a240ac832702b601845d38bb10012157c0158a7311fe060435b86b9085a101c20286ad21ae415422684350c0a01ea0c0c15b0abe01840ac8327174e00ac5398bb11cd6058454488ff03022f0435096152d0a0fec35e828b29e217bc0ba418182b601840ac8327174e2f1c0c084d082c30564193815b00c22f1c23e8ba682b301845e3815b01222b6c0ac8b95174e0cc426887d3106e07d42b6816083eb2e9c0488adb00c22f1c0ad8159172a0cc426887d3106e2ec42af84870e8623fc2758bc10d420abc98581750ad629cc0cec8e32d0905d6289899f05fa128c204890a82b301845e3815b02b2123c0b0cbb100ee2a220accba702b2024456d815b00560cec5b2415982b6157c0488adb090e01845e384eb17822ec49559097251258546d883f709322f0c5df8a731792267c365861f25fe56149a8882e8123035c030c061177e1f0c5d8406180022a2406e815b091611bc5d387470766089c2af88fd12022d9429e8adb176205842f88bc102ea017c0308065066a45f4436859d0f9e1f4c3da814317220f5414a8343172a056434d92fb2546551c16181f5048a0afc5cd819301221d740ce812f09f2420438742958286144c361910b052a12ec4cf86c50cc90cd6193832f2cfe1a8c5ca417581ba056c24583d7064e0cd4a028b9082b72f140ad8bb111fe117403181751791056e0ad8bc4861b2a245e38745177e0ef418644718c2213620bac00124da2a242898523174e2f0c1c988b10f9a20a479d866d0cdd02f605e8ba682c32e9cb5d8161097659aa0b0cbc72b2a12841fb8043151205845e28175177e15c45d84175891e08943a280dd0c3e50340ba886b08ee1fec2ec87d5113a599c19386ed0f0e2f221eac37508e20f52183c039060e0424300d39328f617fe04d87108bf7333cad48c9a819b012c06645f3a9da13941048e208027004c00d857d010909f613e84688bdb3af43738eba8bcf027c96045b584c2000a1d1c3a3150d137e2da84df0be517862ed82b68bbf040c17945dd8212000a2edc29701ee232a128c34704a20f421dcc7c5077117463e28e7e83eb1f140fa45c78f8a1d7a2e2c6fb0dee0df22e1c04d256917065558043161916e6523800127d9138e2da84e30b4907ae2e48a0d03d514ee29d871f0e3a0bf2191c04d00960c8a2d9c3e90475168e5a3833b1abd1686b2590aa8b3b0894b32459186d605522c5c4992b250f8e3a485fd06f906ae1f1869d035511762f8845c84371c241d386d70e010866031821b04322a82246cf4b0c1e3c221deca89177e12345e3436986d20ef22c2c369282d15f61b4892a860f0da4183405586d201521c6c369071904661b48118865b0da4196413386d204ca071c36901c501261b48048827f0da409f407b86d201ea2bcc3690cad0f661b483d884170da4105428586d20a120dac3690369075e1b481d68aef0da469841cf86d2073a2bac369104d0bce1b482f28aaf0da4300454f86d2155a2a0c3690df1015e1b480568a7f0da4322453586d21872297c36914b901be1b4806e8a4f0da43b744f186d22772274c36913a1139e1b489ce89c70da432c44df86d2270a26dc369137d134e1b489b8898b0da446244b786d2269a259c369116d12be1b4880e894f0da4400439986d21ce208dc36902350df61b4872a86df065c45c435f86d21d2c36a89c285fb)) (q (ReplayFast.packedGroup 6 0x166c186824f23ba04540b5891d02b104566158d53157605fc09e8128821f286c10980e7021e41e424087210e52173431689150e01043e979822d0086000403a8f4f00e6043c64f81db024103c6195910a816f20cc418877f21b605f40f681ba812f14dc234406181ce002420191bf0c92109ca1a9598803304a45a7806116a2025c5a68b330b2e006401592e9242647841ca8a7d0f9a1f448d38829105639c459d8009160a18443d9847125ba2bb40018b2f0d921c4c5a595a7035e1764217842d1422101c20295e5056627c412c83ed1cd2185a00cc06116a204a45a7811b166601845a881ab012e2d3400c826b16664b343e6879f05222c1200cc097169a01844668019016e08b408a89a5028e22240784115816e08b408a8019012e2ccc5a68129169e229c5a480e701e104560948b4f00c2046c5a840f1821e002459d401982522d3c0308b510236025c2cb8b3302522d3c00c8b491cf6187c0d895aa803302bc04b859716662d340308b5102522d3c46680f11626006453e822d018a02fc0738b0507261e740a58b2f0f9a26c441488a925ba2d2c9cd8df1073e07840a240f181e218d412980b7045a031405f81a11c1902de09482bc812f4744015811500c204a453e8097169e2d4458282c301a6184405b85231df104568e8802b00c22d44599839523c2498408a8523169506c603081ab16a101860308b3a82471a844a840618d12018459788cd0dc60e84091415b8f4237f2030c8cd00c2151c2fe882d074a048a030c689119a1b8c0308349074d01864b08b4b0d9e23342fe834b0a2601843718375169a00ac3a48129169e2c1459981e5234e39745898e7b04d653c496d825313924152030c749119a1a2429c80608247048c58d8b0502522ccc15e82b305ba0e2c7a19395068e1a8c3a48073160a2c6c599838b0252056c0158f5f045a1a2473d869922c218d424196c10aed056e5a68b0516362ccc1c58129169e1d1416e83c30fa61f247af8e7b0c6a120c63b84310d921b543b28b4a82470b74091815b119a0acc0fa837502522d3c599874507861f4c41b82bd036218d4a048513272a2d342cb8e7b2d6906c61a386a30e920acc15e80e507a209442a09479043608b40e386a682b70d1c351874906ea04a45a78b330e8a0b741e187cb0f7e0acc58d8b0504d61634152832d18ee0d9c36a8b2f05ae2d2a091c129169e3d5415e815b024504a64668b3b0f521d3c094864e83570e4c58241298be22cea08dc611160903be1b088aa816b39dc7d040a5806e179c9f583230235027630186070965019605c8e20809f0234045814306ae02940d585eb011a154c3a7855d00ca022c01c8087009e59540c28071031612dc4be850504c204f404e9595016a225418b81b0816b0ebc377409d811a022c1ab8065014a04f401c8087009e4a34704874f130a0eec381806b2b2a0234b2a809d025227ec10940a58072021c046808b031612dc2f585e50e9e1abc052859903ae155c424813d033102962f2874f0aa6192c27140658072021c046808b031612dc4be82610bca1d3c2a98065016a1abc0f785570c52029205ac08d01160d5c01c808700ca013c946804b0bd61d3c2a9855d0c1217d4159406584c2119a009c41d03d5001600980ef09860012017c187031a1a9a002c02f002603bc25f81d900ca3a6474e8e9f0ac2001475093831d4618ec6cf4005802603bc0ec802f00ca12e474d84bf1d3e03bc74c8e9d0ac23a943298e85000a083c2648e95052a2b0405a8ca680cb03bc25f84b9000a00c47698edd1daa13f4329820f098e132476691dd0536019414a8ac080cb0194619429b80621ec4619402f802603bc25f84b9000a0fa401780311da23b4c76e8ed51dae13f4329820f09923b3420e8b5f1db21f0c1a583391db500be00980ef07d212fc25c81d9000a00bc7528e991d0a3a6c74e8e9f0ca615841078a3f09923a5420e840716be292c6db84f71d2e4bcc745829b1d450ce631d83e683b3004c0778101897e59c2077c1d91d2600c47654085830a170a009c013001200bc04286290c6a0ada042c0090aa6197404183350a91004e0178013011a039c042801f00a20cf2042c02f010d004e2a9801301de262404240138aa6004c0288501010a04042bc83350d1a0ce2009c553090a0cf439087290c52137c00941018d86004e2a983571c1241e4242801300a255dc2de8101221e021210dc21b07610df67068088836b0df488881b50d810f5e23596832d65041e00d8011020e0424a3d84b687ab326c0008aa0877b332c0008aa88767141c823860a86b71d043f38f3a867b120465d84848673262447590790ace544446f42a381122af208dc0d12282027c0e281d10c8600b42cf82a302350976a7e842a800f09740bb830b067a1eec3de90f90ece001c95340838106021a19ac57d11a50cae03c807f143d0c7e129954a861f0c741778baa861b166c15083de85fb010c59d42e38672000a164c1c703a61a9a161c32b16090ab6291853a853f115c94d85030d4a21ea14ac001069d099e8eb850c839702fc45481ca849b0df41ad84e8815702ac35292f2841f0b2427641ff94ee51320d6d3c3055900fe0a481ad1cde0fa401f81ff02161aac1fc80430002108c20e85b70006421c15983d10bb65374a718d0a83ff0b8c0d641c9987608ba0d6c1ad1cf2) (q (ReplayFast.packedGroup 6 0x4e5462c917d0fa631049ca8c59008601cc31083e9093603f41bc8b6d18ba1ae41ca948b08e631520b5c32702d61f3c3bf8415272a10ec62c416b882a08841e4917d0e8231649318c5c82b31a7433541538c960d4c13d4121831a08da078c0010aa61acc51840cd88a2502c090407f800601fc06685f1273a000a066c0030596175c03c80cd0aa653f44f9802311a503368c2838c809b4f8c4be804d0199036e11d839714e501f632a82eb0dd201f204bccb5193605ac66780d7161e025c60580da812f06741ba80f11936025c66280d7161e05ac66784eb02a6144c0ac8ccb034a4c4c0bc415981e205ac6678c9b0e8e025c66280d7161e13ac0a98158833b03c40b58ccf19361d1c04b8cc501ae2c3c2758153228a067466581598a2a334c0ac8424833b326c04b8cc501ae2c3c0b58ccf09d617ec07881530c4a0b6c0bccaad0f022fa2078c16b199e018c078851b0a2e334c4b18cca81e3326c04b8cc501ae2c3c275914501e2036a0b5c26f19a6476cb38806306a2326c2928ccb0e82035c58782170aa2414204bc1791952025c15e89bb1969025e031819d19a6326c0b58c81066206846678097034d068628d80da812f47843e987c907fe14648ea80af01b610c46678097196905ae0ce8cd300c6326c8f087d30f9205ac23081a0834f0ab466541a1a12e162c665419d80c6067464d8c730d161d240d08ccf024625e466583270a2e036a0d0d263057906765138ccf00c6326c19b80db0a2e048c66540db9cd6036c66284eb02f3035c58740db995208a43a3855f0c4a0f2443687d303421e242f7819d197a182c11d848b0086002424d80db0006018c0bc82e5068e56d494483bc83430684265860b080622020d0c00906f210b4201823a81b731cc65482290e8e18941e4886d0fa615d406d814906a1036e63986910abe06840d380db0475069e004862509360fa4031948b08e6332a0d0c55f07660ae2078cc9b02f231cc5d68351195203c4a608c81065e2fa2078c3270c4a08040d080f1161d0686198888b1901062615481190579061e7d08ed11e423e747d1943120d221ba017d54d005d05fe0848091000505f636f827a82f70fa40894157a3c2208c8ea41138a5647ba07ec54300f502ce059852b17bd036eb2192bc816702cc2a18bde81672f940318be717d6152c39f86cb01662f7406d80fd127d036e0318beb17ba02cc5f380db01fb123c11e87c317d1036e21880b317ce1cfc10e85130ad620d43ba811301fa4b1c06d8be109062f4a089c431015e47dc5ee40b381662f8c5f3821d0a26057c275817d0ae502ce5f3821d0a2602cc5468bdd00022fa45f383e9001210bc1b985d917c2079c30f93b0816702cc06d80dd17a62f848238bdc81672f9c5ee80b3246a440c11e817b17d102ce0cb8be7043a245c48d882f106a20ec41087752b26475424c8431212e2f5c1db85d10b8e2b8c08981571a922f8411e8433258e42d4059852082fb20ec3ea91e117b50586021818d030e0a3a061c68921560a742d040a1801204e2048c05701220b3c15e409b857e4072048c1db03ba052406881c5027a00f49898091017e14fc454834680af04f40a483470136015c15e409b83b6034401e836880af052409e86b902c255ac3b880570136030c0508e210425015e0a4813d007a07440e281db01a204d41a386b311a222a402b8497064905860be8149027a0d1c01e81db2ad603441b4834725561ae40688327057a192c3b88161113e049c0aa80b5062905f609e8149068e076c06881c503a200f4105806f017e026c04f8319033d059e213803f0859059605a8bd482c718ac4f9415d84fe16043b040a98aae02a208dc10921b102ee2c3811a809f17c402740298c9602ea00ac0290029052e00e82e6828f293c33e405980b205720a2c375034d03860d980e08237164c2bd4115821209a2087c43d0899038e2a98abd087a398c00f858707de119403a8729239e1424a41897a80eb10f48299661040607c200fc43d0352219c2a683f108c5004603a80190a26043c21e929f10ce07042238e6303521ca425180e30022007c2a683ef08c5043e000855f093e146c0a48b2a80eb14c400cc10f0032045436a82fd1aa601d419b833119f2046c6924075821e00642b0807505fa00045d88d531b0608143e7877f087608346be92891a4904a62518266823753c46dd411580ea25a45d840758abe084c00c811b1c1a144c08781a50e5207f407381290896000450d8c9f0b0a04540b39427093248c402185611a4a35f426a88150faa01d46c283c71aa501d603a917d1aa5046e289855f0426043c00c80e70252158c2b08a1b023504a683c872923bd046e0008d83045a069403783f704261614225844908f2046c08a91dd1afa07f40b186c91a4a0a7c26b869b19b2204c1dc41158312045208dc58501ce05941798115845a13149084019821e157c109851308d6006436a8629253242ac2248553122a0d7c07740198abe084c2358553021e158c2b285610a26361428d802b023635f408a812907ee0c9c6a983c90f9e1dfc40884d71a4a0d0c19380192d42478a094c19504250456109855308d6046c3148135028e12542798e210252104408a4129a69e000a08dc1a5110e128c285811588962342087c2810abe084c2b185610a2635fc28b802b021e11ac50d82b325b6) (ReplayFast.packedGroup 6 0x1f4c03490d3161a071e09e8062827700bc05780012176018c10c88d9078102a60548be7217607fa054c375082e01dc01780010aa604ec0da8cd1069a02a40f2835303ae4b8a0dac0010aa642ecaca94830576054e2ad81528277105c326800102762aac557839505f504ee20b864d00d206d48bd9121027506d61ba84170c9a01dc01780010aa633441a680a92c06008c0e682408363326455591b5078503e68d383d501f232520d4c303025503be000855301dd001e0aa8fa10bb218e40d88f4b036a029479085f9000e02d40d44007836a0c1c00382e5060a0be47d185e30a5106d62ec8003036300f4b258001012204ac0e8914101a6520c5db83031ebe0dc4311838324460e220d4c6151ede0c9c2ec80250986260a0aac2b3005f21a420b815507ba00ba0d1c31b0da5063eb18835d091a571c0e3415580ee00042a9804f056618ac0a9827b053a000c000818f05960d040aa83a90da64b4c759418f8e9e18ac000818f068a068c0e396312236119cb5041a380024b4c74c418f89e20ea436981d518d106360e783ac83030a84b184179a3a205e451983dd03020004017889705b50606a7a92e10aa60af4478814e82f314cc21e8437097211920bbc115000505be30884ce803b00745318418829f18e4b6293830c7e189a02ec0012baa01720a6cf6f1f423d7c7d1907510fd051e1ee90250b6216b403b9030806b00d49bd413580324512098c37503522d4a08ec14706ed045e03581a302a9041e13a832c815b2f9c3088c5a815707a465340a9859a0e4c38540a389ea591c0c8851716dd01760008d5c80b70e8463b405782de01dca6f40539ede001c05440418082001c7b780530986008c157901c80a7406c2618022808312fc7b7402f800e3dbc006802f098612fc0208023057d010625f802f0986008c80e402f897e130c3848c36804f02d40b586d280471bac0c040079ede00340038f9b005e008c25f84c3027a0bfc02080530761008e01784b90046010425f80272ce2015c09a805b085a172c84388750591016e23d8c2e80af010401784bf05fe12e4013823f0b7e28ecb388c2f07d230ea029c23f22964f2c1aa89030b6e06c2013c02f00a6010417f814d036a16fc2ea805b098612fc25c823f2a8a435c180916507d60fa424180ab004d014e2ea805b008200bc17f823f03a6435c484831920a900be00180238836098433b4007801a3dbc78480070972008c7cc8fa10ca627bc422881d25ea39ca011c4c31f45001e0038f9e802716a47d0400780260b9417f830505f23e6c13080231d323d2c78480071e71008e1308ff11d7a3f247a08177022e05e2009c5b50d66074413080410026028c0804013808212e42db855300a6015c18d802303be04f48ec8347259e04d47cd89f3185e17c415b400d9ede07ac00682610b6e004c17f84b9005e005c0e886b300a60174080805700470bfc05686b300820c6c15b89f30046114c098834682030a2cacc8324815b1acc44f8527075501760f5800d04c200bc02986b303a20bfc25c85b7027a0d1c19282092b32015c18d819e80af1ae4394864b0cd61782029c6b30d76074417f82610082047c05181db049a0adc1558053059204f4189834680a7047c17f8041036a0e641a1954c805f00340f590870b9608fc17f86b90b6e1aec359805306ba00bc1648027031a0d0c89184bf0552294c25e4027808202b425f8e1514a60eaa009cf6f001a07ac35c8fa11ebe3e6c0098fa30dd2009c054805708aa075468283e91a21015e35c80a90082015c8e8805d08162684350810680bb015c25f88db00b9009e00681eb0d72009c054c4bf0e11009e0098f5f027a01aa009c14303d6003435c803f05ea3e6c7af80d10b6e0c9c02086bb0d66040425f84b902923e7438486eb004e102c50a89a108f621f42208012804f2b7c06885b70bb210741f485e90be213844cf8d710ffe32345248ba1004e1864054400d83d6063c15981eb2b960a5c0068f5f06ba074426184bf030d00be17f81d90622104c153802e801b07acae5804106ea003408f82f521ce0c440a793d31bee4ab4216859307ea09544ab82a1023a09e2006d5cb06ea07bc261800c83df0d7405a41ed86ba572a006cf9f1f460dd40ea95cb07963e8479c85e30dd20d7479085f9001a217c33a41eb8b6a19da08bc117097240a20f2cebb05623aca0f0c26300ee3e8a0edc64b0c9a09320ecc3112246173cb6282b4814b042405241d78002029402741d185fe04aa0e3c18f1d3107163a780f1218d06d617c845482fb0274141412d81a205f4096822a83330a941ec410781a2010425c887d09ca12ac2df40858c121e2a03fc1070ab501de35c807700fe108203bc6b9010a01dc15e408580fe1ae4171407f80860af40e2807f0c9604f402184a7036a4f8c042818b0096066435341c58d72000c0278320836b1ae4001407f8d7217a42f886b50d5e010c15b807f054a06d20ddc22504522aaa0d9c7a521c906c611f85cb0da226cc1fa854f0d0a0ca200dc01b09fd06be2e4800105660c7c0cf41ab82ae564c27b922a82c347048ef83a6825702440b0812a83530b1c36b806a8187030c15e41a7809e000a061c5530a8e030a0d0c337158e1584a39419d8bda3ae20bcc30b043e210a0b5c091228103f615e8c2701fa000c0048c3481fb30d40b58c4f064e)))) (q (q (ReplayFast.packedGroup 6 0x2402180f302be17043d881b71cd62c02013c34118f60de463c402381fe3d9a006c00d20aa0d040284013873a0d341ca849c801b0024159812506ba0acc96d800b09ba16e41c3823a80170144011801305660a5c01882a50346002c159829700620a9400480130d3208b402880230d723e8c00683dd1da23e8474c8147002e03cc03186b30d7609ec01384a50fbe1f74047881d0f360cb40be8f5f0dbe03841e64031801600340098ed100123a640198fa101e658c48898f208047002c006801300023b44004814701e6572c2c6818f006a3c82009c0510026008c35c81d101223d7c041825a804701440d4800b0012572c028802305fe002c02880092b96004c011834120aa3e8c000858d001a0f7474c80331f423d7c05a86e9195605343a48709124a117c0d9402380a200240218347015202f2009c00b001a0f74004842f0016042c081800d00123a6401980510d721aec2f78fa3056659143ef881d010a3e84374807d05be0a2479c865105ca176c024400b8016002474c8051002600cc01881d100a602440ff8f5e80270acc14b800b0026008c784401380123a6407980411f3e004c02380591ef90106028800900861ae42e58f9b272a02341a0811120aa059c617402380123a64028800101e60114036876320ce4eec9c8824b04923e7c7be857f06121ae41a7828b1f463dbc17295da8017002434c8051056602cc35c8f9f0026002c01183dd1e120a84b18804081670acc14b8235045a3e847d185af01660a84784802380123a64022829700023b4401180f3001601b43b1906727764e447cf834f1ef902ceb1880b3030d002e7688fa100123a640798f6f2aae4dd40058f0903021292018c0091d32014401881a91da1037628e919c81a7002421640a9820608fc028804305660d1c05482a9076212b41d3408d82560142020c00d00823dba044c0090271021602881d11ebd0166a4780e504ae042c01e814100b2139a041cb5304ca1c1a028c0030013169c004403b8086000407e8c33186e2f746188c1b185e05ba004c0430012014401c80828013023436184c1011a1b0c01d8043020a0024b0d8109272a000434686890d0229d4044846d13c63e8201dc043020a0024b0d8109272a02341ee93e1007634e4069868d0d0253f412e93430b4a0df42348085001a09f45ee40d3811a1b0a020c4c3008102f67af800101a6037418880bd0b1a045c2c840dd81a6098c17680010b1a0592069d5cb03ee02f606880d30e1208b405e869880bb000404b80dd00ba02d40e8963080bb000407e80ed021207b4076809f000205c408480dd064e03f4006801700ee1acc35d84b302fa0cb48dc8fa106ca1b7c0ea8e991f4600cc0ae805c81db037400080fd012e1b4c1f082b306ba572c152831a81bb000407e80970bba58c41ae848d011a574a069c13100d502a606281ca814b3d9c26184bf01523d942db8f5f1ed2029425c8f611ec61c243738561134639b46d040a99ebe3da405285d90c7612fc7b187090dce053c6d140a5897e130c7af8f63014a3d9431d8f690e120fa49c183e6814b029425f8f62814b3d847af85610a260fa403b8f690e121b9cb388dbe809b00e4084804d06fe020c09e818503160a3a04dc5f1123d02560b182b2811743a402f407f88d212c4233405f8426001a01bc02f0ea617c46b6402f8002536404540279ede20fc74c402380623a62003c023000e0004013802303a20552011c007005e58c40118001000600dc300807e805f000c05281548047000c00380b5014a1b4a003c00101a6008c017805f02aa001c04d803703ba399c08d8bb70bfd001e19380230a26001c04a855f0be2580a04dcf5f03c21ba47d0405f8046144c054809500022abc0aa80af193a1d1c46380dd197e0774076402f8046144c04a8375234e02a40008639056632741ea802f0e7e02bc4c088c70906037464a4023800e193403b80010aa6017c01180a921561b5447992d301ea329428b81c68047008c00380770cde32aa02fc023000e01dc04d832700be1c240038155015e000455780fb0eea1f4464e822522fa0f040da8cd080bf034c00683dd00be055204dc0d3001a05541ee805f000e034c0aa802300ee000438482ed18ea32740a18b1106763ab42ad837f0099017e000939305e20f92011c00700ee008c08a813b00be06740aa8037067e02bc39f863905664b6c07c851b038d017e00380770136034c159802f03a2017c0f08fa10dce3e7209dc007000201dc04d807f033a17c4969407f80fe055208ac00700ee193400081150cde03d208ac007012a01dc04d85ed02aa17c408a409b8046026a07ad2d3227a329a020c05300822faa069c8a3000f001c7cf40a991420acc03b802f015217c40bb8174815300bc03b80950abe0c9cb0181d11701025600080950e960acc1da802f0152464413780d2815317c46534095856600bc20b80a901ea02545f3833b065e2c341658c7e812b000404a8e6d01a503d605484170c9a00bc05780010aa618e45ed83d51932327404a948300c6086409d80fb0ee6436c9428c8329b2054a04ac0f5012902a620b8077005e02a464c81b12176327401180010a6e034a0d8cbdb0c720f54326802f015e42ec031813b01f61dcc86d8182827701a48908b00815300bc0578001015204ec5f38aab19a206ec3a083c10362) (q (ReplayFast.packedGroup 6 0x2e9464880150a2e00b46ac4015802a01440218b31174a2b7c0578327016e15a200acd530182031c021807d040d004603680af00a20c9c005917d0fa61e2400880190056327c1c8818280230144193806d22fa1f4c41b87430016007403180151cd62354a348513194a32ac008843d03821b540b09134802b0304063804313fa165400a401d80a20304063806d015e039c193801d00b210f40e08729005a39ac04192790326144408584d2805b0704316800b0a2615848e18dc901990076028832700da01d40418e6b0a2613ec00e8e0d0d2647fc46f401d80da03040638051064e010c56c917d0f9e1dfc00e843b17690076073840d081e007401640838182031c021807d0aa901d606080c700a20c9c8be87d30f121f3c3bf80af0016010c1c8836f1682068467f80751cd613ac6c8807d8d42005600a94e1081e035203ac0510a2613ec038c2ff237501b60578051064e00240218d811686356ca0380c1044213443a28ca717720e143e987cb0f121efc0368d99032e06e2036c46f001603cc24988031032329c02880091b02501c5dc8d5b00862d0c11080e709ea10f48e4855919b601b428991c31a8248cc06e406d838656dc6808da7273501a62ef86a1081e5382033c00b0002020202ec4db12cd016607395a080a7502c30182728093028c62b819118a5011e00580011a6d00ceaeb80fc805300a4000946a805300a42d080010aa6019a014c07701dd009e5628001000e00a4aca8d85058a009c05c916a804f36740149595027a009c5de4029800e1d3c61b82250c7218fc0008b470b4601a46c28029058a18a486385d90bd628dc122803325be097c21f844111f60264478911b09b6094c229824680671d3c6c28007000200a416290c70bca18a4019852b00e900ce0148bbd1b3a009e27d8026805339b46c24027832e0ba465540238012126a010c2bd1aba00a40118d9f0042366c0218b4500662eecb1f80271b46360c654836f14fe451427586891b2a0dec057804180125664038834f08d900ce011800b001208b431f849b0d9a02fc010821304161e92014c0230042366c0148da30066010c004800b168a35740138545045a1b340e68041072632a2019cd830046367c56182270052368c39f85130042366c2a28bbb032e35741c084a905d2055c058922b06b6469c2fb85af0916428c83584388053150c6c140219b0639b46ae80210052368c1c98096805300841ba852d0daa20b2010c0211b3e00a4ad491a70a2600cc0238da31b0610f499e84a31b2a13ac06b8b44808f00cc0108d9f044e1d1c82887d3106e00a491a8bbb0196360a019c0211b3e089c3a390510fa61ddc41b80291b1a495c05780331b4648d45dd81791b0500ce01080f30186367c01082270e8e41443e987771b1a0b6492b4021958635740108da324c600ca022c43d0a1e0702010cac300862d140058021008a0524681404580862d140058021034a18fc004849b071e0ff4020c22d00862d1400580090c7e367c10986cd026a161406280bf050d00ce29686d500660dd441640339aba01040058d9f0c7e451409a801105b6340c0198bba8083010c5a28d9f09d6048c6ca403380862d14111874720a21f4c3c487cf0efe1b54296800b001206841ed80af02523652014c0f3283e14ac0714027977614640cb874100420e5402e8a571585008611087410dca12a482887d30f122eec01080271b3e146c0c1402780421b941c085232ce1008601080239cda360a010c0af04421d0437284a920a21f4c41b8bbb1b3e28ac2758d950042366c2308027004611ac0049598804f0a8cacc8abc8047008c11087410dca12a482887d30f122eec1c0926b1b3e146c942852b2386350a011c46f04421d0437284a920a21f4c3e48bbb0046367c248926b0ffa366c3f691d5230206aa011c2210e821b9425490510fa620dc5dd8a2b09d6365435080211b3610f495f84a3245100863c49694801b0144002c00d004213740118029000a0d04004959923ae04cc06880a105661acc35d81e3013a09ec0cc89670db21b7c01381ad008a152c7b14023801a001401080090682002c00080d901420de4b05400d800a008426e83410012475c06880e701760acc11884831c6e09dc8a189670d2d0016004802109ba0d04006959923ae04cc005800105ca010408682b32c860014118848304ee09d4011827b053e01dc019834f0dae0a3402b846d04b612d47ac9171019d008e06c80fd2bde008a020c00900420d0402080d9001600240008699046a34da020c00900420c9cacc91d70266002c0008077051a1a64044821504263554595839107821f4c7b3878912ae127c37386111ec63cf42958d9a80670acc35986bb03320f7a010c2f5006600240108077068200348eb800b008600041598089008208c42dc823b0bde01141e887290bb605641f480de808b446c8fb404181a20b841b582750b72327c96d834f1ec211b40f984b502e627f2019c009004256648eb813305ea0514013c1e305c20aea010c00d001256648eb8133004e0224010803100125794aeb869116be10045aa86e904b60de465b40318002002c02181e728c201845ee40218002025c1938009008600c4af28ae317b60544010403180c6000404b8327001618ec31e8f6500620c9c77b815100c6085c0db820d084a1dfca8b8c988063) (ReplayFast.packedGroup 6 0x3400080091d22002c9ca8005003a036c06080c706820acc085801f025a488a00fc05100120bdc16a82d306c60d9445f806f02cd007602883410566040c08583df2c86052c1b6401985fe014200ac015003230ac499801d0a2601ec621401da72a002c00c8c2b0002582c0288327008630fc60e8e6b00c230ea00cc019001a01440d481d112ad00669ca800d002a000407e80af0016316c5b78beb185212241b78005189a05ec62b401580324e5437280150092144c00080fd00a20c9c00581ff0b1e00740f393e9008e184428d83e9184a312430f88ad0bb2008200ec01f07de044a00cc6e5003a30aa00ac6e5000a0054016801c802b000407e800b00a20c9c9ca800d015e0054135804315be1b940ff80230912001431d8611003239d2016c00101fa002c0288327272a0034057801504d6010c56f86e503fe008c244809f0e7a00b45b08c1f2506040c2ac843d184500b600680af272a0144193917d1cd61f34149803080471b946128be7015a46c44284015800a1b9400680af272a0144193804315be00546128b6b072a21443e98789246e06fc60a8193032e314c3708df92735005600a82b2803b00049ca8051064e002c021960b00c2072200ac00b000203f42448043272a2b7c372800d015e0144193800903fe007400c85d9085a10bc00a94350782120c3e9958127d1007600080fd0016122439e86e5001a02bc9ca8051064e08bc7358b61183e46a4129810f1845006637281ff00864e5456f800101fa014419380310ba60f4c0308c1e802b0f4c2018c1e801b4e540288015001a0064159802d004600d400e8032806b002c00080fd000a12240288327008630a46268e6b208e0f3a011c0350dfe001200ec01900a20074000800d01fa1844005802d0912005453b8043272a2b7c2ec832700460e6c60f4023800a0acc14b80f700464b6a01ac00b00a200040068005056600549ca83270086582c82381c8805b00540288009003a003400c8a7700864e5456f800101fa17648eb8327015a30945b58c5b115a1c4c30f83c5189219cc0168c3e803301440068015272a0c9c5ed8be717d600c4a348062801b001400b8019001a0acc00e8295002a4e5400592db076200d426e85b2806b014435986bb00120a8404e82a500ba0402006c051003a1acc35d8015001a00d41598107075900d600e8009002e01440068005002a475c01d4019800a00242138017003a00548eb80510032008c01d84dc804700742f780510d66002415985c9002a1fbc152809d04f61b7c4858cdf075a008a00cc0050012006402b8427002e00d43f78044806b007400a800923ae0144079803b001a01ac8018ef5006a3f4201dc3ad0dbe37e200cc051003a010401d82b3054a00640934041808201160288009003a56649ca800b00860acc0728019051616fc3598325014e094c3c58459047501060058001000a0024213939500a21fbc01d80970c7a018c00e90e704ae172402b80170d7200548eb832701e60064995806b025e17bc13d890b0c260104633872318c901063338ec9006a3c6201dc01500a200ce99584dc80470034080401d8042130c00e4021801210bc002401d803a006600c8050803b00740118021000a002c00080d30fde13746e68096804700540354021802a01ac00e800900a2002c7488f65004618ec01083090515008e0048001006500868118fc70b5605b200ec3b1002b1a2400a800501a21b8a00ac051002a0bfc1d340158012475c9ca80510016010c00086d70d120acc34c888d16a6016c39782a50c6618bc0ad85a5253a16dc92a8474802300242148005800200849ca8051064e002c02180010022084ca968d5504421d14ad787cf0fa61dfc41b8789000a122400e849f002a2ecc011898d11aa258c6c440238016084c000801d093e008c3a480010a861a240209688804700040058d55008654b410980af019216e45d9836f072206846c4853114450076000800b00a23554021889704260c9c0048023176651a44c68a63003a56640b480d4803b4de42308499129e3622002c00b002216e4008800b0426001400a811d00a2002c109854300e1005600481bc800b00446c5861f00a20c9c000800b1aaa010ca9682212b5e1f4441587d30f921d1405586410bb200040058d55093e0e4c021952d0442225c1098023165606ac6cc8005015e24c2002c00b042614ac0008897004628cc2348445000a0ec426e84b90d4900160288009000a39a4023835d2bc9004602883270012010c00891d724222b7c00a8d5b177256bc3e987c9007600746d080ab035636640168d80803b004400a801d1b020024908811c80770e14653402d8a56011200ac015003b0144008801985fe001200ac00900224844028845b008600541a382b30d46120c00e80191922357c3088f66803300240089211002a014422d8043068e1a8c1598483003a566400c91c909f610fc96d96430a3e039c1938e6b007610342078a632a2200b426685a507e611b201dc6a300a2002402191dd13fa00ec12189a1064a04fc30886bb2bc900b600495990421006600580430002354c00c813513c64084ac88c50803b010c1bb89630e9216fc2bb401580124844028804307620e9c36b964318ed004628f8051064e002c021806d0022032406280bf00320d640348c50802301b43a180111aa6))) (q (ReplayFast.packedGroup 5 0x44049800d0032446c38281ae801b1d3c00290c700ee17ac4bc8041087e010a005c753298600163a78d6d00b60014006864d0c9600842f285eb0d6603c400591d12b2a15bc84483bf003e07e40fd818d1d2100360038021001a008c02d804500be251c7108887041203ac00b802d00b9008e01086b9001a010c337805e8043026c010400d80461f0c0068c9e8047003464f85f1001a001cb258025047621dc1594021800a000a006c2cf0002003435c802109ba192c01185f100be009cb2784b2804f1fdc1688e6880470004010800d09ba192c0234021801a420402a911a801b000c000804f000200143e1908109ba003403982b329b2009a006c0050f86001c0008037004208e413696c4800b00e4043804b001a00bc0454001809a0b3c2f880010466000c16790870122014401140018002001416780030052192c07883a8800b000c17f8001805201840028d5f1b421d1c000400580060b3c014800700c200cc09e803d07123d9c35c8f6900a600143738f630056015c6a9402b80060c9c05783c10fa61e240c1802b00af117c032405380520e2400182cf0d7202bc024803b00ae014c7b48f670e821b9caaf403d80060064167403380060b3c3598059068e00f40488acb00650166001803d00b204dc04a406180060b3c3a9917b29b2006445e80290712007c748405d8c961acc1a38325023e0a12019c5bf0065015631481c480871f0c22740158c960152002c015063a0014021404785fe0c6c159804704a5016e03b866e800b089400240278c56105c434811901e2017c1a08230800300040134059800205aa02bc0010745014e0008a3c80a30004090404980020b12023c0010311011600083d68087000418740418582157201fc2c1066900ee0008270806b00040cf40338582114a018c0010b0500b616081f28047000414740218002295200fc0012d410076160854e80330b0444f40178582262200ac00105dd004e160890a80230b04478400d80025952005c2c1095d002600082bc800b2a2c000c001045a002434c817f00030144006812b002a005c00680190026000400282b300a2002402185ef0dbe09ec0b8861b0bb500060288019068200540069395001600040088005003a0de406d401180120042009c013003201441a082b3002a00241188005003e0084008d5d7014a41540084021801a014435d86b300a601441a082e5002e003408180090352059c82a95d71ed21e2c01f89671c6a3d6200fd39500cd004e00c800d272a002c00480011d22001400e8081001a0064002801d00123a449ca800b000230f41a6801f0336025c0318489002632fa00fc0510032) (q (ReplayFast.packedGroup 3 0x1e401f400b8be2000a003c00307d20012001c2cf0c96003400280010022003c25980030682001c00d96a2800f0034008800f0966001400084ff00264c5401a400380220004027800d00160014001827b0232001c27f846701d216e2008c00d00160004003800f0022004c26e85b8802717942f584b30026001400093c30665004600782ff001a002c003800f003a03c401d804905320e3c1d480a4801f00040d3400d8e9e431c0088195001e1c14006400f800a000400a807e801b0654006874f218e006435985e50c52003c88d8e830069003e2f9800e802318a400880b909090046314874f000a431c0008467087e) (ReplayFast.packedGroup 0 0x9000a0004001800708ce002c0068003000e002c018400da446)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35689 : (runProg 6 (evenMask 217) (s35689,get4 s35689 0) p35689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z7691,(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R (R Z4518 u38 38) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),(R Z5231 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z185,Z3976,Z185,Z185⟩,⟨(R Z1072 u86 86),(R Z4751 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5349 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z6696 u118 118),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4155 u38 38),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1327,(R (R Z4941 u86 86) u96 96),Z1327,Z1327⟩,⟨Z2330,(R Z5547 u36 36),Z2330,Z2330⟩,⟨(R Z3224 u118 118),(R (R Z7177 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z590,Z4322,Z590,Z590⟩,⟨Z1506,(R Z5083 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2518 49),(R (R Z5757 u36 36) u38 38),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R Z7728 u118 118),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R Z4560 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1854,(R (R Z5262 u84 84) u96 96),Z1854,Z1854⟩,⟨(R u63 Z2815 63),(R (R Z6219 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4016 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R (R Z4788 u86 86) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),(R (R Z5374 u36 36) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6761 u18 18) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4196 u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1390,Z4975,Z1390,Z1390⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5604 u96 96),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4370,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1533,Z5135,Z1533,Z1533⟩,⟨(R u113 Z2538 113),(R Z5785 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3531,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3793,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4608 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1901,(R (R Z5282 u38 38) u84 84),Z1901,Z1901⟩,⟨(R Z2881 u24 24),(R Z6444 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z277,Z4072,Z277,Z277⟩,⟨Z1236,(R Z4864 u36 36),Z1236,Z1236⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5403 u86 86),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z6901 u18 18) u82 82),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R Z4237 u84 84),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨(R u124 Z1424 124),(R Z5016 u36 36),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2390,(R Z5668 u36 36),Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4426 u96 96),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1627 u24 24),(R Z5159 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),(R Z5815 u38 38),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,Z7335,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z147,Z3843,Z147,Z147⟩,⟨Z980,Z4694,Z980,Z980⟩,⟨Z1968,(R (R Z5317 u36 36) u86 86),Z1968,Z1968⟩,⟨(R u113 Z2952 113),(R Z6576 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4122 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1286,Z4920,Z1286,Z1286⟩,⟨(R Z2236 u108 108),(R Z5510 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z6934,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4276 u36 36) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1483,(R (R Z5062 u84 84) u96 96),Z1483,Z1483⟩,⟨Z2465,(R (R Z5717 u38 38) u96 96),Z2465,Z2465⟩,⟨Z3324,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z717,(R Z4472 u96 96),Z717,Z717⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5200 u84 84) u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2672 u36 36) u60 60),Z5968,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3639,(R Z7638 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3697,Z7701,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R Z4532 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,(R (R Z5237 u36 36) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2745 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z3986 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1085,(R Z4759 u38 38),Z1085,Z1085⟩,⟨Z2038,(R Z5355 u86 86),Z2038,Z2038⟩,⟨(R u124 (R u106 Z3003 106) 124),(R (R Z6748 u18 18) u82 82),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u88 Z391 88),Z4170,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,(R Z4946 u86 86),Z1341,Z1341⟩,⟨Z2342,(R Z5553 u38 38),Z2342,Z2342⟩,⟨(R Z3228 u118 118),(R (R (R Z7181 u18 18) u82 82) u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z599,(R Z4332 u36 36),Z599,Z599⟩,⟨Z1510,(R Z5093 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z5763 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R (R Z7264 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R Z7822 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R Z4572 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1867 u104 104),(R (R Z5267 u84 84) u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2840 127),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z4794 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2115 106),(R (R Z5379 u36 36) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3061 127),(R Z6816 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4204 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R Z4981 u36 36),Z1395,Z1395⟩,⟨Z2378,(R Z5613 u36 36),Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R (R Z7199 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4384 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5140 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),(R Z5792 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R (R Z7282 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z938,Z4628,Z938,Z938⟩,⟨Z1911,(R Z5288 u84 84),Z1911,Z1911⟩,⟨(R Z2885 u24 24),Z6518,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z288,(R Z4082 u36 36),Z288,Z288⟩,⟨Z1260,(R Z4872 u38 38),Z1260,Z1260⟩,⟨Z2191,(R Z5408 u86 86),Z2191,Z2191⟩,⟨Z3124,(R (R Z6906 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R Z4242 u84 84),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1447,(R Z5021 u38 38),Z1447,Z1447⟩,⟨Z2394,Z5683,Z2394,Z2394⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7230 u18 18) u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4436 u38 38),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1631 u24 24),(R Z5164 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),Z5834,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,(R Z7382 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨(R (R Z996 u18 18) u24 24),Z4706,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5330 u36 36) u86 86),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),Z6591,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4127 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z4926 u84 84) u96 96),Z1292,Z1292⟩,⟨Z2241,(R (R Z5532 u36 36) u96 96),Z2241,Z2241⟩,⟨Z3195,(R Z6975 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R Z4284 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,(R Z5068 u84 84),Z1493,Z1493⟩,⟨Z2477,(R (R Z5722 u38 38) u96 96),Z2477,Z2477⟩,⟨Z3359,(R (R Z7247 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z4480 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1749 106),(R (R Z5205 u84 84) u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2681 124),(R (R Z6036 u18 18) u82 82),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3645,Z7651,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7708,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z4540 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1810,(R (R Z5247 u84 84) u96 96),Z1810,Z1810⟩,⟨Z2768,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z199 1),Z3996,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z4774 u36 36) u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5363 u36 36) u86 86) u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u124 (R u106 Z3007 106) 124),(R (R Z6753 u18 18) u82 82),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨Z406,Z4178,Z406,Z406⟩,⟨Z1369,(R Z4951 u86 86),Z1369,Z1369⟩,⟨Z2347,(R Z5558 u38 38),Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4340,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1514,(R Z5106 u38 38),Z1514,Z1514⟩,⟨(R u113 Z2530 113),(R Z5774 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R (R Z7268 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R (R Z7830 u104 104) u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),(R Z4580 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,(R (R Z5272 u36 36) u84 84),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R (R Z6231 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,(R Z4056 u84 84),Z249,Z249⟩,⟨(R u88 Z1218 88),(R Z4816 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2167 106),(R (R Z5385 u38 38) u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 Z3101 124),(R Z6827 u118 118),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R (R Z4216 u36 36) u84 84),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1400,(R (R Z5002 u36 36) u96 96),Z1400,Z1400⟩,⟨Z2382,(R (R Z5653 u36 36) u96 96),Z2382,Z2382⟩,⟨(R u127 Z3258 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4400,Z669,Z669⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5148 u36 36) u38 38),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2547 49),(R Z5803 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z961,Z4646,Z961,Z961⟩,⟨Z1918,(R Z5302 u84 84),Z1918,Z1918⟩,⟨Z2912,Z6540,Z2912,Z2912⟩⟩,⟨⟨(R Z296 u86 86),Z4092,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1265,Z4900,Z1265,Z1265⟩,⟨Z2199,(R Z5414 u86 86),Z2199,Z2199⟩,⟨(R u127 Z3151 127),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4254 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R Z5028 u38 38),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5706,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7234 u18 18) u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u74 Z708 74),Z4450,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5191,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z5863,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,(R Z7442 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3873,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1048,Z4718,Z1048,Z1048⟩,⟨Z1978,(R Z5336 u86 86),Z1978,Z1978⟩,⟨Z2983,Z6663,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z346 79),Z4140,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1314 u10 10) u18 18),(R Z4932 u84 84),(R (R Z1314 u10 10) u18 18),(R (R Z1314 u10 10) u18 18)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z5537 u96 96),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨Z3200,(R Z6985 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z574,(R Z4298 u86 86),Z574,Z574⟩,⟨Z1497,(R Z5073 u86 86),Z1497,Z1497⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5742 u96 96),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3392,(R (R Z7251 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),Z4498,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1756 106),(R Z5222 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u124 Z2690 124),(R (R Z6172 u18 18) u82 82),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3665,(R Z7672 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R Z7714 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4552 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R Z5257 u84 84),Z1815,Z1815⟩,⟨Z2806,(R (R Z6212 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),(R Z4008 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R Z4779 u84 84),Z1141,Z1141⟩,⟨Z2083,(R (R Z5369 u86 86) u96 96),Z2083,Z2083⟩,⟨Z3018,(R (R (R Z6757 u18 18) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4190 u84 84) u86 86),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1376,(R Z4969 u36 36),Z1376,Z1376⟩,⟨Z2358,Z5583,Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R (R Z7191 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4356,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1518,(R Z5128 u36 36),Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R Z5779 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3512,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3763,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4600 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5277 u38 38) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z4064,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4855 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5391 u86 86),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u124 Z3112 124),(R Z6865 u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4230 u84 84),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1408,(R Z5011 u96 96),Z1408,Z1408⟩,⟨(R u106 Z2386 106),(R Z5660 u96 96),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3263 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z692 u10 10),Z4412,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5153 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z5808 u38 38),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z967 u84 84),Z4680,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z5307 u84 84),Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z6552 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4106,Z300,Z300⟩,⟨Z1274,(R Z4911 u36 36),Z1274,Z1274⟩,⟨Z2215,(R (R Z5464 u36 36) u38 38),Z2215,Z2215⟩,⟨(R u127 Z3162 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4266 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z5051,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5712 u36 36) u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R (R Z7238 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z713,Z4460,Z713,Z713⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5196 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z5907,Z2647,Z2647⟩,⟨Z3632,(R Z7576 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z176,Z3879,Z176,Z176⟩,⟨Z1065,(R Z4734 u84 84),Z1065,Z1065⟩,⟨Z2015,(R (R Z5342 u36 36) u86 86),Z2015,Z2015⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6675 u108 108),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z375,(R Z4148 u96 96),Z375,Z375⟩,⟨(R u74 Z1320 74),(R Z4937 u86 86),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2304,(R (R Z5542 u36 36) u38 38),Z2304,Z2304⟩,⟨Z3213,(R Z7032 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R Z586 u10 10),(R Z4310 u86 86),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1502,(R (R Z5078 u36 36) u86 86),Z1502,Z1502⟩,⟨(R u49 Z2509 49),(R Z5751 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R (R Z7256 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z4510,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5226 u38 38) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R Z7685 u118 118),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R Z7695 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R (R Z4520 u38 38) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,(R Z5232 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3978,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1074 u86 86),(R Z4752 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z5352 u86 86) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z2995 124),(R Z6703 u118 118),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4156 u38 38),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u74 Z1330 74),(R (R Z4942 u36 36) u86 86),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2338,(R Z5548 u36 36),Z2338,Z2338⟩,⟨(R Z3225 u118 118),(R (R Z7178 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z591 u10 10),(R Z4326 u96 96),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1507,(R Z5084 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2520 49),(R (R Z5758 u36 36) u38 38),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3445,(R (R Z7261 u18 18) u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R Z7732 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z4566 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1860,(R (R Z5263 u84 84) u96 96),Z1860,Z1860⟩,⟨(R u63 Z2826 63),(R (R Z6220 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z4789 u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),(R (R Z5376 u36 36) u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4198 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z4976,Z1392,Z1392⟩,⟨(R u106 Z2375 106),(R Z5607 u96 96),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3251 127),(R (R Z7196 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4374,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,Z5137,Z1536,Z1536⟩,⟨(R u113 Z2539 113),(R Z5787 u36 36),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3536,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4610 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1905,(R (R Z5284 u38 38) u84 84),Z1905,Z1905⟩,⟨(R Z2882 u24 24),Z6460,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z282,Z4074,Z282,Z282⟩,⟨Z1238,(R Z4865 u36 36),Z1238,Z1238⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5404 u86 86),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z6902 u18 18) u82 82),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4238 u84 84),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R u124 Z1430 124),(R Z5017 u36 36),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u106 Z2391 106),(R Z5669 u36 36),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3272 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4428 u96 96),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1628 u24 24),(R Z5160 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z5824,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z7338 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z152,Z3845,Z152,Z152⟩,⟨Z990,Z4696,Z990,Z990⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5323 u86 86),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z6579,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4124 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R (R Z4921 u84 84) u86 86),Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R Z5521 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,Z6971,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4278 u38 38) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R Z5063 u36 36) u84 84),Z1490,Z1490⟩,⟨Z2468,(R (R Z5719 u38 38) u96 96),Z2468,Z2468⟩,⟨Z3351,(R (R Z7244 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z721,(R Z4474 u36 36),Z721,Z721⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5202 u84 84) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2673 u36 36) u60 60),Z5996,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3641,(R Z7641 u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3699,(R Z7703 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R Z4534 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,(R (R Z5238 u38 38) u84 84),Z1800,Z1800⟩,⟨(R Z2750 u118 118),(R (R Z6200 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3988 u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1086,Z4764,Z1086,Z1086⟩,⟨Z2039,(R Z5359 u86 86),Z2039,Z2039⟩,⟨(R u124 Z3004 124),(R (R Z6749 u18 18) u82 82),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u88 Z393 88),Z4172,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1343,(R Z4947 u86 86),Z1343,Z1343⟩,⟨Z2343,(R Z5554 u38 38),Z2343,Z2343⟩,⟨(R Z3229 u118 118),(R (R (R Z7183 u18 18) u82 82) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4334 u38 38),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1511,Z5103,Z1511,Z1511⟩,⟨(R u113 Z2527 113),(R Z5764 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R Z4574 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1868 u108 108),(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2841 127),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),(R Z4795 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2116 106),(R (R Z5381 u36 36) u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3062 127),Z6819,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4206 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R Z4982 u38 38),Z1396,Z1396⟩,⟨(R u106 Z2379 106),(R Z5616 u36 36),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3255 127),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4388 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u96 96),(R Z5144 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2543 49),(R Z5793 u38 38),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z940,Z4630,Z940,Z940⟩,⟨Z1912,(R Z5289 u84 84),Z1912,Z1912⟩,⟨(R u88 Z2892 88),(R Z6526 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z291,(R Z4084 u36 36),Z291,Z291⟩,⟨Z1261,(R Z4873 u38 38),Z1261,Z1261⟩,⟨Z2192,(R Z5409 u86 86),Z2192,Z2192⟩,⟨(R u63 Z3127 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4244 u84 84),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1452,(R Z5024 u38 38),Z1452,Z1452⟩,⟨Z2398,Z5699,Z2398,Z2398⟩,⟨(R u127 Z3292 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z705,Z4438,Z705,Z705⟩,⟨Z1659,Z5168,Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z5853,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,Z7423,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3861,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R Z1975 u118 118),(R (R Z5331 u38 38) u86 86),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2961,(R Z6624 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z4130,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R (R Z4927 u36 36) u84 84),Z1295,Z1295⟩,⟨Z2249,(R (R Z5533 u38 38) u96 96),Z2249,Z2249⟩,⟨Z3196,Z6978,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R Z4290 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z5069 u84 84),Z1494,Z1494⟩,⟨Z2478,(R (R Z5724 u38 38) u96 96),Z2478,Z2478⟩,⟨Z3372,(R (R Z7248 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1752 106),(R (R Z5207 u84 84) u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2684 124),Z6054,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3647,(R (R Z7668 u104 104) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7710 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4542 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R (R Z5248 u36 36) u84 84),Z1812,Z1812⟩,⟨(R Z2774 u38 38),(R (R (R Z6207 u18 18) u82 82) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z4000,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),(R (R Z4775 u38 38) u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5364 u38 38) u86 86) u96 96),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u106 Z3008 106),(R (R Z6754 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4186,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1370,(R Z4957 u38 38),Z1370,Z1370⟩,⟨Z2348,Z5562,Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4346,Z618,Z618⟩,⟨Z1515,Z5114,Z1515,Z1515⟩,⟨(R u113 Z2531 113),(R Z5775 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R (R Z7269 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R (R Z7832 u104 104) u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R Z4588 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1886,(R (R Z5273 u36 36) u84 84),Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R (R Z6232 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z258,(R Z4058 u86 86),Z258,Z258⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4828 u36 36),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2168 106),(R (R Z5386 u38 38) u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u124 Z3106 124),(R Z6832 u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4218 u38 38) u84 84),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1402,(R (R Z5003 u38 38) u96 96),Z1402,Z1402⟩,⟨Z2383,(R (R Z5654 u38 38) u96 96),Z2383,Z2383⟩,⟨(R u127 Z3259 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4404,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5149 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5804 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R (R Z7287 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z964 u84 84),Z4648,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z5303 u84 84),Z1919,Z1919⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z297 u86 86),Z4098,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1267,(R Z4904 u84 84),Z1267,Z1267⟩,⟨Z2211,(R Z5416 u86 86),Z2211,Z2211⟩,⟨(R u127 Z3152 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4256 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,Z5032,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u74 Z709 74),Z4452,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5193 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z5865,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R Z7571 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3874,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1049,Z4720,Z1049,Z1049⟩,⟨Z1990,(R Z5337 u86 86),Z1990,Z1990⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z6667 u118 118),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,⟨Z1315,(R Z4933 u84 84),Z1315,Z1315⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z5538 u96 96),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨Z3201,Z6986,Z3201,Z3201⟩⟩,⟨⟨Z583,(R Z4300 u86 86),Z583,Z583⟩,⟨Z1499,(R Z5074 u86 86),Z1499,Z1499⟩,⟨(R Z2503 u108 108),(R Z5743 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3393,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),Z4500,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1757,(R Z5223 u84 84),Z1757,Z1757⟩,⟨(R Z2696 u84 84),(R (R Z6174 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3666,(R Z7676 u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R (R Z7716 u104 104) u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R (R Z4554 u36 36) u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4010 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R Z4780 u84 84),Z1142,Z1142⟩,⟨Z2102,(R (R Z5370 u86 86) u96 96),Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R (R Z6758 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4191 u84 84) u86 86),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1381,(R Z4970 u38 38),Z1381,Z1381⟩,⟨Z2364,(R (R Z5598 u36 36) u96 96),Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4358,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R Z5129 u38 38),Z1519,Z1519⟩,⟨(R u113 Z2535 113),(R Z5780 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4602 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5279 u38 38) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,Z6412,Z2871,Z2871⟩⟩,⟨⟨(R Z270 u38 38),Z4066,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4859 u36 36) u38 38),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5393 u86 86),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u124 Z3115 124),(R (R Z6867 u104 104) u118 118),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4232 u84 84),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1411,(R (R Z5012 u36 36) u38 38),Z1411,Z1411⟩,⟨(R u106 Z2387 106),(R Z5662 u96 96),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3264,(R (R Z7221 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z693 u10 10),Z4420,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5154 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5810 u38 38),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3581,(R (R Z7291 u18 18) u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z4684,Z969,Z969⟩,⟨Z1955,(R Z5309 u84 84),Z1955,Z1955⟩,⟨(R u113 Z2943 113),Z6556,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4108,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1282,(R Z4912 u38 38),Z1282,Z1282⟩,⟨Z2229,(R Z5469 u36 36),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4270 u86 86) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1480,Z5053,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5713 u36 36) u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R (R Z7239 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z714 74),Z4466,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z5962 u18 18) u82 82),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3633,Z7582,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z178,Z3880,Z178,Z178⟩,⟨Z1069,(R Z4741 u36 36),Z1069,Z1069⟩,⟨Z2016,(R (R Z5343 u38 38) u86 86),Z2016,Z2016⟩,⟨(R Z2990 u42 42),(R (R Z6683 u108 108) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4152 u36 36),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1321,(R Z4938 u86 86),Z1321,Z1321⟩,⟨Z2318,(R Z5543 u36 36),Z2318,Z2318⟩,⟨Z3216,(R (R Z7173 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z587 u10 10),Z4314,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1503,(R (R Z5079 u38 38) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R (R Z5753 u36 36) u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3403,(R (R Z7257 u18 18) u82 82),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R Z5227 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2712 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3688,(R Z7687 u118 118),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,Z7697,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R Z4522 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,(R Z5234 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2743 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z189,(R Z3982 u84 84),Z189,Z189⟩,⟨Z1075,(R Z4757 u96 96),Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R (R Z5353 u36 36) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2997 106),(R (R Z6714 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z385 88),Z4158,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u74 Z1333 74),(R (R Z4943 u38 38) u86 86),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2339,(R Z5550 u36 36),Z2339,Z2339⟩,⟨Z3226,(R (R Z7179 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u74 Z593 74),(R Z4328 u96 96),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1508,(R Z5085 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2524 49),(R (R Z5760 u36 36) u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7262 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R (R Z7752 u104 104) u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R Z4568 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5264 u84 84) u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R (R Z6223 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R Z4790 u38 38) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2112 106),(R (R Z5377 u36 36) u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3056 127),(R (R Z6763 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4200 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z4978,Z1393,Z1393⟩,⟨Z2376,(R (R Z5608 u36 36) u38 38),Z2376,Z2376⟩,⟨(R u127 Z3252 127),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4378 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1545,(R (R Z5138 u36 36) u96 96),Z1545,Z1545⟩,⟨(R u113 Z2540 113),(R Z5790 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,(R Z4612 u38 38),Z917,Z917⟩,⟨Z1906,(R Z5286 u84 84),Z1906,Z1906⟩,⟨(R Z2883 u24 24),Z6472,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z284,(R Z4078 u96 96),Z284,Z284⟩,⟨Z1257,(R Z4867 u36 36),Z1257,Z1257⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5405 u86 86),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z6904 u18 18) u82 82),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4239 u84 84),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u124 Z1436 124),(R Z5018 u36 36),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u106 Z2392 106),(R Z5671 u36 36),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3273 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4430 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1629,(R Z5161 u38 38),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z5828,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3594,Z7340,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z153,Z3847,Z153,Z153⟩,⟨(R (R Z992 u18 18) u24 24),Z4698,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z1972 u104 104),(R Z5328 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6584 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4125 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1288,(R Z4923 u84 84),Z1288,Z1288⟩,⟨(R Z2238 u108 108),(R Z5522 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z6973,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4280 u38 38) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R (R Z5064 u38 38) u84 84),Z1491,Z1491⟩,⟨Z2469,(R (R Z5720 u38 38) u96 96),Z2469,Z2469⟩,⟨Z3352,(R (R Z7245 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z4476 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5203 u84 84) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u124 Z2678 124),(R (R Z6034 u18 18) u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3642,(R Z7645 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,Z7704,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z4536 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R Z5244 u84 84),Z1808,Z1808⟩,⟨Z2764,(R (R Z6203 u18 18) u82 82),Z2764,Z2764⟩⟩,⟨⟨(R Z193 u84 84),Z3990,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1096,(R (R Z4768 u84 84) u86 86),Z1096,Z1096⟩,⟨Z2040,(R Z5360 u86 86),Z2040,Z2040⟩,⟨(R u124 (R u106 Z3005 106) 124),(R (R Z6751 u18 18) u82 82),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4174,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1364,(R Z4948 u86 86),Z1364,Z1364⟩,⟨Z2344,(R Z5555 u38 38),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R (R Z7184 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4336 u38 38),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1512,(R Z5104 u96 96),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z5765 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R Z7266 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R (R Z7828 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),(R Z4576 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5269 u36 36) u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z4052,Z244,Z244⟩,⟨Z1171,(R Z4796 u86 86),Z1171,Z1171⟩,⟨Z2122,(R (R Z5382 u38 38) u86 86),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z6822 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4210 u84 84) u96 96),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1397,(R Z4992 u36 36),Z1397,Z1397⟩,⟨(R u106 Z2380 106),Z5628,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3256 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4390,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5145 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2544 49),(R Z5795 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3543,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,Z4634,Z941,Z941⟩,⟨Z1913,(R Z5291 u84 84),Z1913,Z1913⟩,⟨(R u88 Z2903 88),(R Z6528 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4086 u38 38),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1262,(R Z4875 u38 38),Z1262,Z1262⟩,⟨Z2193,(R Z5411 u86 86),Z2193,Z2193⟩,⟨(R u63 Z3128 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4250 u84 84),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1455,(R Z5025 u38 38),Z1455,Z1455⟩,⟨Z2401,Z5701,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z706,Z4440,Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5187,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z5856,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,(R Z7427 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3866,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,Z4710,Z1025,Z1025⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5332 u86 86),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2965,(R Z6655 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z4136,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,(R (R Z4928 u38 38) u84 84),Z1301,Z1301⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z5534 u96 96),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨Z562,(R Z4292 u86 86),Z562,Z562⟩,⟨Z1495,(R Z5070 u84 84),Z1495,Z1495⟩,⟨Z2479,(R Z5727 u96 96),Z2479,Z2479⟩,⟨Z3373,(R (R Z7249 u18 18) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1753 106),(R (R Z5213 u38 38) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2685,(R Z6096 u118 118),Z2685,Z2685⟩,⟨Z3661,(R Z7669 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R Z7712 u104 104),(R u65 Z21 65)⟩,⟨Z758,(R Z4544 u96 96),Z758,Z758⟩,⟨Z1813,(R Z5254 u84 84),Z1813,Z1813⟩,⟨(R Z2776 u38 38),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z4002,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4776 u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5365 u86 86) u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u106 Z3010 106),(R (R Z6755 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4188,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,Z4966,Z1371,Z1371⟩,⟨Z2351,Z5574,Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R (R Z7189 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4350,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R Z5118 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R Z5776 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7836 u108 108),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R Z4590 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1892 u38 38),(R (R Z5274 u36 36) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6276 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z259,(R Z4060 u86 86),Z259,Z259⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4839 u36 36),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z5387 u38 38) u86 86),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u124 Z3108 124),(R Z6837 u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4222 u84 84),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1405,(R Z5008 u96 96),Z1405,Z1405⟩,⟨Z2384,(R Z5655 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z679,Z4406,Z679,Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5151 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5806 u38 38),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3575,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z965 u84 84),Z4676,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1920,(R Z5304 u84 84),Z1920,Z1920⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4100,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1268,(R Z4905 u86 86),Z1268,Z1268⟩,⟨Z2212,Z5419,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4258 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1471,Z5047,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5709 u36 36) u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z710 74),Z4454,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5194 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z5867,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,(R Z7573 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,⟨Z1063,Z4726,Z1063,Z1063⟩,⟨Z2001,(R Z5339 u86 86),Z2001,Z2001⟩,⟨(R Z2987 u60 60),(R Z6668 u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z366,Z4144,Z366,Z366⟩,⟨(R u74 Z1317 74),(R Z4934 u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2295,(R Z5539 u96 96),Z2295,Z2295⟩,⟨Z3203,(R Z6990 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z584,(R Z4302 u86 86),Z584,Z584⟩,⟨Z1500,(R Z5076 u86 86),Z1500,Z1500⟩,⟨(R Z2504 u104 104),(R Z5747 u96 96),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3395,(R (R Z7254 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1761,(R (R Z5224 u84 84) u96 96),Z1761,Z1761⟩,⟨Z2700,(R (R Z6176 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3680,(R (R Z7680 u108 108) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7717 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z4556 u36 36) u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1847,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1847,Z1847⟩,⟨(R u63 Z2811 63),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4012 u36 36),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z4781 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5372 u86 86) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4192 u84 84) u86 86),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1388,Z4971,Z1388,Z1388⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5599 u38 38) u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z643,Z4360,Z643,Z643⟩,⟨Z1520,Z5130,Z1520,Z1520⟩,⟨(R u113 Z2536 113),(R Z5782 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3527,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3765,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4604 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1899,(R (R Z5280 u38 38) u84 84),Z1899,Z1899⟩,⟨Z2873,Z6416,Z2873,Z2873⟩⟩,⟨⟨(R Z272 u38 38),Z4068,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4860 u36 36),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2179 106),(R Z5394 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6868 u104 104),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z4234 u84 84),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨(R Z1418 u60 60),(R Z5013 u36 36),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2388,(R (R Z5663 u36 36) u38 38),Z2388,Z2388⟩,⟨(R u63 Z3266 63),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4422,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5156 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z5811 u38 38),Z2594,Z2594⟩,⟨Z3586,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨Z978,Z4690,Z978,Z978⟩,⟨Z1957,(R Z5311 u84 84),Z1957,Z1957⟩,⟨(R u113 Z2946 113),(R Z6563 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4112,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1283,Z4916,Z1283,Z1283⟩,⟨Z2230,(R Z5472 u36 36),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z6916 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4272 u86 86) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1481,(R (R Z5057 u84 84) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5714 u36 36) u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R (R Z7240 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z715 74),Z4468,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1712,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1712,Z1712⟩,⟨(R Z2670 u36 36),(R (R Z5963 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,Z7633,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z180,Z3881,Z180,Z180⟩,⟨(R Z1070 u86 86),(R Z4742 u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,(R Z5346 u86 86),Z2019,Z2019⟩,⟨(R (R Z2991 u42 42) u60 60),(R (R Z6684 u108 108) u118 118),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4153 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u74 Z1324 74),(R Z4939 u86 86),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2319,(R Z5545 u36 36),Z2319,Z2319⟩,⟨Z3219,(R (R Z7175 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z588 u10 10),Z4316,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1504,(R Z5080 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R (R Z5755 u36 36) u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4514 u36 36) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),(R Z5229 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2717 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3689,Z7688,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z7699,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R Z4524 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,(R (R Z5236 u84 84) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2744 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3984 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1084,(R Z4758 u36 36),Z1084,Z1084⟩,⟨Z2029,(R (R Z5354 u38 38) u86 86),Z2029,Z2029⟩,⟨(R u124 Z3002 124),Z6719,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z390,Z4168,Z390,Z390⟩,⟨(R Z1336 u82 82),(R Z4944 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2341,(R Z5551 u38 38),Z2341,Z2341⟩,⟨(R Z3227 u118 118),(R (R Z7180 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4330 u36 36),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1509,(R Z5087 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R Z5762 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7753 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R Z4570 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5265 u84 84) u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2837 127),(R (R Z6224 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R Z4791 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),(R (R Z5378 u36 36) u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3057 127),Z6767,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4202 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z4980 u96 96),Z1394,Z1394⟩,⟨Z2377,(R Z5611 u36 36),Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R (R Z7198 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4380 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5139 u38 38) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2541,(R Z5791 u38 38),Z2541,Z2541⟩,⟨Z3539,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,(R Z4620 u38 38),Z922,Z922⟩,⟨Z1907,(R Z5287 u84 84),Z1907,Z1907⟩,⟨(R Z2884 u24 24),Z6497,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z286,(R Z4080 u96 96),Z286,Z286⟩,⟨Z1259,(R Z4870 u38 38),Z1259,Z1259⟩,⟨Z2189,(R Z5407 u86 86),Z2189,Z2189⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z6905 u18 18) u82 82),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R Z4240 u84 84),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5020 u36 36),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u106 Z2393 106),(R Z5676 u38 38),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3274 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4432 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1630 u24 24),(R Z5162 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),Z5832,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3595,(R Z7351 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z155,Z3848,Z155,Z155⟩,⟨(R Z995 u24 24),Z4700,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5329 u86 86) u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z6587,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4126 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1289,(R Z4924 u84 84),Z1289,Z1289⟩,⟨(R Z2240 u108 108),Z5531,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3194,Z6974,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R Z4282 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z5065 u84 84),Z1492,Z1492⟩,⟨Z2471,(R (R Z5721 u38 38) u96 96),Z2471,Z2471⟩,⟨Z3357,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z4478 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5204 u84 84) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2679,(R (R Z6035 u18 18) u82 82),Z2679,Z2679⟩,⟨Z3644,(R Z7650 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7706,(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R Z4538 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R Z5246 u84 84),Z1809,Z1809⟩,⟨Z2766,(R (R Z6204 u18 18) u82 82),Z2766,Z2766⟩⟩,⟨⟨Z194,Z3992,Z194,Z194⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z4773 u84 84) u96 96),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2050,(R Z5362 u86 86),Z2050,Z2050⟩,⟨(R u124 Z3006 124),(R (R Z6752 u18 18) u82 82),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R Z401 u104 104),Z4176,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R Z4949 u86 86),Z1366,Z1366⟩,⟨Z2345,(R Z5556 u38 38),Z2345,Z2345⟩,⟨(R u63 Z3234 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 Z605 74),Z4338,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1513,(R Z5105 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2529 113),(R Z5767 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7829 u104 104),Z35⟩,⟨(R u79 Z788 79),(R Z4578 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5271 u36 36) u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2847 127),(R (R Z6230 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,(R Z4054 u84 84),Z247,Z247⟩,⟨Z1181,(R Z4798 u86 86),Z1181,Z1181⟩,⟨Z2135,(R (R Z5384 u38 38) u86 86),Z2135,Z2135⟩,⟨(R u124 Z3099 124),Z6825,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4214 u36 36) u84 84),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1399,(R Z4993 u38 38),Z1399,Z1399⟩,⟨(R u106 Z2381 106),Z5649,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4392,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1551 u86 86),(R Z5147 u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2546 49),(R Z5802 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z4636,Z960,Z960⟩,⟨Z1917,(R Z5300 u84 84),Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u118 118),Z6530,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z295,(R Z4088 u38 38),Z295,Z295⟩,⟨Z1264,Z4898,Z1264,Z1264⟩,⟨Z2198,(R Z5412 u86 86),Z2198,Z2198⟩,⟨(R u63 Z3140 63),(R (R Z6909 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R Z4252 u84 84),Z512,Z512⟩,⟨Z1464,(R Z5026 u38 38),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5704,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z707,Z4448,Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z5859,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7430,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3868,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1046,Z4712,Z1046,Z1046⟩,⟨Z1977,(R Z5334 u86 86),Z1977,Z1977⟩,⟨Z2972,Z6659,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1311 u10 10),(R Z4929 u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5536 u96 96),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3199,Z6983,Z3199,Z3199⟩⟩,⟨⟨Z565,(R Z4294 u86 86),Z565,Z565⟩,⟨Z1496,(R Z5072 u84 84),Z1496,Z1496⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5728 u96 96),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3380,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1755 106),(R Z5218 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2687 124),(R (R Z6170 u18 18) u82 82),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3663,(R (R Z7671 u104 104) u118 118),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R (R Z7713 u104 104) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4550 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R Z5255 u84 84),Z1814,Z1814⟩,⟨(R Z2778 u38 38),(R (R Z6210 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4006 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,(R Z4778 u84 84),Z1129,Z1129⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5367 u86 86) u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u106 Z3011 106),(R (R Z6756 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4189 u84 84) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z4968 u96 96),Z1375,Z1375⟩,⟨Z2352,Z5581,Z2352,Z2352⟩,⟨(R u63 Z3240 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4354,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1517,(R Z5127 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2533 113),(R Z5778 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3510,(R (R Z7271 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z810 u96 96),(R Z4592 u38 38),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1893 u38 38),(R (R Z5276 u36 36) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z6283,Z2855,Z2855⟩⟩,⟨⟨Z261,Z4062,Z261,Z261⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4849 u36 36) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2170 106),(R (R Z5389 u38 38) u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3110 124),(R Z6846 u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4224 u84 84),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1406,(R Z5009 u96 96),Z1406,Z1406⟩,⟨(R u106 Z2385 106),(R Z5659 u96 96),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3261 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,Z4408,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5152 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z5807 u38 38),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3577,(R (R Z7289 u18 18) u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z966 u84 84),Z4678,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R Z5306 u84 84),Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z6551 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),Z4104,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1273,(R Z4910 u96 96),Z1273,Z1273⟩,⟨Z2214,(R Z5421 u36 36),Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4262 u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5711 u36 36) u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R Z7237 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z711,Z4456,Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5195 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z5870,Z2645,Z2645⟩,⟨Z3620,Z7574,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,⟨Z1064,Z4728,Z1064,Z1064⟩,⟨Z2002,(R (R Z5341 u86 86) u96 96),Z2002,Z2002⟩,⟨(R (R Z2988 u42 42) u60 60),Z6669,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4146 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1318,(R Z4936 u84 84),Z1318,Z1318⟩,⟨Z2300,(R Z5541 u96 96),Z2300,Z2300⟩,⟨Z3210,(R Z7028 u108 108),Z3210,Z3210⟩⟩,⟨⟨Z585,(R Z4304 u86 86),Z585,Z585⟩,⟨Z1501,(R (R Z5077 u86 86) u96 96),Z1501,Z1501⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5749 u96 96),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3397,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4504,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5225 u36 36) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,(R Z7683 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3730,(R (R Z7725 u108 108) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4558 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1848,(R (R Z5260 u84 84) u96 96),Z1848,Z1848⟩,⟨(R u63 Z2814 63),(R (R Z6218 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4014 u38 38),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z4783 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R (R (R Z5373 u36 36) u38 38) u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6760 u18 18) u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4194 u84 84),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1389,Z4973,Z1389,Z1389⟩,⟨(R Z2372 u38 38),(R Z5602 u96 96),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3249 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4366,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,Z5134,Z1532,Z1532⟩,⟨(R u113 Z2537 113),(R Z5783 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3528,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4606 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,(R (R Z5281 u38 38) u84 84),Z1900,Z1900⟩,⟨Z2880,Z6428,Z2880,Z2880⟩⟩,⟨⟨Z275,Z4070,Z275,Z275⟩,⟨Z1235,(R Z4862 u36 36),Z1235,Z1235⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5396 u86 86),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u124 Z3119 124),(R Z6883 u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4236 u84 84),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1423,(R Z5015 u36 36),Z1423,Z1423⟩,⟨Z2389,(R Z5664 u36 36),Z2389,Z2389⟩,⟨(R u63 Z3267 63),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,Z4424,Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5157 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5813 u38 38),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7295,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z979,Z4692,Z979,Z979⟩,⟨Z1959,(R (R Z5316 u86 86) u96 96),Z1959,Z1959⟩,⟨(R u113 Z2947 113),(R Z6564 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4120,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1285,Z4917,Z1285,Z1285⟩,⟨Z2235,Z5509,Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z6920,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4274 u36 36) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1482,(R Z5061 u84 84),Z1482,Z1482⟩,⟨Z2454,(R (R Z5716 u36 36) u96 96),Z2454,Z2454⟩,⟨Z3323,(R (R (R Z7241 u18 18) u82 82) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z716 74),(R Z4470 u96 96),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5199 u38 38) u84 84) u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z5964 u18 18) u82 82),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3637,(R Z7636 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,⟨(R Z1071 u86 86),Z4747,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5348 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z2992 124),Z6691,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4154 u38 38),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u74 Z1326 74),(R Z4940 u86 86),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2329,(R Z5546 u36 36),Z2329,Z2329⟩,⟨Z3222,(R (R Z7176 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R Z589 u10 10),Z4320,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1505,(R Z5082 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2515 49),(R (R Z5756 u36 36) u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R (R Z7259 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4516 u36 36) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),(R Z5230 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z6190 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,(R Z7690 u104 104),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35689 ok35689)
