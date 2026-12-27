import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 417827) (lf 112160387498008) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 14966816828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440295481) (lf 828755795830571050) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268778629) (lf 1134996726765027356) (lf 10268778629) (lf 10268778629)) (node (lf 16443187379) (lf 112162668757038) (lf 16443187379) (lf 16443187379)) (node (lf 120410684874907) (lf 122608834773062) (lf 120410684874907) (lf 120410684874907)) (lf 1007735)) (node (node (lf 15944596496403) (lf 136352865214584) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738222026781) (lf 1135017069743407162) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 666609716570521612) (lf 16577798375) (lf 16577798375)) (lf 3424537)) (node (node (lf 6107389979) (lf 136352864600080) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 963883577471844430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577312605488510992464) (lf 127554758180906) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359055))) (node (node (node (lf 1335431) (lf 89620666875920) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 109961632137244) (lf 12416508041) (lf 12416508041)) (node (lf 12470512451469747699730) (lf 15571083368) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315284712) (lf 8560226100085774745656) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11476885643) (lf 136350381572142) (lf 11476885643) (lf 11476885643)) (node (lf 65424767508519) (lf 13422690350) (lf 65424767508519) (lf 65424767508519)) (node (lf 8657805401) (lf 122609640112210) (lf 8657805401) (lf 8657805401)) (lf 1958111)) (node (node (lf 1253525) (lf 138549404860528) (lf 1253525) (lf 1253525)) (node (lf 516143) (lf 117661435084864) (lf 516143) (lf 516143)) (node (lf 15638257865) (lf 7674674273965792755724) (lf 15638257865) (lf 15638257865)) (lf 3162411)) (node (node (lf 51131384569877) (lf 702645109048705048) (lf 51131384569877) (lf 51131384569877)) (node (lf 1044949476249731208) (lf 860280996443275272) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880243) (lf 114361557975096) (lf 16577880243) (lf 16577880243)) (lf 3178845))) (node (node (node (lf 10000343173) (lf 878301993096364056) (lf 10000343173) (lf 10000343173)) (node (lf 1548459) (lf 109961632284700) (lf 1548459) (lf 1548459)) (node (lf 134154513055892) (lf 1099000916034355242) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980598971) (lf 1044938474623041596) (lf 16980598971) (lf 16980598971))) (node (node (lf 918820095354028164) (lf 109964250529850) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1515577) (lf 1135026961187029038) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 6789032397843495747592) (lf 1876163) (lf 1876163)) (lf 3162371)) (node (node (lf 12282159251) (lf 109961631989776) (lf 12282159251) (lf 12282159251)) (node (lf 178127595151426) (lf 119860459274330) (lf 178127595151426) (lf 178127595151426)) (node (lf 15906726059) (lf 97866467393556) (lf 15906726059) (lf 15906726059)) (lf 3178809)) (node (node (lf 10551816850932691550222) (lf 1134990677302951960) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8043708269824413548682) (lf 1004403881369075724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980549875) (lf 134153036005436) (lf 16980549875) (lf 16980549875)) (lf 3342691))) (node (node (node (lf 13355786375) (lf 1134996726496591896) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 1117004868243882012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553853078) (lf 1062954527768805432) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792889672658419772)) (node (node (lf 1204243) (lf 117658683621440) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 1117002670965456950) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 9127559176) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 84628054252200188107210760) (lf 109963377033232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027736546106338197510) (lf 136352864600176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 882786896999645204) (lf 15906676941) (lf 15906676941)) (lf 3195205)) (node (node (lf 1318945) (lf 112160387104792) (lf 1318945) (lf 1318945)) (node (lf 8707800064226900869260) (lf 1004418175557320724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896951) (lf 134154378182736) (lf 7986896951) (lf 7986896951)) (lf 3457393)))) (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 927825093638864920) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 14966898758) (lf 7583965263) (lf 7583965263)) (node (lf 66528305946681) (lf 8707709977384637136946) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1138699) (lf 4295344163) (lf 1138699) (lf 1138699)) (node (lf 12685090965) (lf 1135009369000722478) (lf 12685090965) (lf 12685090965)) (node (lf 1126021967331868826) (lf 1004418179181199434) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105595)) (node (node (lf 1243006692703223812) (lf 13691543664) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548475) (lf 927843785336537146) (lf 1548475) (lf 1548475)) (node (lf 16040911015) (lf 103363488743436) (lf 16040911015) (lf 16040911015)) (lf 3522845)) (node (node (lf 14698127515) (lf 119860458373136) (lf 14698127515) (lf 14698127515)) (node (lf 128107132035271) (lf 1117010363386036310) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990771) (lf 107764085456946) (lf 1990771) (lf 1990771)) (lf 3539279))) (node (node (node (lf 1597579) (lf 13086752784) (lf 1597579) (lf 1597579)) (node (lf 1908873) (lf 981870486713909276) (lf 1908873) (lf 1908873)) (node (lf 14430134419) (lf 16376389748) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 891816086486958140) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1155085) (lf 107214598045750) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 119860458373166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337443753263136) (lf 14966030424) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 8658067577)) (node (node (lf 1237015) (lf 83567178874896) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268288241696) (lf 138552156323904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016073) (lf 9002839847275296391180) (lf 16712016073) (lf 16712016073)) (lf 3359023)) (node (node (lf 85837127663781805736280076) (lf 8043483061248158040088) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 1004413776705437704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056519836713138) (lf 127555697705016) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 83567380529176) (lf 13221666949) (lf 13221666949)) (node (lf 15906349227) (lf 1116978477548437532) (lf 15906349227) (lf 15906349227)) (node (lf 48934106587207) (lf 122607492628530) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 1044943972181147718) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301739535) (lf 981886984287633466) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 918836590779252790) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 6936642379230459625480) (lf 1892547) (lf 1892547)) (lf 3227907)) (node (node (lf 14429905047) (lf 1116978477548142608) (lf 14429905047) (lf 14429905047)) (node (lf 1459221259480481796) (lf 963883583377424462) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 108861583835156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440955)) (node (node (lf 1564833) (lf 918834389742698520) (lf 1564833) (lf 1564833)) (node (lf 114912724082885) (lf 1098983321835044876) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712114405) (lf 127556503011396) (lf 16712114405) (lf 16712114405)) (lf 3260777))) (node (node (node (lf 13355901063) (lf 89620667170844) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357025861650) (lf 927827292662120476) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882073) (lf 122608163684412) (lf 66526426882073) (lf 66526426882073)) (lf 139105067245757)) (node (node (lf 3422773267) (lf 10939662400) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 9150512902146787754038) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638241477) (lf 747672310840082440) (lf 15638241477) (lf 15638241477)) (lf 3293453)) (node (node (lf 6789122479188201341064) (lf 1135009369000722448) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 113812943986823) (lf 981897982155374670) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 101166210285606) (lf 7584210991) (lf 7584210991)) (lf 3342661)) (node (node (lf 270365) (lf 1116976278525181976) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 1062972117538930708) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 15838576728) (lf 16712130791) (lf 16712130791)) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 981868289167409176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858317001) (lf 14966980688) (lf 114912858317001) (lf 114912858317001)) (node (lf 113643749955258445950943288) (lf 8560136028093227171896) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2885902347) (lf 13423108142) (lf 2885902347) (lf 2885902347)) (node (lf 103366442500244) (lf 117653516058670) (lf 103366442500244) (lf 103366442500244)) (node (lf 6241869853) (lf 1062972121162809418) (lf 6241869853) (lf 6241869853)) (lf 2105535)) (node (node (lf 10268876947) (lf 1117010366271782998) (lf 10268876947) (lf 10268876947)) (node (lf 1548445) (lf 9298276008120105762874) (lf 1548445) (lf 1548445)) (node (lf 9076870068535266164902) (lf 115458116829196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695)) (node (node (lf 14698111115) (lf 1117005965339246608) (lf 14698111115) (lf 14698111115)) (node (lf 114912455598217) (lf 122608700391487) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255332435) (lf 11946131506) (lf 8255332435) (lf 8255332435)) (lf 3293523))) (node (node (node (lf 1089541) (lf 117658683621392) (lf 1089541) (lf 1089541)) (node (lf 32438747488267) (lf 819740898383806492) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 122606687322150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 936852082760745020) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094170578948) (lf 981884785264377910) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 100617327796375) (lf 963883575726948398) (lf 100617327796375) (lf 100617327796375)) (node (lf 827459) (lf 134155384815704) (lf 827459) (lf 827459)) (lf 8658034801)) (node (node (lf 5838675991) (lf 963853888912556048) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 1135020364117164096) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 936825694481678348) (lf 7315742795) (lf 7315742795)) (lf 3522863)) (node (node (lf 720662262378037388) (lf 819738698689396760) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113813212455051) (lf 105012488011784) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724936103172250681444) (lf 108864268189756) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3490145))) (node (node (node (lf 1543577607) (lf 109961363873816) (lf 1543577607) (lf 1543577607)) (node (lf 1941645) (lf 981894680399265820) (lf 1941645) (lf 1941645)) (node (lf 12617969311018801217558) (lf 1004411580903374904) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 68727732084845) (lf 9002956978249003581520) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706443) (lf 1135009371618508858) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 927841584031465526) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 93467615510536) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 48929945346057) (lf 13422149648) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369576645) (lf 1135020369217814606) (lf 15369576645) (lf 15369576645)) (node (lf 1639371844329750628) (lf 9932865556) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3375425)) (node (node (lf 1564827) (lf 9150404799263056248856) (lf 1564827) (lf 1564827)) (node (lf 112713566560397) (lf 1004400583371014164) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549861) (lf 13288276038) (lf 16980549861) (lf 16980549861)) (lf 3195245))) (node (node (node (lf 13745036271623) (lf 112160655564828) (lf 13745036271623) (lf 13745036271623)) (node (lf 16308953267) (lf 1116978477548830748) (lf 16308953267) (lf 16308953267)) (node (lf 67626206978131) (lf 1004418178778546244) (lf 67626206978131) (lf 67626206978131)) (lf 1153060609606975724)) (node (node (lf 14161191059) (lf 138549404860480) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 9298276005921082507318) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008067021611204) (lf 846751502910849032) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457297)) (node (node (lf 828750302635278472) (lf 7516717072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 127008023109831) (lf 117661435297878) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 11140792358) (lf 16040943823) (lf 16040943823)) (lf 3293511)) (node (node (lf 4362346513) (lf 963880281621315608) (lf 4362346513) (lf 4362346513)) (node (lf 12322920481182758551566) (lf 14966636582) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880247) (lf 129757942218856) (lf 16577880247) (lf 16577880247)) (lf 3309941)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 1134990677303492632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 1826904) (lf 1728595) (lf 1728595)) (node (lf 113643749955257345633878072) (lf 909828285704781880) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11476770955) (lf 119857706909742) (lf 11476770955) (lf 11476770955)) (node (lf 134153036562580) (lf 13691846702) (lf 134153036562580) (lf 134153036562580)) (node (lf 1827035) (lf 122609505861712) (lf 1827035) (lf 1827035)) (lf 2056383)) (node (node (lf 86321931657349) (lf 1135026963804553306) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564735) (lf 13422690368) (lf 1564735) (lf 1564735)) (node (lf 1621357445551800420) (lf 129751768203276) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211559)) (node (node (lf 51129237069837) (lf 1135043453861691408) (lf 51129237069837) (lf 51129237069837)) (node (lf 936859236700815496) (lf 860264503768612872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846332147) (lf 103366441533496) (lf 16846332147) (lf 16846332147)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 138549404860432) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 900822190524940316) (lf 12550758539) (lf 12550758539)) (node (lf 16443285653) (lf 1004413778987139114) (lf 16443285653) (lf 16443285653)) (node (lf 8255135803) (lf 945859282015502396) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537246853) (lf 1116999922186387510) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651925158) (lf 117655261069358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 1099005865245966440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8657969217)) (node (node (lf 10268893331) (lf 1134990677302771728) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 138546787516480) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 1098955282677694476) (lf 7181262891) (lf 7181262891)) (lf 3277107)) (node (node (lf 846764701413179532) (lf 927825091356901400) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 129207314800843) (lf 1098983321566609416) (lf 129207314800843) (lf 129207314800843)) (node (lf 1675407239156768868) (lf 12617187388) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 89620399128600) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 927853683893977116) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 105015709204536) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 1062963868517236816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44532435656717) (lf 13691543616) (lf 44532435656717) (lf 44532435656717)) (node (lf 2039993) (lf 1116992771199598646) (lf 2039993) (lf 2039993)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 48932092846101) (lf 7516569616) (lf 48932092846101) (lf 48932092846101)) (node (lf 8412634141899923931268) (lf 1135024767264325718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639757) (lf 6936804515414115024916) (lf 139104127639757) (lf 139104127639757)) (lf 3506497)) (node (node (lf 1826967) (lf 837753101091291160) (lf 1826967) (lf 1826967)) (node (lf 130306155323533) (lf 1004413777510744084) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147507) (lf 13959364688) (lf 8121147507) (lf 8121147507)) (lf 3342701))) (node (node (node (lf 1188963496369373188) (lf 981891931620196380) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 133602945163411) (lf 109963377033262) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765561280206010400794) (lf 1099000917779185732) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1139548161054703804)) (node (node (lf 14161240211) (lf 13423108208) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 102262098100282) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535)) (lf 3195157)) (node (node (lf 1946378251) (lf 113263120072720) (lf 1946378251) (lf 1946378251)) (node (lf 8486466157489772093634) (lf 1135026966556016730) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856913489) (lf 103365502009386) (lf 62129856913489) (lf 62129856913489)) (lf 3244363)) (node (node (lf 10805805208) (lf 1135017067461705752) (lf 10805805208) (lf 10805805208)) (node (lf 131405666967751) (lf 14966734898) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150697582724241866934) (lf 891803991590617126) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 1117004867975446552) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125265038) (lf 13154902084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926621122665) (lf 8560118005998136262698) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13490004101) (lf 1135014318951071772) (lf 13490004101) (lf 13490004101)) (node (lf 12685041813) (lf 927843783054671918) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855771) (lf 122608834805830) (lf 138003407855771) (lf 138003407855771)) (lf 1007727)) (node (node (lf 15944596496389) (lf 138551887888419) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311931) (lf 112162669199418) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863)) (lf 3490073)) (node (node (lf 10537361555) (lf 138551887888400) (lf 10537361555) (lf 10537361555)) (node (lf 114912455614661) (lf 9150548944137946316878) (lf 114912455614661) (lf 114912455614661)) (node (lf 13577380161132323242064) (lf 134151828045866) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3440975))) (node (node (node (lf 1597575) (lf 100066497314832) (lf 1597575) (lf 1597575)) (node (lf 15637880999) (lf 112160655392796) (lf 15637880999) (lf 15637880999)) (node (lf 12470512453668770955282) (lf 15839256684) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854497302812360888) (lf 9002947957855609290808) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13624369291) (lf 138549404860462) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 136352864600110) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241853473) (lf 1062972121699680338) (lf 6241853473) (lf 6241853473)) (lf 1958079)) (node (node (lf 10537312389) (lf 1135043456478969976) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 119860458373184) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 828739303156154380) (lf 136904835899593) (lf 136904835899593)) (lf 3244331)) (node (node (lf 51131384569869) (lf 900805697581842456) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 860288693024784392) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 115461069619256) (lf 16846315731) (lf 16846315731)) (lf 3293533))) (node (node (node (lf 13221568645) (lf 837759151089598488) (lf 13221568645) (lf 13221568645)) (node (lf 1400973) (lf 112160655540252) (lf 1400973) (lf 1400973)) (node (lf 134154513055892) (lf 1004410480989077554) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 1098981670956793916) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 112162669617210) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 138546787516462) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 6936606350433440595976) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 14429642899) (lf 112160655245328) (lf 14429642899) (lf 14429642899)) (node (lf 178125514752004) (lf 13691846768) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)) (lf 3309881)) (node (node (lf 1319067) (lf 6863008534118911098904) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 122604942458892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007283) (lf 114362363281476) (lf 2007283) (lf 2007283)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 89620667023388) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1135019266753396764) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1062972119954849848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 1543675923) (lf 117660831105088) (lf 1543675923) (lf 1543675923)) (node (lf 33539064422427) (lf 1135017069474971702) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549)) (lf 3178765)) (node (node (lf 84122774184073) (lf 1116992771199516688) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504384708614) (lf 138551887888496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484301) (lf 936830092259754004) (lf 16980484301) (lf 16980484301)) (lf 3227973)) (node (node (lf 2214830105) (lf 927825091357048856) (lf 2214830105) (lf 2214830105)) (node (lf 1062963875027697804) (lf 122605479329812) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798647) (lf 14093582418) (lf 7986798647) (lf 7986798647)) (lf 3482023)))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 30239724199943) (lf 9150512885654113337368) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436465169) (lf 13557555274) (lf 5436465169) (lf 5436465169)) (node (lf 70926621024345) (lf 7674692312553558081592) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 2885787659) (lf 10939269166) (lf 2885787659) (lf 2885787659)) (node (lf 16443220153) (lf 13422297134) (lf 16443220153) (lf 16443220153)) (node (lf 1126021967331803290) (lf 122609103208522) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105591)) (node (node (lf 1243008891726479364) (lf 138552156643452) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107357) (lf 9298086856935755857978) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959)) (lf 3359007)) (node (node (lf 12550627475) (lf 13691125776) (lf 12550627475) (lf 12550627475)) (node (lf 114912455614601) (lf 9298276023513268551766) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679251) (lf 111062620389426) (lf 7852679251) (lf 7852679251)) (lf 3162451))) (node (node (node (lf 1335443) (lf 13423370256) (lf 1335443) (lf 1335443)) (node (lf 15637880969) (lf 85769423536156) (lf 15637880969) (lf 15637880969)) (node (lf 16309248211) (lf 1004403883113906214) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410180968632) (lf 7674755365147364638780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15944059559947) (lf 109964250497078) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 13691125806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337443484827680) (lf 127556167467096) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 8658067569)) (node (node (lf 1677910035) (lf 109961363521552) (lf 1677910035) (lf 1677910035)) (node (lf 11806492703664705601568) (lf 963883575726948416) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117020816129425608) (lf 7674692288364302270476) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440943)) (node (node (lf 86322065875085) (lf 702645112269930520) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519691862294538) (lf 945860934235734024) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2007157) (lf 129754720993336) (lf 2007157) (lf 2007157)) (lf 3408225))) (node (node (node (lf 882786900221427845) (lf 107212584779800) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15906201741) (lf 112163609083932) (lf 15906201741) (lf 15906201741)) (node (lf 65426915254343) (lf 1062972119552196658) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846119099) (lf 936859779073704010) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301723147) (lf 102265521045562) (lf 5301723147) (lf 5301723147)) (node (lf 1405189058262908952) (lf 9150422830154240180278) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515)) (lf 3260675)) (node (node (lf 7896026202252887867526) (lf 1134992876326060048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13758963909) (lf 981897981886939214) (lf 13758963909) (lf 13758963909)) (node (lf 1941613) (lf 111060607123476) (lf 1941613) (lf 1941613)) (lf 3506491)) (node (node (lf 1826977) (lf 7600878297068635340824) (lf 1826977) (lf 1826977)) (node (lf 130306155323595) (lf 1099000914021089292) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712114405) (lf 129755526299716) (lf 16712114405) (lf 16712114405)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 107212853215260) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319406406267060242) (lf 9150512887853136592924) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120901657) (lf 1004411581708681284) (lf 8120901657) (lf 8120901657)) (lf 141304224719085)) (node (node (lf 5570453523) (lf 13087146048) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 963870383332311094) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443613413) (lf 6936777487219280986120) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 720660063086346376) (lf 13422297104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023060679) (lf 113263388786766) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927727) (lf 103365233573926) (lf 7449927727) (lf 7449927727)) (lf 3162439)) (node (node (lf 2214797329) (lf 1134990677303099416) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 1098983322371915796) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 16375513176) (lf 16712130775) (lf 16712130775)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 9150566928849641881624) (lf 12282290311) (lf 12282290311)) (node (lf 14027440332) (lf 14094426194) (lf 14027440332) (lf 14027440332)) (node (lf 113643749955258445950812216) (lf 9002857885863061717048) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5033517067) (lf 13691543598) (lf 5033517067) (lf 5033517067)) (node (lf 134153036562610) (lf 7516717102) (lf 134153036562610) (lf 134153036562610)) (node (lf 68725718605853) (lf 1099000918181838922) (lf 68725718605853) (lf 68725718605853)) (lf 2056439)) (node (node (lf 10537312403) (lf 1117010368419266646) (lf 10537312403) (lf 10537312403)) (node (lf 2072765) (lf 13691846720) (lf 2072765) (lf 2072765)) (node (lf 1908841) (lf 9395961868) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 14698373275) (lf 1117010363385823248) (lf 14698373275) (lf 14698373275)) (node (lf 128106595131529) (lf 122609640030271) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255332403) (lf 127555295051826) (lf 8255332403) (lf 8255332403)) (lf 3359063))) (node (node (node (lf 872488965) (lf 119857706909712) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 900819991501651996) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443400389) (lf 1099000915765919782) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 8560226102284798001212) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246859) (lf 100066497790006) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418983) (lf 113257214492718) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 129757338239068) (lf 876647) (lf 876647)) (lf 1056889)) (node (node (lf 3691175955) (lf 981868287690473488) (lf 3691175955) (lf 3691175955)) (node (lf 614467) (lf 1117010363385823296) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 9002947933666353479692) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 846764701413228692) (lf 83567179055128) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 129207314784459) (lf 122604674056200) (lf 129207314784459) (lf 129207314784459)) (node (lf 1675407239156768882) (lf 111063291478076) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 109964250251288) (lf 2617319431) (lf 2617319431)) (node (lf 15906349197) (lf 109961632677916) (lf 15906349197) (lf 15906349197)) (node (lf 12618104419557713788950) (lf 1004413779926663224) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727732019293) (lf 114355384025168) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13892706439) (lf 13422297123) (lf 13892706439) (lf 13892706439)) (node (lf 12416639129) (lf 963870381587300406) (lf 12416639129) (lf 12416639129)) (node (lf 1990851) (lf 97865662087176) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 18143619751945) (lf 13690585104) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490495621) (lf 981902379933450326) (lf 13490495621) (lf 13490495621)) (node (lf 1639378441600868458) (lf 127553281785876) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408193)) (node (node (lf 1826971) (lf 9297978751853001097240) (lf 1826971) (lf 1826971)) (node (lf 130305886871693) (lf 860288693830090772) (lf 130305886871693) (lf 130305886871693)) (node (lf 2072821) (lf 114362765934666) (lf 2072821) (lf 2072821)) (lf 3244397))) (node (node (node (lf 13745036271621) (lf 927831143905607708) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550824083) (lf 1134992876326748188) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978123) (lf 122608700555332) (lf 67626206978123) (lf 67626206978123)) (lf 9445872513900345131196)) (node (node (lf 12013723795) (lf 138551552344128) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 109963645550650) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 936823495189987336) (lf 1892455) (lf 1892455)) (lf 3490065)) (node (node (lf 828750302635262088) (lf 136347495432208) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 118211393151111) (lf 1117010369023246422) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 11140825126) (lf 16040911055) (lf 16040911055)) (lf 3342663)) (node (node (lf 270353) (lf 981894680130830360) (lf 270353) (lf 270353)) (node (lf 12322920481182758518798) (lf 12819185706) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577781975) (lf 134155988795496) (lf 16577781975) (lf 16577781975)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 10939293712) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 9298275989428408090648) (lf 1515687) (lf 1515687)) (node (lf 50033618214931) (lf 1564764) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554793) (lf 7748569360841078079544) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624254603) (lf 7516569635) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 113263120072750) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 114362027835472) (lf 1827031) (lf 1827031)) (lf 2023663)) (node (node (lf 10537345173) (lf 1135026965952036954) (lf 10537345173) (lf 10537345173)) (node (lf 532543) (lf 136352864600128) (lf 532543) (lf 532543)) (node (lf 1621361843598311524) (lf 134149814779916) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3227943)) (node (node (lf 51129505521677) (lf 702645107840745496) (lf 51129505521677) (lf 51129505521677)) (node (lf 8560226109437932765320) (lf 860268901815189512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662547) (lf 107764488110136) (lf 16443662547) (lf 16443662547)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 734172511369134104) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 918836589034422300) (lf 15772115115) (lf 15772115115)) (node (lf 16376283332) (lf 1004418177033715754) (lf 16376283332) (lf 16376283332)) (node (lf 16980599027) (lf 103360267747388) (lf 16980599027) (lf 16980599027))) (node (node (lf 112710479093893) (lf 1135007172595253302) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 1117010363385823278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 1099008066416705644) (lf 1892581) (lf 1892581)) (lf 1056833)) (node (node (lf 10268893319) (lf 85764994203664) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 1135043453861691456) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 9003056020057410568204) (lf 16040960235) (lf 16040960235)) (lf 3309875)) (node (node (lf 221207) (lf 963853888912736280) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 1099000913752653832) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712114419) (lf 12617220156) (lf 16712114419) (lf 16712114419)) (lf 3228003))) (node (node (node (lf 9597689991) (lf 107212585173016) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 963882480913006620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951430) (lf 122607895248952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 1098992666073071696) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035172900632860393480) (lf 13690757184) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622809) (lf 1135007169977516086) (lf 16711622809) (lf 16711622809)) (node (lf 7852597349) (lf 108860778528776) (lf 7852597349) (lf 7852597349)) (lf 3227913)) (node (node (lf 48932092911641) (lf 136347495284752) (lf 48932092911641) (lf 48932092911641)) (node (lf 1630279) (lf 119860190117978) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 7674674278363839266836) (lf 16980484331) (lf 16980484331)) (lf 3522881)) (node (node (lf 1564815) (lf 9150422813661565763608) (lf 1564815) (lf 1564815)) (node (lf 130305886822541) (lf 936853735786283028) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 13959397456) (lf 8121147479) (lf 8121147479)) (lf 3211631))) (node (node (node (lf 10268778631) (lf 89620667564060) (lf 10268778631) (lf 10268778631)) (node (lf 8929061901273685835922) (lf 1116992771199516718) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696388745191374874) (lf 1004413780866187334) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1153060609204256956)) (node (node (lf 14161436819) (lf 13423370352) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 1116994970222854202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 6789068428839538032652) (lf 7986798631) (lf 7986798631)) (lf 3277077)) (node (node (lf 3959660571) (lf 117661166649360) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 136353133035632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084186217) (lf 111062083518506) (lf 70926084186217) (lf 70926084186217)) (lf 3260747)) (node (node (lf 1335331) (lf 927853683625541656) (lf 1335331) (lf 1335331)) (node (lf 114912858267791) (lf 12819300408) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 8707755006783841157158) (lf 2039929) (lf 2039929)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 1135019266484961304) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 14966882372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077785) (lf 8560118010396182773810) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13490135177) (lf 100066497314862) (lf 13490135177) (lf 13490135177)) (node (lf 16443220147) (lf 102262098051118) (lf 16443220147) (lf 16443220147)) (node (lf 1126021967331868874) (lf 1099000917913403462) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 974959)) (node (node (lf 10182728842672787832836) (lf 138551888207996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 1117004870257147962) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 97865930522636) (lf 15638257831) (lf 15638257831)) (lf 3391773)) (node (node (lf 10537361547) (lf 113263388508176) (lf 10537361547) (lf 10537361547)) (node (lf 128106595147973) (lf 1117005965339525198) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323209296) (lf 101167015591986) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3457359))) (node (node (node (lf 1204363) (lf 102265520603152) (lf 1204363) (lf 1204363)) (node (lf 1515657) (lf 927827290380156956) (lf 1515657) (lf 1515657)) (node (lf 14698602707) (lf 15839518828) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 945857082723811384) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624500363) (lf 837769597188259894) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258023) (lf 138551887888430) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585337443753328720) (lf 1098993770618060882) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 9445859000902036996286)) (node (node (lf 1286293) (lf 702645106632753168) (lf 1286293) (lf 1286293)) (node (lf 1564855) (lf 13691125824) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 828739303424589836) (lf 16712016101) (lf 16712016101)) (lf 3309867)) (node (node (lf 85835946946058649289785356) (lf 918820096091324440) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 58829979639883) (lf 891817738707189768) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 12348751928) (lf 16846315699) (lf 16846315699)) (lf 3342685))) (node (node (node (lf 10000375941) (lf 83567178965016) (lf 10000375941) (lf 10000375941)) (node (lf 1941675) (lf 927827290380304412) (lf 1941675) (lf 1941675)) (node (lf 16376168596) (lf 1004411580500721714) (lf 16376168596) (lf 16376168596)) (node (lf 16846315707) (lf 9003056046445689634876) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973575) (lf 927843788759089210) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023607) (lf 1135043453861691438) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 630578720796672008) (lf 1925351) (lf 1925351)) (lf 3195139)) (node (node (lf 12282159239) (lf 927827290380009488) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259480481796) (lf 136353133691000) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 103364025614356) (lf 16846250187) (lf 16846250187)) (lf 3359035)) (node (node (lf 1319063) (lf 819738699360550936) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 105012756447244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980582645) (lf 13154058308) (lf 16980582645) (lf 16980582645)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 7896134290838605381660) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120901719) (lf 1098983324787834936) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672121417788)) (node (node (lf 3422724115) (lf 119857706909760) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232299) (lf 963882482657837110) (lf 67624059232299) (lf 67624059232299)) (node (lf 15906709733) (lf 129751499767816) (lf 15906709733) (lf 15906709733)) (lf 3195149)) (node (node (lf 88520954912905) (lf 102258876825616) (lf 88520954912905) (lf 88520954912905)) (node (lf 118211393167559) (lf 1135043458961997944) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135037413930598604) (lf 936830092528189460) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3260741)) (node (node (lf 2214830097) (lf 963853888912883736) (lf 2214830097) (lf 2214830097)) (node (lf 1062962225558880396) (lf 122605479362580) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986667575) (lf 753752) (lf 7986667575) (lf 7986667575)) (lf 3506545)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 56628540137479) (lf 963853890657894424) (lf 56628540137479) (lf 56628540137479)) (node (lf 62127843434513) (lf 14966931530) (lf 62127843434513) (lf 62127843434513)) (node (lf 66527500640313) (lf 846777890921480248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5033271307) (lf 4496818222) (lf 5033271307) (lf 5033271307)) (node (lf 16443187349) (lf 13690732590) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956382669815962) (lf 122609103241290) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105583)) (node (node (lf 1243008891927830532) (lf 113260637323342) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 111060070252556) (lf 16577781927) (lf 16577781927)) (lf 3408159)) (node (node (lf 14698111123) (lf 136353133035536) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147913) (lf 9298276025712291807322) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679219) (lf 114361155321906) (lf 7852679219) (lf 7852679219)) (lf 3227987))) (node (node (node (lf 1597587) (lf 13691543568) (lf 1597587) (lf 1597587)) (node (lf 127555698213000) (lf 1116978477548290076) (lf 127555698213000) (lf 127555698213000)) (node (lf 14698569875) (lf 1004410480183771174) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 7748569363040101335100) (lf 2056315) (lf 2056315))) (node (node (lf 15944059559941) (lf 112162401181750) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957927) (lf 136353133035566) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 129757338239064) (lf 876645) (lf 876645)) (lf 1056893)) (node (node (lf 1677910023) (lf 112160386777104) (lf 1677910023) (lf 1677910023)) (node (lf 11806492703664705568800) (lf 113257214492736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 882782498953134092) (lf 1925227) (lf 1925227)) (lf 3457327)) (node (node (lf 88521223348365) (lf 9150287705672744402968) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416455883) (lf 105012487979016) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867123) (lf 134152767569976) (lf 68727597867123) (lf 68727597867123)) (lf 3440993))) (node (node (node (lf 1105927) (lf 109961363611672) (lf 1105927) (lf 1105927)) (node (lf 1548429) (lf 927851484870721564) (lf 1548429) (lf 1548429)) (node (lf 48934106488855) (lf 1099000916571226162) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298289549712696230074) (lf 9002947967751213940810) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301723143) (lf 107214866874426) (lf 5301723143) (lf 5301723143)) (node (lf 1515703) (lf 109963377115190) (lf 1515703) (lf 1515703)) (node (lf 1990891) (lf 666607517815701512) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 1253401) (lf 102258474074128) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 113263120351310) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727060930667) (lf 114359142055956) (lf 68727060930667) (lf 68727060930667)) (lf 3522875)) (node (node (lf 1269911) (lf 7896026202248525037592) (lf 1269911) (lf 1269911)) (node (lf 114912724082829) (lf 12819005460) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 134153572876356) (lf 2040053) (lf 2040053)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 112160655302684) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 981870488190664732) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (lf 141304224719037)) (node (node (lf 10134659219) (lf 136350381572160) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 9150566945342316298294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 6936804508817045258248) (lf 15906676933) (lf 15906676933)) (lf 3375377)) (node (node (lf 828750302635278484) (lf 13690732560) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 118210990497927) (lf 1117005970976735310) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449731119) (lf 108862791794726) (lf 7449731119) (lf 7449731119)) (lf 3211591)) (node (node (lf 4362346521) (lf 112163609051160) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 1099000914557960212) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130743) (lf 15838576732) (lf 16712130743) (lf 16712130743)) (lf 3228021)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 9298140881439586730008) (lf 15503646887) (lf 15503646887)) (node (lf 14027440328) (lf 14966997074) (lf 14027440328) (lf 14027440328)) (node (lf 113643491687329514818043960) (lf 7674737348549831868472) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9597722763) (lf 13691805742) (lf 9597722763) (lf 9597722763)) (node (lf 134152768077972) (lf 136347495432238) (lf 134152768077972) (lf 134152768077972)) (node (lf 8389369885) (lf 1004418179583852624) (lf 8389369885) (lf 8389369885)) (lf 2056431)) (node (node (lf 10537312403) (lf 119857707090010) (lf 10537312403) (lf 10537312403)) (node (lf 16980091037) (lf 117661166649408) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642343) (lf 9395994636) (lf 66528037642343) (lf 66528037642343)) (lf 3522847)) (node (node (lf 8043618171440365453450) (lf 1135024762163740688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107132035209) (lf 14965997631) (lf 128107132035209) (lf 128107132035209)) (node (lf 7718199347) (lf 129754318340146) (lf 7718199347) (lf 7718199347)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 10939662352) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 918834390011133980) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14161584277) (lf 1004400584847409194) (lf 14161584277) (lf 14161584277)) (node (lf 8255332443) (lf 8707800054874742849596) (lf 8255332443) (lf 8255332443))) (node (node (lf 112710479093899) (lf 107214598438966) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968418967) (lf 1117005965339246638) (lf 135801968418967) (lf 135801968418967)) (node (lf 942183) (lf 134155384815708) (lf 942183) (lf 942183)) (lf 8658034753)) (node (node (lf 3691175943) (lf 83570400100368) (lf 3691175943) (lf 3691175943)) (node (lf 680003) (lf 1135024762163740736) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 76971988680716) (lf 7449960523) (lf 7449960523)) (lf 3195187)) (node (node (lf 846764701413228684) (lf 109961363701784) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 120410282221707) (lf 1044940126038065160) (lf 120410282221707) (lf 120410282221707)) (node (lf 1675405039932162148) (lf 114361826410556) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 963859940656201752) (lf 4764803079) (lf 4764803079)) (node (lf 129754989936780) (lf 1117002669220626460) (lf 129754989936780) (lf 129754989936780)) (node (lf 12618104419557713690646) (lf 1004417078461595704) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727732019261) (lf 1044949469739286608) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 113259295359110) (lf 13422321728) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622839) (lf 981884780365217846) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 101164197019656) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 31337759285257) (lf 113254932529168) (lf 31337759285257) (lf 31337759285257)) (node (lf 15369609413) (lf 117661166862422) (lf 15369609413) (lf 15369609413)) (node (lf 1639378441399517284) (lf 129752305074196) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440961)) (node (node (lf 1237135) (lf 837753097870065688) (lf 1237135) (lf 1237135)) (node (lf 130306155323589) (lf 1004406080929234964) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 13556711498) (lf 2007269) (lf 2007269)) (lf 3260781))) (node (node (node (lf 9739988966106397196292) (lf 963859940924637212) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16308986035) (lf 9298275991627431346204) (lf 16308986035) (lf 16308986035)) (node (lf 51133398212635) (lf 122608700588100) (lf 51133398212635) (lf 51133398212635)) (lf 1153060609606975676)) (node (node (lf 14161207443) (lf 113263120769102) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 112162668806202) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449944167) (lf 9002947931467330224136) (lf 7449944167) (lf 7449944167)) (lf 3522833)) (node (node (lf 1269787) (lf 138546787123216) (lf 1269787) (lf 1269787)) (node (lf 127007486173319) (lf 1135024767532761174) (lf 127007486173319) (lf 127007486173319)) (node (lf 131407344877774) (lf 97867943788586) (lf 131407344877774) (lf 131407344877774)) (lf 3162443)) (node (node (lf 532513) (lf 109961364242456) (lf 532513) (lf 532513)) (node (lf 114912858300615) (lf 14966669354) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781943) (lf 134156257230956) (lf 16577781943) (lf 16577781943)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 10939293760) (lf 1138823) (lf 1138823)) (node (lf 1368201) (lf 837755296490569756) (lf 1368201) (lf 1368201)) (node (lf 63227757748243) (lf 1826908) (lf 63227757748243) (lf 63227757748243)) (node (lf 141303956283625) (lf 936849883469054008) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11476787339) (lf 10939662382) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 117661166649390) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 122609505894480) (lf 1827023) (lf 1827023)) (lf 2023647)) (node (node (lf 10537345173) (lf 136350381572208) (lf 10537345173) (lf 10537345173)) (node (lf 516155) (lf 138551887888448) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 6936777489418304241676) (lf 136904835915977) (lf 136904835915977)) (lf 3309863)) (node (node (lf 33537050976269) (lf 6715317487938654404632) (lf 33537050976269) (lf 33537050976269)) (node (lf 1044945627757707400) (lf 12818907144) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 108863999754296) (lf 16443662515) (lf 16443662515)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 89620398587928) (lf 4630683653) (lf 4630683653)) (node (lf 15771984011) (lf 837755300114546716) (lf 15771984011) (lf 15771984011)) (node (lf 14094467220) (lf 122606955724842) (lf 14094467220) (lf 14094467220)) (node (lf 16980599019) (lf 1044938474623008828) (lf 16980599019) (lf 16980599019))) (node (node (lf 13758472325) (lf 102265520652346) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651826838) (lf 1135024762163740718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 5460866824533992112136) (lf 1925349) (lf 1925349)) (lf 17249050873)) (node (node (lf 12282175639) (lf 837755296490422288) (lf 12282175639) (lf 12282175639)) (node (lf 1728707) (lf 113263389507662) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 91269397528596) (lf 16846266603) (lf 16846266603)) (lf 3326259)) (node (node (lf 221199) (lf 83570400280600) (lf 221199) (lf 221199)) (node (lf 129206509461643) (lf 12818939916) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114419) (lf 127555966140476) (lf 16712114419) (lf 16712114419)) (lf 3260771))) (node (node (node (lf 10134560903) (lf 1116982327987077144) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 981896879422521372) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999917328870719638) (lf 122607895281720) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 9003056057440805912656) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035389081661512728588) (lf 13691805760) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16711622809) (lf 112163609296950) (lf 16711622809) (lf 16711622809)) (node (lf 7047258181) (lf 114358336749576) (lf 7047258181) (lf 7047258181)) (lf 3260681)) (node (node (lf 48932092846089) (lf 138546786975760) (lf 48932092846089) (lf 48932092846089)) (node (lf 47834057990151) (lf 1117012567778066522) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726093) (lf 828743701471100948) (lf 15906726093) (lf 15906726093)) (lf 3547567)) (node (node (lf 1826959) (lf 9297996766251510611992) (lf 1826959) (lf 1826959)) (node (lf 1062963875027697860) (lf 1004417076045676564) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147447) (lf 127557308317776) (lf 8121147447) (lf 8121147447)) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 107212853608476) (lf 110511187370119) (lf 110511187370119)) (node (lf 12685090995) (lf 102258876825646) (lf 12685090995) (lf 12685090995)) (node (lf 12765696388745191309338) (lf 1004418178912763974) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1056887)) (node (node (lf 7748434236364146507923) (lf 136352864952440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 112163609329722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)) (lf 3293461)) (node (node (lf 6107144219) (lf 119860189937680) (lf 6107144219) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 138552156323952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722695761) (lf 114360618450986) (lf 62129722695761) (lf 62129722695761)) (lf 3293515)) (node (node (lf 319523) (lf 963882480644571160) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 14966784056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440393833) (lf 9002947947960004640806) (lf 66528440393833) (lf 66528440393833)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 7896134288639582126104) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 13289119814) (lf 1712209) (lf 1712209)) (node (lf 66528306077753) (lf 8560136024794692288562) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 900803497552822404) (lf 102265520603182) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443138197) (lf 1116994970222805038) (lf 16443138197) (lf 16443138197)) (node (lf 999919527894007962) (lf 1004417079669555274) (lf 999919527894007962) (lf 999919527894007962)) (lf 14093889000144529899582)) (node (node (lf 1243008891927830546) (lf 138551887888451) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 68723839311901) (lf 1135019268766662714) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 101164465455116) (lf 16040911047) (lf 16040911047)) (lf 3490077)) (node (node (lf 12550643867) (lf 117661435084816) (lf 12550643867) (lf 12550643867)) (node (lf 110514274869385) (lf 9150566962934502342742) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132188991568) (lf 103366038880306) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3490127))) (node (node (node (lf 1335435) (lf 10939269136) (lf 1335435) (lf 1335435)) (node (lf 1908921) (lf 963856087935991836) (lf 1908921) (lf 1908921)) (node (lf 16309215443) (lf 16376127604) (lf 16309215443) (lf 16309215443)) (node (lf 1121531563521933496) (lf 101161244491832) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7453250302387237781643) (lf 100066497396790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 117661435084846) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585337443753328672) (lf 1099000918718709842) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 2105473)) (node (node (lf 1220741) (lf 819738698689216528) (lf 1220741) (lf 1220741)) (node (lf 11806492703664705601592) (lf 136353133035584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241481) (lf 8560117989505461846028) (lf 15638241481) (lf 15638241481)) (lf 3326251)) (node (node (lf 85837127663781805736280084) (lf 7895909108658213191704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081278475) (lf 909832137216704520) (lf 50033081278475) (lf 50033081278475)) (node (lf 16309182643) (lf 12348784696) (lf 16309182643) (lf 16309182643)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 89620398735384) (lf 13221601413) (lf 13221601413)) (node (lf 12684976269) (lf 85769423683612) (lf 12684976269) (lf 12684976269)) (node (lf 1761367) (lf 1004418177570586674) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 9002947965552190685254) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 963872585778118714) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 837769590544482358) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 81372987424776) (lf 1990887) (lf 1990887)) (lf 3219847)) (node (node (lf 14429642887) (lf 85769423388688) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259480481796) (lf 138552156946556) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 107762072190996) (lf 15772246187) (lf 15772246187)) (lf 3391803)) (node (node (lf 1319055) (lf 900819991233216536) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1044940126306500620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980582645) (lf 13154091076) (lf 16980582645) (lf 16980582645)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 837759151358033948) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 8043708243428550230044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973401625) (lf 1099000916973879352) (lf 5973401625) (lf 5973401625)) (lf 139105067245805)) (node (node (lf 5570207763) (lf 119859854393408) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232283) (lf 1117004869988712502) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443580645) (lf 134149546344456) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 101715094446217) (lf 109963645501456) (lf 101715094446217) (lf 101715094446217)) (node (lf 127007486189767) (lf 963883583645859918) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 97867675353126) (lf 7584211023) (lf 7584211023)) (lf 3293509)) (node (node (lf 4362346525) (lf 83570400428056) (lf 4362346525) (lf 4362346525)) (node (lf 1062963875027648652) (lf 1044940126843371540) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130803) (lf 15570108504) (lf 16712130803) (lf 16712130803)) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 9298122867041077215256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583965201) (lf 13960208464) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950943320) (lf 846777891189915704) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 2885804043) (lf 13086752814) (lf 2885804043) (lf 2885804043)) (node (lf 16443220117) (lf 113254932676654) (lf 16443220117) (lf 16443220117)) (node (lf 8389369947) (lf 1062960575552520266) (lf 8389369947) (lf 8389369947)) (lf 2105567)) (node (node (lf 86321931657363) (lf 117658683834454) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107357) (lf 1135009369001164858) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 114358605185036) (lf 15503777959) (lf 15503777959)) (lf 3440927)) (node (node (lf 12550627467) (lf 138552156323856) (lf 12550627467) (lf 12550627467)) (node (lf 128107132035269) (lf 1135043453861691504) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986896947) (lf 11946098738) (lf 7986896947) (lf 7986896947)) (lf 3277139))) (node (node (node (lf 7158066364012550996100) (lf 113260637044752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1134992876326207516) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 122606687289382) (lf 16309182611) (lf 16309182611)) (node (lf 8389615731) (lf 936852082492309564) (lf 8389615731) (lf 8389615731))) (node (node (lf 1206973497100812292) (lf 963870386754863158) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669491) (lf 138552156323886) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 134153237332056) (lf 942181) (lf 942181)) (lf 8658067521)) (node (node (lf 3691192343) (lf 927825091356721168) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 1117005965339246656) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 936825694213242892) (lf 7449976939) (lf 7449976939)) (lf 3506479)) (node (node (lf 6936696433977169445004) (lf 9297861658262689251352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129206509478091) (lf 122604674023432) (lf 129206509478091) (lf 129206509478091)) (node (lf 13724936103172250681444) (lf 107764756545596) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3473761))) (node (node (node (lf 1006706695) (lf 109962102767640) (lf 1006706695) (lf 1006706695)) (node (lf 1941693) (lf 963880281889751068) (lf 1941693) (lf 1941693)) (node (lf 47834326425623) (lf 1004410481391730744) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 945870276863344720) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 1116994973108994106) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 112162400370742) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 13745439023113) (lf 4295344144) (lf 13745439023113) (lf 13745439023113)) (node (lf 112713432342661) (lf 1117005970708299854) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930661) (lf 9932832788) (lf 68727060930661) (lf 68727060930661)) (lf 3350935)) (node (node (lf 1269903) (lf 819738702581776408) (lf 1269903) (lf 1269903)) (node (lf 130305886871749) (lf 14966489108) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980549861) (lf 114362497499206) (lf 16980549861) (lf 16980549861)) (lf 3178861))) (node (node (node (lf 1122313) (lf 112161126055964) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 1004417079266902084) (lf 51133398278219) (lf 51133398278219)) (lf 139104664527037)) (node (node (lf 12013707411) (lf 136352529055808) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1116992771199991862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 7674674271766769500168) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 828746454143238280) (lf 113254932676624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127007083520135) (lf 981902380201885782) (lf 127007083520135) (lf 127007083520135)) (node (lf 110620845065368920025317422) (lf 114360350015526) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260743)) (node (node (lf 270361) (lf 927851484602286104) (lf 270361) (lf 270361)) (node (lf 43435743043599) (lf 12819152934) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880279) (lf 16375513180) (lf 16577880279) (lf 16577880279)) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 1116976278525575192) (lf 15503515783) (lf 15503515783)) (node (lf 14027423944) (lf 1564760) (lf 14027423944) (lf 14027423944)) (node (lf 113643749955258445145505848) (lf 7674755362948341383224) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403029131) (lf 113262784528430) (lf 10403029131) (lf 10403029131)) (node (lf 134153036513428) (lf 138546787123246) (lf 134153036513428) (lf 134153036513428)) (node (lf 1567320846287716380) (lf 114362027802704) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2056415)) (node (node (lf 1220755) (lf 1117012567442522202) (lf 1220755) (lf 1220755)) (node (lf 16980091037) (lf 119860189937728) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642341) (lf 127552744914956) (lf 66528037642341) (lf 66528037642341)) (lf 3162407)) (node (node (lf 1286173) (lf 136347495825424) (lf 1286173) (lf 1286173)) (node (lf 1044949476249747652) (lf 134155384815679) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 136350381572112) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 9150404801462079504412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443400341) (lf 1004410480452206634) (lf 16443400341) (lf 16443400341)) (node (lf 8255332411) (lf 9002947960054632546364) (lf 8255332411) (lf 8255332411))) (node (node (lf 13758472331) (lf 1116992774085738550) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 1135020364117164078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 1062977068226936936) (lf 942187) (lf 942187)) (lf 1056881)) (node (node (lf 5838921751) (lf 1116976278524854288) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 136347495825472) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 1044912086343942156) (lf 8255266891) (lf 8255266891)) (lf 3227955)) (node (node (lf 846763051944411276) (lf 112160386957336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129206375243915) (lf 1062954524547579912) (lf 129206375243915) (lf 129206375243915)) (node (lf 1675407238955417700) (lf 115461338054716) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3162467))) (node (node (node (lf 2617434119) (lf 963877532842246168) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 1135017067730141212) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 1004418177973239864) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 1098992666073038928) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 44531361882121) (lf 13690732579) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515673) (lf 100063074844726) (lf 1515673) (lf 1515673)) (node (lf 8929278100447367282850) (lf 103363220307976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761)) (node (node (lf 48929945329673) (lf 117653515911184) (lf 48929945329673) (lf 48929945329673)) (node (lf 13758931077) (lf 1117010368754810966) (lf 13758931077) (lf 13758931077)) (node (lf 1639378441600868452) (lf 134150351650836) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3473729)) (node (node (lf 1564823) (lf 900822190256504856) (lf 1564823) (lf 1564823)) (node (lf 114912724033677) (lf 1004410478975811604) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 115462680232016) (lf 2023543) (lf 2023543)) (lf 3309933))) (node (node (node (lf 1188959098322862084) (lf 981874339434151964) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16308920467) (lf 100059853537326) (lf 16308920467) (lf 16308920467)) (node (lf 12765696388745191374922) (lf 1062972120760156228) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1153060609606910140)) (node (node (lf 12013756563) (lf 119860190797914) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 927843783054721082) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 74772965425160) (lf 7047274567) (lf 7047274567)) (lf 3178773)) (node (node (lf 1946378259) (lf 13691846672) (lf 1946378259) (lf 1946378259)) (node (lf 127008023044231) (lf 1117012568046501978) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946281) (lf 101166478721066) (lf 62129856946281) (lf 62129856946281)) (lf 3195211)) (node (node (lf 10805813401) (lf 1117002668952191000) (lf 10805813401) (lf 10805813401)) (node (lf 131405666967755) (lf 12819251250) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577650871) (lf 7674692302657953431590) (lf 16577650871) (lf 16577650871)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 89620398407696) (lf 1204359) (lf 1204359)) (node (lf 1908903) (lf 85766202310684) (lf 1908903) (lf 1908903)) (node (lf 12470404365078690807826) (lf 15570821224) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641238713) (lf 936849883737489464) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13624270987) (lf 7516741678) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 119860189937710) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241853521) (lf 122609640079442) (lf 6241853521) (lf 6241853521)) (lf 2023615)) (node (node (lf 10268876933) (lf 136352529055856) (lf 10268876933) (lf 10268876933)) (node (lf 516151) (lf 113263388508224) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 6936804511016068513804) (lf 16712016103) (lf 16712016103)) (lf 3326247)) (node (node (lf 51129237020685) (lf 6862891440528599253016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044949476249747592) (lf 14966390792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880275) (lf 111063023042616) (lf 16577880275) (lf 16577880275)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 819744752580083736) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 9150422815860589019164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376283284) (lf 122606955757610) (lf 16376283284) (lf 16376283284)) (node (lf 16980599003) (lf 1098981670956761148) (lf 16980599003) (lf 16980599003))) (node (node (lf 13758603405) (lf 107214866481210) (lf 13758603405) (lf 13758603405)) (node (lf 9076653868811560468630) (lf 119854284357678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885)) (lf 17249042680)) (node (node (lf 14429659287) (lf 85766202163216) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 117661436018774) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 93468420816916) (lf 15906726091) (lf 15906726091)) (lf 3424567)) (node (node (lf 188431) (lf 1116976278525034520) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 14966423564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549875) (lf 129754989428796) (lf 16980549875) (lf 16980549875)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 1116999920173121560) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 112160655933468) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951382) (lf 1044940129259290680) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 9003074071839315427408) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035389081661512728584) (lf 113260637044800) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1531963) (lf 109963377508406) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 9127526408) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 84628054252200188107210772) (lf 100059853537296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12027736550504854511682) (lf 1135026966287581274) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980484325) (lf 7674692292762348781588) (lf 16980484325) (lf 16980484325)) (lf 3178821)) (node (node (lf 8191210140627507527822) (lf 109961363849240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 936861435992506508) (lf 945860935041040404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986896983) (lf 129756331606096) (lf 7986896983) (lf 7986896983)) (lf 3375473))) (node (node (node (lf 13490004103) (lf 1116982328255512604) (lf 13490004103) (lf 13490004103)) (node (lf 12416606357) (lf 109963645501486) (lf 12416606357) (lf 12416606357)) (node (lf 138003407855819) (lf 108864469663814) (lf 138003407855819) (lf 138003407855819)) (lf 1056879)) (node (node (lf 1220629) (lf 136352864600131) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 109963645943866) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 7674512144379207122956) (lf 16040927463) (lf 16040927463)) (lf 3326229)) (node (node (lf 3959644179) (lf 13422690320) (lf 3959644179) (lf 3959644179)) (node (lf 8486466154191170060422) (lf 1135043459230433400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242088) (lf 11409227818) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342667)) (node (node (lf 352291) (lf 981896879154085912) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 12819333180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440295513) (lf 1044926379995103270) (lf 66528440295513) (lf 66528440295513)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p27308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a176c31d05d90bbe18e82ee87570ccc1d54423866a108a7a1c1f51e8533261918cc89e2b126c78a4f2f840a3cba783c1f31e0d3d8635d8ed49e2314e47884ef386763bca77ac33b1de93bf62d38efc9dc30cec7704ebd865e3af2769c31d1da51b6619886d883730cdc0dc4eb7866e3ada76fc4991dbd3aa62748ea89cc70c8c7314405893a10121acc33706b1121624c8484878f0cec1e343c186760f021dfc33b077d0ffe24e83fe87fb12741fe4403893a100a15cc32505710af619282bc857f0c9415f42fd86460bf217bc32305ed0bd619182f48433080c10c4431867a10c21bfc33906fd118e24d846288c3126c230445f8936117a15bc325056d0aee19282ba84f7081c13d423f840a08fa1c0c33907010df619c837c86f30ce41bc437b86720dea1e1c33b07850f1619d83c488b7126c22d445d89361172246c4990919122624c8488890f1264243448b8932122a736c33b1cd93d1e19c8f469d77126c75d4ec1864a3b023bec0470ef93d7e0af87ad0e031fe43804f5d886a368a7adc03d06913d660858f578e460d223cbc7b30f2d1cfe3fc873e8e2f1c5c1334f55830e06ba7a9c5b51ea30d247a7c7670fe13d3607283469e971bf43f84f4980be01ac1ce4f4780d6143c1c04f45840e190431d827a9e871aec2534f41827e3cd279fc17b034d3cc60f487b5034e1c263ae8708999b07d47984cc98c820bda662c325027a0ada661c7ad0fef1fe43fb4cbd998633140d081a319793316666819d1989330e6648cc3033e33c279ec7330ebd3cee34586930ce10d1e197803d02121c8c1a34f39867a0cdc2204f37830a02cc0d74f35893617cc1b584609e670e741d083f507013cc635d84a71dae0caa797c33b0a8e135a17cc32305f11c9e3a787269e5b05a40fb81cd0365143628685090d49099e100826682d307dc0b44b05964e29841808b049e5714cc0ff8ec89e5313dc02a851b1e4f01e4757c7cb0dbf1e9c36f47299d5e1ca2792c0c704c11f0627d858f054a12e410886d50f810bee19182fa9e470c8c32082fa9e43137428d4f1f83fe022c11b4f1d874239d41ce4f1b89ba0d1a78cc6930d1218a278bc6ab0cc53c5609f845e868b00ec1a24f13838607340b54599864616642ce82f69e2307fc04982368d871384299832f03fe022c01d86c28ecf1e9c3b34f0f838607340b846fd8f4e1bf2786c32f033e3af476887238ed21bfe3a786fe8e371314263864c8de3103c0f986b70ad20c8406382df0f521ebc40787e30e161ca440686f10fc23c2c13080dd01be160c2c2822f09f2014c04580330a66136411b87250e461e9c3f986cf0f761c6c00884b9042204cc2f081c10d0e05d431682fa9e1715a419080c704bd3c2635783289e0f1adc20784a881db02fc05980ed00c600ba782c32f068b13841a24ecf81163b3a765c4df1d953c0e39986f69e030ce424e849b07013bfe0ab81088e671ffc39941739b96137c6e6416f82de07140b94efd81f610c2154c31f05513bee01b834500ea3be631587609dab0c6c76a4ef7806e0d1213cc02f1cfa09e415d4ef581360f02779c189030a0f02778c40f08122612777c7511ddb203c3944eeb8f561c1640387049dd31adc2b383f31dcf1614772ceaf0f013b8e31e863b09ad3b8604d83c49dbf190c21584889dbb0c5c33c4edb83ea3b5476cc4a91daf1d643d8c7b30f613b560fa832c9da718e40c082ec837301241ac41b7836e070c0dc4ec989723b242aa4ed181ca042a36cc4fd00b20d8a315c8010db1189e315868b0c4d3b3e01980d7015d3b363b5875e86830cbc1a04ecb8cb61552764c7cf0ffe1eda763c5310aa10d2619783489d8b14cc2a84ec3868a15543e9c7630e431fcc3e946cd8d9a1fbc2db46c3846e1c84361875f06913b062fb814905753afe0b2816303bd3af6271803d06913aee2fb814908bd1bee3ee86fa8e1b07043ce88070e193ae605887758eea1ffc371461b8c3618743524eb7808e0d622abc7030f661fea2a9c557095a154a75ac5310aa93aa619b83d5071e0d62731c64905ed1c7e00380050e3d1c5e39987ff0fd119ee754871681db06ac0d680b303be03b473146798cf21a2433d4e638406030401781ab035a398a74dc069005d002600480031d351c7e2c682668803127420046d58daa1c7a759c71d0ee31e9c3b84eb18d0e16144068eaf901e1f7a756c7ff0ee91dae361876a9d571dac754c7ff0f8535ee29985311af53a9e3ff87209d4b19642aa4ea38cbe1552750c76d0eed3a662998e989d3f1d04165478f8d9a1e3a74ec4f706c11f1628d86c78d8e1f123bec4e90ef91ce636687388edb1b1c3b64e9b8a620ea239ac7790fe61e3238cc71910021cd274cc7cf0aa93a5e2aa8e958eea1ffc3e74e938d561612748c4391bc11df619b838f07ae0d62368c6d10ef93a3e35886129d1b342c2748d169d171ffc38b47378e6e3a263f987229d0f13e428d4e85801200142104e838f5e3a063f186f09cff050c0a3802e9cfb05140a0802e9cf704ec09c802e9cf3031c06f4e778e8a203c401432b86360caa73ac37f08220e02739c1c5039a06d2738ca0308ce2dca737c1f7027a05c2736c18503120f12735c60d02ba280a734c6910d12061c17c4e67881e25da732c0631cc7019c0ef4343865e0d0a730ce611cc600cc67c4e63998e398601a8039197d) (q (ReplayFast.packedGroup 6 0x414c5ab846b13e1414e232846713ed41462ed8612a09f11ac73840f581f203d40ef504d884a116a825ca05092a2692824c4930755411e0c382faa08b06241d9848a9a6b02ec1ab83e699ef34d467b5043a086265c2058b84a087103c20489909f3703447cd504185de40fe3a38752a02f405c1a44f8d83ea3e3223ec63908f9403e81e80bf201d40f681f898ca01f40f4807903f881e2dea807c407201d40f6203898d201f0c5c807503b83e23c2c35c8eed0ea20cb2804c7bb2011047e74180dc8223044408f802e8e231c4406e5039884a117a786c46702623c34255503780a6084281ac42d087940ce24a8a60a063010404347858f0a1eba817c0bf035d40b60a48460a05704fc2304f6d894e3db43314faf8d5a3eba814d029084a1a4c2444ed1867a0cec2434139839a04ec09c8f9d1faa3b42814c425090e117c1da8e7e9fbf0ed40c8848a9ecb3d940b8816f023e39ea7b2c07b010239ec7b247838bca3f7c3c14137826e179477d502780de037a7bbcf7701bd3bfe02984f91dfd3fce0e7848a8f6f1b1c3db43f187e60fc427b8ff3075540962128ebaa04705fc1765021815e407e3758768a03b08dc029901b8d9e1c9280cc7790d91405e28d90158d8e1d8269ac0d71a693e7e31f8f9ea02710e433c5011886e1222228c467026212ac22887950f59403e2b181b70cf210e41f3500d865606a438387588f27032406e47398f261ea425546cb825a04ac13387390d953f9e0bd8fe6a017060c0c2802e9fcf0c147f347119d021c42804c7df0b05401e0fb811d02d9401621c83e4a00708bc12a50018d161a4c33b4fff8dd61f627fec6af06063ef27fdc5ef0d493fe62b683f08b4316843524ff78ada097a7fac7590f6212aa7f9c6d10e253fc632482fa9fdf1094244869308bd3bde06385691ded3eae1838faa8ad70c142b54fed818e03727f5c4951fd31ab42544fc7860e3f1a7f3c63305dd3f963578fe38656199408cc7ef0ea5043e08c810f005d3f861a583a09fbf1e5422a46e58162146c36386e49fbb04740b74fdb8c7e3f660c48f9e9f1307d47c44f7d9efa160a7ebc4251e293f5605d812303613dbe35b8f6f1e0d3f4e36387d09fa33a0c2554fcf9dda1bb27e6c3290e0605827e5ce7d05793f2606783f29f8f079c24a8fc48bc7192c246456b8c6605ec18e84950d5a07a43d487ab0e8a1c143f782ef05da069c0d486650cc639d404585330b1a03942a887cf1d4e1ccc38a823504ce178c2b587ba9f8b103c7c44fc3827a0aea7c3c5671f0d3f060638fbc9f7f01140604fbd86563e3c06e4fbb8ad23e543f385828e131c244054fb9869610ea23ec18108f93ede1a583e09f6b071c0ea816a9f6704f415e4fb1875a121a7d7cf6f09513eb67c7832a9f571abc1954fa98a060ff27d3c18909153e962b383f09f47143c1bf4fa182fa124c318847c9f3f0eb42454eeb83d23baa7cec1f7023a06c27cdc3b1014d3e663f285849f2f0d9420185878d3611822c0c5870cfe16027cac1e71f271ae41954f9186960f9a7c7c6f30eb13e3635d832a9f1702a41d183e49dd73c1c77581a89f131aec76c832a9f0f03241f84f85849e09341f34f839d02037a7c0c7e10b093dfe7a783408fcf1d6c3f34f7d9ef212aa381c7030eb13dee2548f798f621f927bbc7810dd93dd62b682609dd33ba42c24f738f1e1d927b8c63108f53dbe3328f6d8fde1eaa7b5cf071ed33a0c06f4f678ece1c4a7b2c02f1e6704440b64f258262057a78dc7bb0f513c3636987a89e13016c02e81de9dff1b3c3894efb83821efa77bc0dd0b063ba637a87e69db7138c7a94ed1816a00ba761c36508c13a9606480de9d3b1ab424a84a68e9b1d343da4e758cc6137c33246f186461bc2076c04501d9206619d8f3284f30c9413c4817865e3b0a3e0c1fd0f8120561978efa902700d477f481189be3a92407c31b1db5201e2048ee8900b00dc78d480186423c923ffc31b1e111fe61978ef68fe700f478647e386623a723d9c03d1da10cb618d832c84bf0c8412f423783fe08da11ac1ff04691e9e0f88e7886bf0cc41af436386620d8a155c31f055508460fe8210841f07f41074261864209821d4c33307510976190825c84d708041354269840209a2194c31b06510c9e18d83268f3f0ce473a475d807a0d0a210c33508410d861988360883f0cd420f470f8eba1c3a3adc75d0eb51d363ae874c8e631d7439846f58eba1bd20e0c7b303811c1e3d987068f0f1ecc3c3474f8f661e7a379c7b30de51c0e3d9870280231d3c00846eb8e9e1baa370c74f0dc11cf63a7873c8d9f1e9c36747a38f4e1e8a374c7a70dd11e463d387908fc31f8c3f047858fc61e12396c7e30e591e563fc87948fdf201c402479d900e1e723a3c8070e8d1eee40787ba8da7203c369479b901e1e6a3c9c80f0f251e0640787808e8b203c3a247dd8fba1fba3bcc7f30ef11b9e3f986e68adf20042b747158ffe1c52360c7ff0d811e2e3ff878a8d0f2054343480d90321a1a3edc8110d0d1efe40b86868f7b204c34347bb901a1a1a2b7c7db0add12e63de84b88f731eec25c47b78f7212e238ac7b709711c4e3df84b883831c4c0e047118e220702387c71503811c2e38781c08da71c2c0e040118da60042367c6cf00211b2e36580108d931b2400846c58d8a0042360c6c100213d8e1e383c507ea) (ReplayFast.packedGroup 6 0x9045ff81a30cbe3ffe0588fff1d69433626c84f70afa14647e98550a197432c1228bf2a197164c5dc822317de32ac60f8c0718062ef41ea83cf0116303c60583eb0a720ea43bb876d0fc601543cb50c987ae0f441ed8c0f1816308c29883eb01261f8c75083a88e4b1c9437490968b272ee460f84dd17de32ac1a487610d8e086c6038bfb0b264242111cbef043e088a863c0371739431656682c71635430e266823e994b039c1918325214a09ec2ce8ca4a183039407390bf97ee429460950bd806e0d2477c8076a1771dc43894319806e1da43b086e10d8e01e41638f208447088c18c90b9983e1374601431984460c645f7470b8e7e1c2a85bc4c50ac9413e14c8c9705253d9e10e8bee992f0c8c1928ba581de09ea2abc13120a2155c0af4b99a1061ca440043198632300c60f8cab180e0c945cc8b9d00be088410c8bfb097613145d28c8f8f961d9c1a04ba5a122181c61385d30ac92e6627b8055065e20143af876b06c61d8436387690dc200dc848807908d2305a2c9c60d182d163e02a80788633300c2c78cab1732301c6118c1f0b1a08745ce84f704020cbc18c859318162e8c5f98533174a1c4a5ccc58f183e32ac6038bf71846429427b832f06460c94609858b1732086426284c704f60094077823f179a2fcc01e81ff0a663d9c1a44b99865e0c8c192804d003a007c02f827b173a1334402823f0ebe2fcc0ff8b988b1f0c8c192858f17ee323c00f827b0b3a309a647cbf718060c8c1928219098e09ec07780e1184e2f34140834717f605543cb458f8b1e307a5efc099047d261604580ae8b1f163c3cbc21d1739163e6558c070632300c61185930b1e302a2c9c03709ee015419882010a620d243af87690ec21dac38a86e11309163e01b84f700aa0cc4100831917462fcc2998ba50f961c4c28c851b0b2a164c2c786b10aee1efc3cb83490ebe1da43b586e106c6114c03c4ba58ece1fe25d1c3231737151c052823e930b1b1c3f183630b2a164c2c780790a32146c2b384530d621e5c3df422384460d444c24b9989ee0cc45cc498597de088c27484ef130a305a5ccc76b0e2a1f8c29c853307d20f0c64749a78b1a1ede3db851a930b32ac348869f0c42075c2308b3f08ca2d12111cbef1956075c34f8223130a11845dc8ba303723adc1ac8043174a2e6c4d38b9897472e8c0428bde97472fbc5dc869f1956075c4c2846104462e8c63fc5fb17cf42d482789fc97471a7c65581d708c21a445d182210c5239c25d1c21b176a1a44192869f0c522e8c3068baa9773087c5f74985844626145f74bad8a720ea24c2c21d1759088e5f78223130a305a5d5ca0315cb2b94573498580de26145dc838f17be1a4434f8bab0872188485a4bab97562ec601a8bcc975732ac4c28bb9071e301c2248bab17622f9a5d5c157183e2eac613843318252ee60dc8c17039201bc0eb816b08ce27b24c2c06f1956075c35181db0d220724192869f08062ee40dc8eb706b205ac00980150432131428283c3177a302c10d8629216a31fc4c28c96977301bc5dc50b5888e11947384c5f898a0f0a5edcc9b033e2f6a5e9c46f14b92b9616182c7164d261606b83eb1309088e0378bef1956075c0e483250d3e11845908ae517a61414111821902e2004c4fe8359058614a462c846b16e52f4e34f8bef1956075c230832515ca2c840378bdf13fa2f4c161821b18b12f4e0378bdf0d3e2fbc65581d708c227f40ab815d0d3e2fbc65581d708c22f4c4fe846b05b22dca5e9c6910d3e18a45e98b730872317a7a5c0e5195e3d2c4094caf89b632ba65cc36308422fae3c7876e97bf075c0e4812102d52ee6655821f073d264e4c98467126d2ec65d8815d04362f4a5d8c05509ee01e436b876b06c611245ef843317d62eae26d86051e51269e4d3815904362e8a4d3c0a917622ed45d681c903ae05ac34881d10d3e269c5d5843303622ee43108cb8934f07240e884490362269a853c0cf038132e630289ac924f249c16289289763067c5d84caf8b1a429a655c32518cb143c035821898bf317c6328caf0c0e32aa632c60d0c1232e262fcc5918be18146324ee18a7e3b82824c08d209202c2859c0872163007406050af82ba01e2856c06106fd42ae0498539075542a604680b0a14f18142da45b18fba16c253bca77058e26ca852c323064a428e07d85a704f5428629f8564a13f0e4c84ec04306b1426e1268298a1330f6c1ac4ad7966e0b1c56b5097811602c278fc5331e3d425627b805506c5424e21c8624a12313dc790508f8ece0d22846c50306fd422e2ca80eb08414226348869f0c51421e348869f0c494216090816ca10715a42c1445388d2114a840c31d0c661eea817c1c7039e40ba83fc6b91f7b07c47de507da0fa103c4bcc40912f141f64bf840b169916862d285a0a0f718cc332507989de3ada7fcc0cf1ff141de3c784b8a0eb04fc0b5507380a600dc03c8ef906853a6e0ef80f51d3541c60c9864b091141be35e85c50c493db63568f6ca0db3e3c196506b82f618cc17650698d5a123c254479383e6102c3c944538262176c22950678e7e1d22832c2630b560a5a5c5c46b08ce2e2a831ce7d005e09bc15d506196c210245a7505f8812294a82ec2c720b704bc2ee82aa9a0306840d18d00a0b305242315057891e26ba7d7c6311f5d05860f78160a0ab))) (q (q (ReplayFast.packedGroup 6 0x30e4638846f192130e629c84dd00760d243af8ead1772305261acc37187230ec61f84dd007611bc1a4875f0f1615041438c348f2f10dc21c824518961e5c6388c6d18ea11bc2988c9197721dec3c78541050e310a3cbcc1d065e0d143b187210ed21bac3af8ead0076308426c87971819312e6108c911966328c63b846f09ba00ec1a4875f0f1615041438c4aa247068c05851218ed21bac058501fa12e407c782511f807e021a88ec499093a0f3477a511b893610245aa511980b213f41b0511788d62e0a88ac46f14a1444e298878d0f1e1de43b283ab00063c1275cceb90755444624d849d22211b363668764a22301841c3837aa21f0e4484e510d899a10c2781cf030ed1442e24c849d221302942a383c6a20f1bec3b28342819b127488340cb81960334360510788ca282a882c49b093243a2881c5d30ce9440615d82bd04e2285610a84d6935326a42488495142943fe09281b2a1fb12742094ff7819e3fda87dd0f1095143e63918104a1ef07640e5816aa1eb126c4c3849b093a102c5b34f819f020cb2879c6b7081e3c1c878cf790b091b2637386c8a1df1ae41934f819f021d5a08cc1190cc543b60788430a1d71f743e447ed8b1a03941a4875f0ed21d9439986ff0fd943a619e8efc877f126424e853f077d439e030837aa1cb192c0c982faa1c70c1c18289d4a19f138c3f487f10e661d9c38f83489fc71abc3188fe2a0bf13848674fa380d63e8a82bd05f149926a682b89a8a1c30b4c15e50dfa02a1462123c4dd048d264e2358992a1bb09a439b8f1ea1b712dc21150d78a060df286ac63f0909431e2a383c4a11f023405750598a6215f42a843a9811a0ea2806c4f700aa0d821d4c53107513ff62118beb0fc53d4627c90369e7b13dc28d4f038dfe0422770c6930d1617443394e978bee4162652c4bd09760fd41be801d0785325e1bc838100c20e82647c08d0a623a5c1d44bdf8472063c17a47ed8fba09a43d983050b6d1cee0f3900c8a8303ac2ca842288db055c03c43d3801a09a2129c75b0ff9056e2368c03177a056c12983d28a5b323c79043d397fe2fec5fb83d3179a0a3461384e30b1a1cec5f9854117be308c29687ec8f231f743ea473b97f60a34613858d09c62ffc3c880050e763d442db479185c2163413487330fd216dc39dc65d18350f4e1e98bf68e6b1ad419643d381ca0f4c2578c9687a72ffc07283d317e60b8401e82690e761bf486b43d38a82308c270873484a709345de415b97ee088c14e8bbd0d3207440ad84af09c2138c6118c270a822fcc65282531e062f3421b8c1301d60f4c60d848904ce3b8439d8c0b0f2211bc2114f0381ca00f40848f0304cd094e2a08bf304460a7419183250592094c5634ca58a822fcc652825385c2094c5ff4ca586460c942e68aca82b72fdc6528bcd1ffa088c14e82c10d220c9434f8f3d184e305c312860902b62b6414986bb05fe423c1928ad914f63f044b14f3d84460a7421b8c1301d63cf27fecbcd04460a741608691064a1a7c7fe80eb182610dc6138c170c4a182409089d0a11f306c24f8c169ffb2f34111829d1ffa088c14e90c71e7a423c6134f3d886e304c2ca82671e7a0d02847c223053a163438f87330fd216d43038229183d3ff67fe8c130b2a099c847873a9ffb088c14e8437184e163413387330fd216d43048c169d9707c47fe4ca597ee039401e8ca51eae0422652c159182d12c625a826688db11b460184b1184e0a1c1428bcd194a2f3464bcbff0e6b00f41a487690dfe435a258cbbd09624294609846d177a300c7658c9721aa2f321e9c3d31836302c049853908de108c39a83aa9d9712c42668bdf17e614cc8528c130b16436c5e6828317fe1fb632d85b70fda1c8476550dba14a304c86ac58b21aa1fc42db865b049a2ffa86cd0d50fae1552655c3890a5512c61288c2288db11b42718c0288db429419183251806309c2ce827b050e03846098bcd007a137427084af0962088c0fe8323064a167413d801f050a2ffc60f8bbd184615045f990d70dee1e2c2108423088e11b46558c0b01261b040298059173a301c281838d06fd435e08581a1183543563b38ebca1a70c4414c50d1898e12fc29550b3807e42ca867c3490fa615427b9cf73084132960708ca4a19b139429549b1858a0b244d84bdf86462f7a864c6070b69412600b801f010d3d9e00b8025018132ae1e98ee08a830c8c2a08bde95ab1c8456a4bef8a6620425dcc08d08de0eaa584c57d0a312b561d580b109263ad23cbceb50a6241222c9c0771d5e1462123c60d0a35088e5f7821d0446164c5ce80331779088e7b387970b2600045dc822317de32ac19186a303b6307c60390c7180643241eb83d117e6100c6078c0b048e15f41f580bf17fe2c24596830114d11e5e2c9822317de1e5c867821d218d1e5e2c98bef177a00cc3cb45938446164c56a90cd219f300c1ed8c22a19b2b542c98bb904462fbc6558c1f180e300c1eb83d1181e302c29890cca19713dc28c4ad5a1962ef461182230b26300c5dc8c1f17de32ac60390cf17e614cc8668c0f0792302c0e886990916306c04581ff09b213dc192821d04362e745fd805521a21b5c37187c30f9e163c84b851b1d6a0b24163849315a94346198876b0e2a1b041b18589083a038422384311825433e5dc8c1f09b22e8c605808d1836) (ReplayFast.packedGroup 6 0x2e7a03ac0ff039607640b58b8306b6144c1ce8c0509ba00f41a487690dc21bfc3af849b093212744f889f313de2134616834700ea039c64f85cd20a501d61ae8331020a032c36081e902fa0e9c23c8b95175e327c03a844f081602ac3884479889a11245c9870d08f10d1e24c849b0b3610c40708346985b03fc24d8499092210f4082859b01c210c2615cbbf033e30725f6c46f092d2fa660e81a118012f9623790db17712f8624e834b20ad108683b842097bb0fbc88e83968e2f03942c68717195d280e1a58a0297b300f41a4875f0e660394133905d068d1be631586f897a3126c24e8c511e8e30aa5cbce8b0dad033664c80cd19012e4624d849d21cd2e1e370877296d3003c1288bbe96bb13b402390988a83126424e853581360f1a1f7c499093a0f4477a43bf893a328c64a8c8918fa15f41f58b4c801f003c8858541077e0f3c1f78bf5077e0f2c6088b5d077e0f3c6108c050a6a1da43b086eb0d8e261426e8b9f081e087428c84f917e12d761df83cf18422d7437587690a6a30124a2c9450812251a5aec3bf0796261406b8c108a832f3c612800f221630845fa8c1d0a82301421a8c1518322d7421c8c2896bb1364302858b17de1e445334541931230a401d85330116136440b83490ebe1da43c586eb050e02c45fc84930a822d0621b8c1495db05748394a6da02a3c82533c6590b5d26261978bef0fa60d1248bc0331e511d8e3b486eb13091c4e80a83488da344841a4460b88922d5a29ac4dd06910fbe01d8c04865307d435d832d1dae3d0a007c0a90396074c3b1800f17ca06c42228bed18421a3c34e8be30c4218140cdc19b06520d2c29b4329892229520cdc4990335033624c849d07d62d2a007c76314ce03341f7800f086a1a3c34e86210652126c29a84a3069639c408e85378922298229ac49916ee0d2c25143298932327c237819b96ee0d2c5ae400f94ce1d8c06683ef086a308424d8499083614dc26d86050c06327c237858b001e066c29a8b6f065212aa29ac499093a2da41f58c810a6a2d02194c49903360b043d687b50e021d6c1948f2513fd0ca624c819b0582047452e81a306522c8a0cdc19b03de297408e89fe8a6b12648888383175e326406b8988801f11bc6108499093a0d2c5a5860b0a6a320427c9111001e2ebc2988cad07aa326406b897c8c1713dc1f5800f193214c41ea8cac8a6f32c4653846f093612642328b5306962dba20dc41b0c0e181462d441b9962183463343ef9842324c20d83ef0c0a322a20dc68f0d3a18821f7cc8b086a32241f7841b0947126c24c8b5d16ae414c248811d14a9106e24d838318f611245e843ef9916127c64343ed88360d74360400f88de0ccc5dc877b0da21e3c389800f084509261f58b68841f1f143f540cd94ce1d8c610868f0d3a18841078c6d18f231cc302824907da30b40668c2d18e6076424d869d09322e1c48b843b08ce3bf45098c43057e059c576829d189d033627c81fd0c0a136c199846f18e22f5406685890f6d0fb663c8c730c0a136c1998b910936126424e8f4718d613dc1f683ef08de31c419e8efd17aa310c066858904021eda1f7c49b09322e1c233808514250fb624d8499093a0fb2124cc2118f231cc3028b910d3a1a3c310849b093212741248c2d1e8e31ac1ce83ed969e2d745ab83ef07da128c250847508e611342258efa849331cc63c860509b613e428d87c90fba10ec5ea85890b69083e3b18a671842083c1248605183109265eb82488a6b126c24e8c2f1e8e3202107cc21041e13e427b8a6a841f3084658803b09ba0d243af8ead192629b43b086c70ed21b843b5832f0492182c2ff860d18ce10ec5ea84c7041e14d4619846b0442163c5dd453588ca1b62107cb971d16308424d849d14d632140fe87150a7214d429b880d0e62325c1bc8f01071601345dd851900ee3c2c1074bd789f213dc5c1c49b093a2fc47a38c0894d7126c24e8c331e8e3212124c03b09ba0cbc24d84990492324c1a4875f1d5a29b421d833d1dfa313410087150a6214e465d82451881033624d849d074a2e0c248846714d604740664bd5893612648764a6d8936126425b8589177243b46534249807613741a4875f0eca1f7421d84dd0936126419e8efd01e210c42c485af0cb2197426e832f181a30945fc8c0104021c5429c824917e9299e3b18c21196a136c5338a6d17aa31d41a487610d8e32a43028f2097ab308465a84db0d1e1a7421a8ca10c4232a43028a67093612745ea844919063d1c8888c311766014c28d87cb0dbe119c03c4bd589362d5c5e8c34b16e529b65338001000a00ec0198c75176610d48888ca11952320c2c584491971299e24d849d09f213dc6188f4719051e5e7bc85828ec730843cb8be517b202343b18be914ce10cc5eb84dd00760d243b486eb0162068c1278bd494cf2f9405481cb03a606c424c849d17c211bc1278bd50346299c52e8a6d08122f741ea843c95ab11bc2a04763811a308426c853117a22f842198bd700760d243af87690ec63ab43758ad497a314c42378bb90ef63ab43c787cf0a822f4461084d91d6a197c1428bd48f2f308421c84370f2e30d404581ff187232a46508c8d18ea0cd429c84dd00760d243af87690f160a1c62480eb0b2a10840088715089201342798f01190530e66108439086e1e5c61a8c0d0a72)) (q (ReplayFast.packedGroup 6 0x44f6010801d0026084c73e806c95f32ce4523830515f144ee34a868d0b7e19ca13ccb8104f119f680b867c9bf313e46fc44418b3a110289ccb2508122c7a89bc4bd0ae92c360be817b161944d627090bca2631a8c34a86a10d1a44c2899c097012a077a898c50d043144be5b0846516a944b60429110830b07dc08d82d71e5a06cc040807b030606140178207052144ae0e682ba888340542205129840a081c4728e711179449e84f88a69cef39dc83d512589262c8a890c40913dd447616082b8a237212c16388a8992f325c1cb511580420df2888c12121fb0b5c0b750f583e6102c25550ed884e117a870c5db2101436e1a58444a1af0d9422d50c988560eb424250a7830e0c2c13682f8a13f080c10382b89987330c30a4803a10218cc18288030cc5426627f852aa0ef0d947f64b578ae62d5a835c27505f1418680b84d6a0b310ac5e050578d2a1a6c21385c30b51414e346869b05b216f43115051884e40b622f845b028e0df280bc33d0672116a80ac207067a169c26b4ff584e20aea649c2c5192519f673f84608c33109c78a46158c3219f430a4fed884e116a7f5c4271d753f360f4893e8e1318c40be86630e12069a653c2d9194d3f061668fc08d931b240584fc58d6612aa7e0c26d1d813eee0a482be9e633cc42544faf970e01da7d5c27b05293de603083fe9db30b241618aee993f12541838c9e8d8b073415f42a9825e0aa2315c62b0d8930ee35d8ed9187511562ed84549ee71adc25544a58d6e12927b7c46b16353d7e2ee82c70c2d3d0e1a885d509e13c9632887ba9e1b052415e47ff860e1ffa3cec79d0ea52e2650b846717113c064f68b1305922d1277ecb1915be0b0c4fa4ef583da3f32738c19305f932e623589348cf719ec28c4b2d88162cb265ac46b16c132ce2ee812f1df532be35981ef08d612aa654c7d31e091dc638e87710db132760fa8c9c991300546444ca78d1a1a6c2e585250c45328e01a8cd899433d7c2554c9f9e863b5c61d4c9d8d763fd461d4c9980a642f264ac1210531324e2ee861699230e3403090d6991b3be43fc4c8b998612aa644c01d010d321e030837c990b163407282689907437c1a44c8181ca092263ec7f50c2503b610180ec98f7137480b455788d2155a63ac1ef1e1909e62698278902f138440b4c7189b64322636c08b2245299e26f8a66961313645844c6b891e3eba5ccc569173104e60e2813898cf1ae47dd4c6383e23f025d4c4ff175127f60f989fc8947124425140cd88ca033262ec4dd1eb5091e27c824698af00ec1a44c5589b24162629c321214d31460f88fec989b07cc7e24b81828a2e02625c13d21c13126182906a9883079c7d54c3f83d23faa1a2c32f068930ee35d8326987330e461d88d10602220261dc303060e219a61cc8bd11e20c144344c3589ba1fe211ac08b0a6608d2619c4e3069130c61d880d107fd30be2fb902c985b13fc28086a497c313a484f4bdd89d23ada5e9c4951edd0aa62ee82a887e712a43c283f2969710945e0497d92fa102c5a54bc1831212221bdc06906f52ece0e681c503612ea629d84e509ad2e56283837c972701940ef4b8184260af25b7c40f1685215e0f6815e90ab215442b84d696d3079c0f881ed12490fae23283ea9223119c4884b578ae2135a4fec0c7081e047c783480f8d76203a4f8c0c9081a159c1f948058d7a188239cc5cd0c4d1c362b390f2894705f41f643ef83d2069a1f6c1e903510fae3599050877f1ed43ad8f608493163413342218932294424a8b5e819b1acc0f7873908a501d65c183310396074c24c849d0a2601d421980cd04422f0c64f800f007203fc0d88ca9033e09241df8bd31916442c1e08c3d011207fc0588a5d14b20fb437142498a26003c654819f09320d2c12483c9222a322a124cbe11931088660e8b83019a01d40e581d304421124124843903620efc24d849909222dba1dfc49b14b50926224849b0396074c1df8249087206c21dfc449093612641a5849116a509261a58a4e844301d42198c14819b01d421984ef170603341248439077e0fac1f7910f044110862478a0487df144c03a8b8308660334124835b20f243f41cf43eb89de10cc21c83bf179e0fbc24d849908920fac88790f50842321a1f5c43903b2126c0e5816b09460fac5d444a389361264210c46f16dd0efe5e781d90936072c6508449077e443c0b58bb307d7055c4fe43bfa1ea3272124c3ef093612741ed83d7049232746508c8d196615f41f5844917010926124834b06b6126c24e83bf089211bc5a4911b190d092624d8499044211241a58b528443127c64a40cd80ea2e0c1ad8ca907de322c2198c9f08de033411090fd193103361f78c8b06960f5c06642218932127412440759832144c03a800f177e1c342898075179e10dc5c18b69180a13741ad8bd704422f741988bf9182a3094606820108921654075853108410886289800f179e2e0c5f88331094608845fc8c15100a11242ca80eb1ee520164028b9e8e1b01d41438bce89471a74289868f0c52306424d84990e1a128c3068c571782112488e8b5318a611bc62e44a389362d5c22484a319411c3624d849d0e1a18345ab906108923252386c49b18ae318c62a84490afa2d5223cc49b0932113e2cd843086bb08745f8434798d2093c656407597e2087403a8c1902ae) (ReplayFast.packedGroup 6 0xb240fa8ed70d66115409891d107d6058426d80550fc5485e2998554a42b07fc04586c0a4272f5421d5021a0421fe2908c4492129483e2c58422a41b13b4850520b87a24762904c6f702093db624a81e91ed93b5e8e18ed722f5481e0638710a40b17ac22d52038b9216ec26b43798a060de2900c1cd1dbd46662129199207147b60c891eca3ff07dc0b5435f8ed60d7a8fec225074147ee12190e4a3f313ac2b251f7a3c6135c1dc848aa3eb0eb41ee51f38326192c17c51f190161d6c19551ef84a61842761c68d0d163b0a8f6c18d005d47ae16d816ea3d30ecc24251e78d1a42641158624a3cb117422d81d50d36100a7f9c3fd07fe1a547f945e38326178a8f1c6430c8e135a8f0c4e318ad477e84c852b0a06100a2f7c5010bde135a8eecead0f9e31528edc53d0a7e12128ecc0470181475e1b28398a19300fc864517d8ed64252864c09b0181431e7538091046e05fc3604ffd89da0f541ac42678b2a099a7bac53107550c6627c80530ebe0c6474590369ccb1adc2544c3b83ea30ea62dc0a5218d316673282188e0717cc23045a38b46167c35244638bde1a942d184628c2f190c8644591819e3dd22bcc30722f911c662d8c5903bd114e35d81f5065a1d543fb85db0c2e1d643d884ab02621c0c16485db0d7607d418d84090af20ca419687550ea21c043ca87bb10ae1154229859108e2039c02a8ffc8e070b2438147e38eaa1d643ca87b108aa43d48658eab0fc547562f485e709ad457e2ad915ea3a7159c2068582a0db07c483651d18bb611a430b51cf8bd618828e6c5eb1d870d9476181d50805423e84787758eea0ea2836d06d01bd1c0e0b087031ec11156098846908a947261b2839e8a3b14748e451c38d6e470a8e5c2290c4d47262918ee2a38f1af433851c58d62103c8e187ad0f5e1fdc3f0860f0d0a16128e1c1f3081e12aa8e0c2c91ec146fe29f83c6a37b142c35251bb985a14aa8dccf1303612a6e2b38569153546de0f89190889f1114227843ca36b07c41954fada0da037206dc1f11f5a036a8d9c5030a5544562659114a36304740d951af881a41fa8d6c37f00ca10028d5c5d30cf146a62e391a7862619e28d2cff71ff204363c3872e80eb01d46104107821a0014083517f89da0f542b24af7948a2bdc1828b3094e70c0c5394b398d6e1ab459c479784721e5a320c54b22fd0c36320830c9caf07ac72b50ed8bde43b2154c2c705513fb62f78fec9f9315b47e45147806e30ca82cc64320b118662f786189e1b17dc78650458c8e411274dc3391d3540a676890288d9704bc3654f1da28e3c728d1c5d305312b7e56f8f72a34304842224b9587f22e525bbcb7716f51f4e3e983408ec71d8c1a44b7788d6280229bc53716ed24468d0891110b94686235846510a9467e5928b030602297a8cec0a105e203dc0ca519b86ca30ba8ccc1cd09111e5e0c79162894b1adc3cb84a48aff15fc8bd48cd93c2119c590487d919a0c0443e4f7b8d6e3dec2c151978ba60c4c64a518fa31e45ea8cac1270095464e090816e8aeb141c1fc85748aff1f9c2bf5191a31e3e4a890d12113e9463e3f39178975b024c5d6518d90b2119c4874d6d80a601546b6518b89c213746f851898b1616da51bc301146d43ee35b90faa2d745ac5a251878b8e20124e5c2c51395461626c8de6a307353c0aa8da49bf701540298dfaa30300f476d517f89c205ca2e8c5d109e12b7e35b90f095a32d841628ade946f05ec39d499d858e2b42186c30d05f522e645c8a368c2b1ad430a832c91730b244ce4841908222e28bec17d09220fba8bdc6b90659446e230905493930b1416489c890832104164911aa2f31ae42c15177824a0a628bac6b71ef945ce16482c5107d45c60fa86bb09563b5c7c6457f8d7215fa8b7c1571ab145b635c857f22031f9c7c94ff5859a427c8804a15859a427c0a48f0d1fea28528b5c46b13d945a623589a2a28f0ce419b839ca0c30ce419b83989fcf18c40be849308f528de51b82c313591d3661f874d1fcd2b2e4ed82c3159522e645c885e96232c441818307147d2c4653a830116213eae7d5829895e3286c1618af092eb186483046a1927a25d22a1c1cd03aa029c73d423f8d461a842a1823f228e02740ef496583123e7230ac2530c29084602c8210927f04940db493d927a24fc18289649cef39dc7f351678cfa4152892d125165124f618183071279395e0f681e3127d388671086051c45395670e8e570c0e39528b2c53b0ac9458e18482faa2c307d4255515f8abe135a0b4c11b02d144ae07f82949f570c247d5496384da44ac17c495f881e2c92493c963124e0b24163895e92c725cc49b82c312c5457635683f2a2b70dcc03651598a623b2283bc69b20ee2d5a55dc4671575264e0a68992a2af03c421d514586d201b2858c013216133ce67991451c3927562078982933b2684162899c9387275416289c29083446c1628840917323bc16188b8a2ab23b416188b6a2a70c241368bdea2a317041388292a28f02848a3514f89222c8a8a6ca6314770c0c51d4b0b86022c2a819d03316fd28e61818a3897132e24235846514193b664e782c513cd2b5e76c8ad6a29710a422f4aeb8bb61774575514983ea07a40f789a097032e0483151478a8608fa8a2c1551ac5450e6179054a283139c84c513f89d2426289bc4bb226d)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c28e8804923f07d4204856711cd246e04d8fbe922749447d94901807a24022f4c5e90a21240687c834882331abc08c832691f7125440748f3806e205a477cd2b1c62067c6af42fd840e081432582fc91d7079c0f288268ccb125433248e78d723e0246ec1f31183103c77b43bf8d760efa45fc5850412144c11648b5880a1052455c2290e7121e62b48878912f03242058f6921e922563d38fcf1001223e34a867490fb14a439c48798412098242fc5ed0579215e35684a690ab00dc43548538d2619d2315c62b00f121060f6917a89a70b147b044cf881e160a1dfc3bf22c113260f78ca0898307cc7b4433d8232310219dc30904da0a4219cc3051e7d0cde05f924a8037006c19b833906760cf42608e97202e498492d8693090a10ec21e84c90ba60a3443c88411b4d132619e8337024a10f2260c4c1066e0cf4090843c885b159c21644c18982499442944c189a6130426784c910aa11ac932891290a71194233885e8e770c1c39d484b880a104a2cac229073102be2ca80ae905707340b6478d85ba486a39bc6b90b09178e31886af0cc509a681f8c488497074c35241bf8bda0ae2057c0eb05c209a439b8f10805b061c17a40298dc63ab45dc402387d2105200dc01b1a260cec6ea887d0046001401e8d4f1bca178c014878d22261de46f490ab049635fa011c01b1a2621f40118de50bc60cec6ea83430ebe3ab43c58029215600346bf8f75049637a2014c33d1bc60cec6ea85e315aa483c6c782871bd5008e19e83370879006e19c8dd1067a378c19d8dd51056101c43e802d00de008c00d803b011a212c6a780e706861da43b086ff0dd61b1c08480af2432053404383950052379c26e909121961ac41648ef5037e41b2425c33b1baa21f401d833d1bc60d0c3af87690f161bac6f2912315aa36e41418d8e90570cdc19c8dd910960e5c415840f11f5212e114802c8bc70cec19e8dd508de378a016c87d005a0a6c66f8037059a0ce46e88da500520d0c02a80370ebe1da43b08e8b0dc21b1c03c82c92122379c10f82111ae10be613682b9056e1a4c17c402d909622ac42984d3005a0cec19e8857043e37546f18d711b4a0a746c7827b05be178a42bc84b1156214c01184c9043208b2429c2c105b20b5c480802910a617740f686b5025e0cb43aa87010fee215c30980ff117d21f619b8dc48bc7178c2378de490d7323403c485b8d261a24312484b80520ce419b839d20c2212c28984070d7645843d687b50fee1d6c7c68f61058214a410f891f1926470445a885b198a39bc136887c9097418420386b710964584014484b8d6e418419c8337073a144c20387af0fc216142b4889520c2101c35b8339066e0e7428987af0fc216142b385690822225a108c4fd042120a634986728053212c479926311ce230405488eb111e20a401680230052006c4fe8491245602fc43548c19182212c479856311b9238e06388a983e60372425c8e31152212c435848f24b9238e414840f11d522a6454854b0d5a223c46080a911c620a2454c8a911d5238e063811f83e6047c25448bf8b563ce2454c84b10d63b44473848f111e15a4414888383e6103c7bd484b9106499447786a91152223c190833b067a07a424a884b094e1ea43d887bf210222fa441c883111d212e232846b11c6496c42548838ad223aa43cc8791236220a47bc4091ef5230619b833b07ca23722f1c33b067a23042f188f6a4cb0cdc19e85cd0875246e248891aa4c70cec19e90d48ad715ac61f4879892a123c43c52618bd6405a454c339067a17742ed88a91d2e238a92fc26d0525497676888e6a4b70ce419e9259827e117283dc30520f522fe45f86310bc6239a92bc1cd038a06ca768c1891da149563c98fcf1fed46c60fb91b0a4a7290458e874d15e53d561878f54a4a3142c2fb90aca49f028c1e3437d87920df229dc53b0a7a1a92926c5610aba135a925c311036d2c3e34485a895f317b48374a738d7a18a251ecaf914e628f41838b0e94e70c04539524982260c4414b514b8bd6452a91ec69b0d1a18a28c5c0d12479372e8c58dcb09b23722923cde70c0e37aa7f5c33906d63fac26b524588ca2c82921c4dd09f2320a920c4e1068148fe6d486051b590f4e17083d3046d48f61de84009eb300f47ac4a098816282291dc1e9092212a28e7c79b037a11ea857d203239d3f160f98fc49eaf3d5c0834fbb8bee3eea536ca6d18691c963928f1e994b05742c7441d80a642ba19ac055066a1dac360841d2129317e287821b1d8208625c3cb870b1d0df665283f506b2004c00a8c5f06f948e61c784168dfb1bf4083470b825e1c2c15452378586463a0d4c17b060a06a2891c08d224509262728564841b1ccc0fe858d01ca1c54360820d049148d6054854b07c53fee24d8ffaa46712fc2b2442d881a46420c6c18d085a121a918cad7142d48be18f812f0e1d0be60e682f88e771abc0be84930e7546be06491ae9eef03247bb89f0a0830c047ca817b208141ae322906aa45b014c26e90bca1e315a435b91c3081e43c2915c8dd11b200ba133c0eb04cd48a628f852509ad489e34982f8a44b081412a51bf87be46fc1f352238996130c295522189a2130c2b2521f898a12f4295521d84de0ada90dc08502dd486601c819d016147461828af48fc713e428c416188d61d543fb87950e02) (ReplayFast.packedGroup 6 0xb4103826a83770aac19e82050376209c43488e9018e079435b8f0b081e1cbc77686f30fbe0374488908283770cf410281f50376208443d80c70ad23c2c207872f1dda1bcc3ef80dd122245e20ddc30103750aae1038205005a332419e8867117a07a441280c7119615a4785840f0e5e0bf43d886f31f1a3c1c0d180dc84d7174c14941bb840a35e209bc5690d6e3c2c39484ce81d30d2c8fa402d867a00b416080e911e2248441c85690d7207c415540e9805a04dc07481f103da0b5c40f40e9826e1abc01682c1040e081419680e90c5a1a0c31982f7119621d441240e9805a0b5c09b86af005a0b041968751067a03a40dd826b0ad20b04155c875065909ae16688b283770cf41038203106a208c2b48fbb0d8a34ac418882521c220da074c1370d5e00b4160832d01d21d543ac81bb04d6207c16c8613106d09ae1968751067a0c8442187ba83770cf41908569106a2164063812f038103a63aa873f026e00b4160833d040e08140dd817505ea03a4342856911960c0c16688b3055609646bc40e9840e08140ba82f5037a1d4477681370d5e00b41138225067a0c84130825f0f7613ec330880b0bca177c135820719ae361c81b871901d109ae18182cd114903a617480e904d5202e3a88eed037a0cf412f8207040a05d417a8831118e243c40582fc8cc31d4477681bd067a097c103820502ea0bd444c86611049226610382031f761d4477681bd067a098419086af0f7608140ba82f510ea22cc46582a50606361a43ac40f05f9202e18182e919d6381c06b857d1a3a0944704466186060ba46c342fd8eae1f843ac86f3067a08148bc891118a104de016833d0642081c102882711d206942b486ab05fa19840ba82f5117a05ec434880b04aa152c20781b520123df47bd81f70bae04dc4484661805a0bf447486ab067a15a441380c7034a0c8410382030cc2229c7dd8d2b05a6238447688470bb604c477d4661805a0bf447486ab067a15a441380c7034a0c8416b82d9108e32cc47642fd904e07ac16b8846834b18b43188633225104de24788e51ce640e2016c33d0642081c10282910526069417e88f1104e23a445e80c70ad21aac17b82f50d8a00b421b86930c5a05d40e688a710d223ac09b845f11c10bf60d2820705260a4419e820505fa049461c82f705ea1b1421b86930c5a05d40e688990ad21ae42e6812116d2117c33083071cde0cf4190882110ea031c0f88136913321ec183892090871d4477687590642031c0f88801054e070217ec20705220494103829102420bf22abc6af236a310441042fd834a081c14985ab052203fc5b485cd0cc21abc19587530fde366443082fd0d8a155c421486185860b1442e4557840e080c7dd86c5118e233c164855685fb21944528d5f05fa22c2330c33d124220e446888611246031c3628de311750696103829101fe0cf41908203040a19844788921107215a435c80c703e22f4c8da87590e0e2264440817b034a02a412a854b22da144c0e08905045a04a404282b710c204bc45d4bd385be049461c480b817e2362330c66111d2209c44c8bd310d1198610382930b560a4407f86af06063bd4330880b0eb646d4195882103da046c40f4661840e0a4407f82930b563bd418186af0c660814330854b04aa049416f8eca89a30bb426882ee9deb0c0c3578633040a079c620817b0eb21d4c38387ef034a24443304899840e2262775c2d7052134ae10382031a553ba60fa81ef108d3b2e054833d10ce20840638ecb081e21ea768c867017e230a74bc03b212d39be453830710c91b161038203040a0bdc17a86930d89378e358833d0ad20c84103820505ee0bd4316817519652f4e3198205060a12540bd8bd31dd624462a587c181520952268c2330f8106fe26a82070986134410184cb1f7606fc16782d1122106fe10382031f76135426184d1099633140df891085cf0b9c3dd4c938d6e159c774879291ef0d2c1f248a38ba63b72450c2eb05460a9477d489d8f5e01bc7c148938bae0afa448c84708ce2382445c0c920d92216413882506022082431cc4d1f1220f6204882e8fff12547c4470183ea23da216c1f1085915e618191b487df049486d433d87de0c4c1f7833d0cf2158c44943ef914615e4431833d040e20f41f782970e020a4a1f7c8a30af2218c41e833d07de0a244498445069622421f7c88b03ce1ffc3ad83ee907b0cf4445820704060b0414a8121107a0b2416188851141221e20383e28af30cf410383110af10cf644585d311460cf4183830310c600b4443433d913a174c45185ab11161ae419e8863005a0c444438c930c661984405875b21de081c1608899824a0a42442c1bf11090cf62e988a30b56222c19e88991bc6357a19ec88b113a174c45185ab0d720bf44438633092a0cf26f1c80b0eb631026afc4930bc534ae16a81be805b081c102830f005932862b180bf2449324e102854b04aa02fc4494c8d8552419c6244579824a0a5a1f7c4950d5a202c103830718821d6438383ef01fe0a542d585e30cc62264319888705fb064c17e43ef860e12540f483390af20fbc443889902ea0bf2380c49503d203fc102828911161ffc3ac8707067215e444390e51131184e235815f8bba04bc380873f0fee057c154861301fe419256acb6d08122dea402c58d219e16d228ec01b0b8a)) (q (ReplayFast.packedGroup 6 0x15a40f988ed0e5e0984785854d0a9e1adc02c87890dea037c06e8053103a2da202cc33d018e15a4476872f04c23c2c2a6854f0d6e0c840fd8f8713e20ccc04980590eee2da43c989fd0dda123c32987bb07e217842ef87708eef0cf43978f0b1f0e024c19980c70ad2098427c854d0a9e1adc19081fb119e123c32990ab07e21efc3bb85d90f892da63a5802d05fe0cf419081fb00661c9484b86330dc61efc86384d091db15340f987b10de61e1c83480df01ba00cc7c3808d1d711b962a7856903e6031c35b83210eb21d443d886f31dda470c25480df01ba3c2c13086530066022c27c86e50f7513ee19e88f90ad2031c35b802d05fe0c847e391b720fe218c8b88f8d0d8a153c32987590ea21d5c3dd86f31dda1f8427d87a71e161354019808b0dcb17fc372476d805a0c2445e45919ff23f247fb859121561dfc3bb86e10eda163c23386d891c30cf4190820704063eec69588e111da11942ed8f1b1f8923e641a88f910f623a44868b5712421ab401682ff067a45c47c68f8918c61d6424780a90f0e24547fc81890746121c7ce842523192d5e18b802c91f30cf441a890d005a0bfc5ab892111d21aec7c68c630eb2242405487870ac63fe41d188f711f12d5e01682ff167312547c488e8942b04c40978770907b103c41e49238ad2239a48ec71902d524460348b92921f1ed43ad91c091d7034c01748dd831246c246cc0b901661c22467c40f03e63daa464d0bb06c1231e26585050a0601b401748c5862e06da3b8c771042111b601a846c8a0f141c8de48c3885e167407e401b8036493245bc01b22bd22ce00d90ae9163006c91448ad8036480a452c01b23ed227600d91e28bdf006c2f74899803647b2448c01b2015221600d91d490ff006c7e545438036150a43bc01b1fe921d600d8a1490e7006c83b4865803644f2430c01b1701061600d818490b3006c5ab484380362ea2405c01b20c5043e00d810e8223006c0884139803604e23fac01b1ec903b600d80ec8e6f006c7714729803639f238cc01b1cf51c2600d8e7e805f006c01744d78036135a365cbef0f22299a341c24f0059198601d8342849707441254279897e09e230ac1f1065915e635785788c270c1c6af44d58ad21cda269c06b18bd133e31f867088a707d476b41bb89aa06ea0c0c5e70301110604d920a8283050490e43eb879e48321bec6bb16710bf62b8918a85cb0e0c1be42e1863e32ca155c1e91e6109e6263844084d7124c384420584021b2a0ddc5f104f10606263905082eb034c8a2402d805a20b401681bb121207c40c0833d0ad221d47c9402d82ea328401641bf8d6e23720c0c2e102ea00b4155833d040609ac2b484cf1dd20fac0c082e5201e20dc42e80c705fa3d841609155045a06fc10242e58d720fac267845310c245ec3aa82e50c26207a229c4cf040e080c172881f10460b242358fbb08a620c2172c33d0ad2080c063840f05fa3d84160860d045a081644e91c283030fac2678ee9040e08140168cc9117a209c42388ed0302103c17382e5114d0fae01682070b8e0b6414942e788d632bc163815f0f590b96207833d018e15a4190820704063eec0df8d2b11c2470c4768c750bb60b9c3d4426b91d200b4103826b099e21640fa86bb0582134a170c02d0556081c1028cc9099e3ba417088cb11d2216435d82e507d6134e7b0875505b20b3448e861311650b8601682ab05c20cf4413884721e211ac44888ed0bd6461a170c33d1dd215a41558175032e081c102802d19920b942bf854b04aa3b441028d81040e0b846c943eb840e081470282e11c050b96016820705820a4c2d585c707d606fc17244cf82ea081c08d8eea87d70cf41f586150592207c878885887d70cf441b90f112390b968b98861116d0aae11382aa82eb05d40ddc02d0e3246aa0bac175040e08140168cc9037609542b1886f0602230a0ddc207040a00b4664817503760cf41728301119615a44428251081e0bf426991a9119d0b960ba8207040a00b4664833d10f615a433081bb110a094417e84d3235221fa0ddc1bb11d206ec0ba8207040a00b466488a7110a081c1018fbb11c208140168cc90bca1adc19e8321018e103c63a82cd198a211a0ddc1750376081c102802d19920cf4190820307d61aec267886710ca21ec1728569037e19847b987a90f6a1eec3ad85d7223a3d82330c40f1109133e1038205005a33240ba8301099e158c46144cfa35600b20bac175099e229c35d802d067a081445988ad0ac609540548823081e318a267c1bb040e08140168cc90cc222f41038205005a332419e84cf04ae232c35d8207040a00b466488c30ac60954054868310491c662b188d88cc3198426746c59f1a3bbc130466183760fac10386611b0d1a0e2078fbc8cc30cf412b825906420ba40c088a087d707d40f4886883031aec35b88e882eb081c102802d19920fac0ba85e50cc2158c12a80a91f1a1d64379868310ce20840c0879310ee3e7c439468382ea081c102802d199205ec0be882511921e4c7cf88c48cc3081c102802d1992230c0bd886e8bcb22f40bd886887d70cf40dd83eb04ae133e1018d6a87d700b41f585630a962364437833d1212319c207882c87d734ac10382031f7600b419e8321200219e415f82b9189616ac09482c11dd21b4c3a887f51f1a23841f588ec8557) (ReplayFast.packedGroup 6 0x16342398c1488eb089c610847508f6124c5e782bf17ae30a42648539180a0cbc121825117ea3cac61245398b12162c5ea8c14899319741268c008927301407f844318ba44143b48bf90dfe1ecc1268be888f70e9c24e834b07ae11ea23ac1cb03a611d45df800f033e03fc0d883a706961a5c3478499093a29442478a570ce20f5423dd07d182111d66148c05177e003c07f87f3088611ce8828bf884cf099c52b447188ce2d62226c6ff0fb10c662388baf02aa2f8a03acc2100ea0c6461a444b8ada1b12210cc47089231121d3c42106260c441d344218396074c21090ff074d108634b868f22050fc6606846f18290fb68a78a42826304c426443d3884227fa1d3c499067b0cf4531848f14b90cf6248849516f10bb69098444857f136c614426794722902119d0e3133e0c0c4d04231824247aa106c1fb1416119450341fb88ce445a09acb4908ce27ba014c5390052448a071c58d09be196c29985b70fd23a9c39983d280af034406981108043138c32c86cd1e09006613d827d21c90006016801900020c4c41c400180320004016831106120c4c01088d1110224840bd81f1067a031c01682ff0642081c10185690d723e543ac875112163bb43a288011e16015c48c8ed30c72070445087bb0252224c45d40578d720cf42b4802d05fe0eb42078c4d18c646dc15f80a90a9610441f14021805a0c4c4784019805a0bfc19e82070032206c41a86ab104e0c4418488210aae20940f387550eb21d443a9863302f61cfc38387450fde41041768231046600842a784951e2e28dc0d385ab01fe00e414a898505b20b5c16686e3106e207c411820d20b90086319802d05fe199200cc019004200041f4802d05fe0c44184805711d221ec46581f10d5e0cac0bd86330eb21d4c38387ef01c624541d6849507da48d433240e38d5e0cac3a987ef0eb21d3c31984930e763e847f28e751d8e3a542254057805a0c24188805710ce3f1c45e4057805a0004184831107d20e9c02b833d005a0bfc0f881a51f25015e355833d018e00b417f8321040e07ec101881d10d2179447281e509260fc4383874f038206a419c8fa11ee2038c05580ad08961dfc39e801100ae04d41338d6688972eb41d48e7687e318cc355833d0ad20c84397874b0f7e200462485d7054a229c1669126874f008400c802d00020eb4127824d07c506963ab87e10d5615a42078fc721061b942c2402180020694208882d003300b40158021004e0064484831110de3f1c91541a5880e00b417f81a5104e3e2424a8311104106960f981a5005a0bfc1888b3910f5069635581a50f6230fc254833d0ad2193c01682ff062221a42ab82bf236d069601682ff0eb23e4c19e80c70ad21cbc1308f0b0e961aac19e80c7064200b4188830910d2069445e85e511c2312445088a6874b1b8c84b43638662232219ac41101d10afe19e87570fc2135448284950dc90a9e0fb8f9d023a20aa09bc6b70b09016606388ce800304dc02c80010816243209bc83500b320f4000c02d05fe0cf419088f90ad21adc02c83f1018e07cc0498001236e41fc7c686c50eb21d443ab86f31dda1f843d38f0b09aa00cc029853309b213e42aa87cf0fae1f447538e8b0dbe1ba43638f1f1ea201e484b851b02f62284385409383e6031c35b85690f121e0439886f50fbe3c2c13080df01ba420c2c28053006614cc26c85550f9e1f5c7538e8b0dbe1ba478f8f5100f2425c0bd922e800323e402c83f111be07cc19e86b70ad23e1c4f8809300023dec8ba847308ea0afa000c33d089a0e941d38333018e07ec0008f07119e27f438687a90066015426c84f70f36155476487cf0c6a431c19a847a80030cf422681f3092211cc23a80010f2604dc74087af1ee5000619981f3067a031c35b8569005a0bfc190800121e23dcc44b84d90f5200cc02a8eed0e8a1eec39284d104c100061ad86b7067a15a41908207040600042c28eb10fca1f7c2eb844b18a63bb409482a704c1000626c84f71d6a1f3c3eb87d10ed61ba436390970a3600042328362889b0e9c0f980c70d6e15a478592550e5e3bb43d886f30fbe48ec06f90830b0a00cc26c8ffe857f0d6c19e85690642081c1018b990b0640243f285d70896314c09482a7854e0afc23088ae826f07cc19e80c70d6e15a419087930e221bb42268eed0f760984153877081270fc447c805911be3e1c19e86b70ad204dc39787e51e16420c2c284d9012504de19e88df03e6031c37980dd01be1adc3d884a923860c847c389f1011a164422681c10332125c3d08ead1eea42ac09b4591818e15a42c887df1dda3c2c13090ab1d421b622c8c569210616147ba8ea121290fc61f8882689f7109422e43f180b220e4417833d11f215a401682ff10c63e340fa91910eb21d443ab87871dda1f847fc8ff709aa13645ab88210922024e8558ead1d31016647c86b7067a15a401682ff06420164417882710c645c47c681f52322123c32987590ea220cc3dd87870bae3f241ad844b209a20c202cc8f90d6e0cf42b4802d05fe031c0f984fb00b2160c8ba88c118d61f943ef86f30f0e3bb406f8033067a164446f405991be0cf40638059092a233c2b48c3f0f523bb413080530e8a07cc35b87b10a9e00b417f832107e60cc40d287bf0eda05ec2684059867a15a406386b711be23b47cc833d018e))) (q (q (ReplayFast.packedGroup 6 0x20bc41a8e450c1238f241ac6070c1a38fa419ca7b058626fa1bdc70906f520c64428622905f384c70886051c19208e411869314e520b656d82c713d5209e676916f1c19126e104822309360acc29d84d6904b0b2489c48238b8e1af43394821839e071c0d9481f8d261a24311481d84e600ba40dc4ed07aa4272402c4dd19051fce26e90df18ad1f5e1eb8eb68b27014c27c85928fa322440ef47cb81de00ba3dcc05b1ef11ece35e87370ce11e2e4b08981058a25aa3bcc89103651dde219845c8ee32264244476d814e00ba3b3c89d09091d7656b8ed924611cf659782c315d11c8e42f82bd0a0214aa388c65f0cba397a385c69909151bf6224846f1d5a1e2c7ba800d083d1ba6384845c8dcb17ac816441b915a106a241c0a3013e1432125c48304951b8e6ef8ddb0cbe36d236ac98308162d42264c89d0915042e073819f0072088437b810a8973137c298833308de162c3dc84b90ef21e3c26446cb91320ed405346c59a0e369c0cf8d428d4b0ed4243469d892a123c5284697831e187e0c5802e88f701140b181650b1e187c06081ab08f50f1605183c48d1f0b0c1648ae68ccb243c657466181a21052329c5ef0cf918e616781688c6b10948f4461f8002163c022810f0181186e0e78ef31cda15c420145e589b63a1a2d1c7b30e4630ca091c70902462eca2a2c0a103bd0f0e166886087830f0c1e08545091116862d085a30bc305742dac1571a85168e66a8159198d16868c18cde801f003c4884507801e141a29dc00f0a75118e00784628b2b003c8dd458f801e44ca2b6c00f0b45146e0078c588a1b003c75f449d801e30b224dc00f0b4112660078e9a81eb003c07a447b801e3c2223cc00f0a1903b600780ec88eb003c30d4473801e1a920efc00f03bd106e4428624841f136c10785b4801f003c60e43f188d62cca1d3cecd06810d76302844916e50bb6113839e857f2c5423389de83b3138c7a641cb801a48620cdc33322b1065e6bd80e18cb6205a03ac93108ca24da007c19717fa038403a8439001e30640ae8b9f06ba3012070c19717fa01d40cb80e11842106c09282bf17ae066c17685890a36038461082bf0f961f243b387dd068231c463c419b88ea066a03ac3f1179e003c0ac8c18801f01d40708c21032e2ff460281cb185211ec2398bbf001e067c63886fd0fe1072e1d3834b01c2065c0ec868f0936072c34e84390c5205b423c407580ea2e7c1aec0e1184213741a0819717fa1d8436380e118420d741238c1880eb0e9c24c834b180a00dc0708c21093a2f5c03a8c3514da41cc3b486070ad912761d38499069603846108197189e30d401b90730ed212745e8456d94d61276370858e893311d4037819703b2126c0e5817108f3415460c447581c2065c347869d0c510d1e104822c84433ab43c58be481c30d1c110849d192203841f883a7069630646028b8315da2e7a1a3c0e11811074e271829d100903861d38221069630140e9849b074e08841a58499068e113c07083f1179e0564210c03d1e061d720e9c49b074e08841a58499068e113c070819718e62f8c01e83430ed21bfc084822903a50d1e21083a704420d2c21b8bd50b1211d46398cb109c60d043b287dd0b6e197432c834688eb08a423a847908422f542c4843706b60fc41d3822106960e641ec8595177632ec2a0c15d006e3c1477c858e88eb11e423a842117aa162421b83f1074e08841a583df0bc20e54330803b0ed21b842b64479874e08841a58c0488eb10845ea84cd0b1210dc1f883a704420d2c885847508f230dc63c86090d9631dc1e5849f18dd11e6210843717aa162426684750a820fc42f0866108f21da22f0cbcb0b2b18242c8c4e31efe16d223cc6e1084210dc5ea84cd08ea15041f883a704420d2c01d847907ce0e542b6cca5173d11e61ad83a704420d2c1e5859488eb150488583a704420d2c6398cb1187a2f0c4c491e1007632b43b486eb18da093c634442184420fc4210821f17e110861d3834b084230642aa8c14884310ec21e8c190ed61d7c3b7878f050e0d6c23a84211886311c1a08343095e3a1223ac7730daa0a7410843f1832e2ff21c0c50307010c66224855517d6422a110cc1907e20c640cb869d044241bc23a42218932088408e89f3091e27e223ac1d90936072c82a822902e10c660cb869d0d1e126c0a6831887e31a740cb868f093630640e581d902da0c6682a81dd8b9a18920e9c1dd03b2072c0e98318878f11c44fc422ba21a0f1a0cbc21b17e215b40cb847518320fc4602822b18422e4460484dd06821d7c3b58555182a11e40708437179e1b64233890117d20934615422b8456065a1f8c56d032e2e4460484750866305422483a7093612645a983f1093e0f24608419797e215b423a81d90936072c24c8b9f00a630642c88c05087210cc5e7816b182a039c01a815720aa17144d481970bbf01e437c81048b2330645cf8bf10ada11d40ec849b039600dc1a1875f0ed6177c610861f0b224154604816b0aaa2d022efcbd714da11ac8394591893612741bc452d89ba14b22b6c3a708ea0a3419b856c8b0700f47ab456d844a11d42e98499051a43dc4d4822718422f5c1d3834b180a2e7c60c846b14d9155e01e91070215155622486d884430884248848f14ad14e612883de89933dd4006920e892711945ac44738b16) (ReplayFast.packedGroup 6 0x33e48918d5098ef1a4c34d869f11250f1629f83c498eb36e46808de498e736ec6a2819f1a112fe60ce81a11a2924365fc890c98e309b4167869305ed2d5e3248b5698df0c0c8b8448d913a1232435c03700a621aa61cc05309f230e2519ca33058a2952635c6090c1a34ea634c6b31916183e359860e98bf1cdc3394b4595ba2c4c1628b44966b17c47d948c797be0bd40e788c6966332a42a94545813a1512563c2c7158d188e1bf8623003a065256dc3cd123528c658e89f905862b8a3c1c9eb15b62a5c59a8b31025e1e0c7e447d5828e28c2326c1d5232a19322d8c5b10fa9215e0f9885694931ab44164a3181a6456a45cc8b9146226841638a4898bb14cc82f4c5b934629043328a5498b318547c78c5098a70754326409f813e077a627c3bf07d906ae08a81ab001e00ba623c0bf1f21311601b8cd4941f283c2328a1a98872c9c23589e0903b1e5c40e82f6987b1e5c17b827305f600bc0e681cf00d930e679385188b9f16fc2e784d6986f163c0604c2d927a263a5d2c23b22c5044e1498ba5053103b608980ec98570ebc2004c29a35a0de2528c24114a12776119890988d62cea119c233121227ac18089dc96772c4459d4c2599de055c6ad49fb940224b420689fa82e307240eb817098430db40364c1d8a06188a60cc5f105793056851843e982317c415c442181ca10822dcc3d7082d16ce079827a895f16e425785b2981b10448e646f98df2041a604d1d31dca27c246fc12711bd218e4318d28837b123c83488cf0f5206f43cd8f70980b15a48ba4c0190b20ff25fecd19033a35525f4cd03033a34f259dcbe915f60c1459d4bf9968e2c4c1838a4a960f2c1c594830114c52c0e5818b2506062df25fac27d04a928261898a0896db14ec1244b67947a103c49e4b21964227842348b2696172db45b3846913f5299657b8b11161624242348a6496170c1c5854bf18ad2159c512427984fe09e25f5c57d1b692f965f28d2d034233f25f4cb1114912f960d1819d1ac12f8e8fc8bd78d7e14ea4f2c9e508ca27a25eac367075e135a504c563235524be497840f14112f4e34f86910c410fbe2e683ee91831a6c4604a7b805e03ce0798a7a97a3220439b4bcf9a7a06846b94b7194022dc42348b7a96d73bc44c5840b16d52a9e2338aa69657278c2338b2a8aff15a42bf492f926a1024497423f87fe0ff40e381d5047d2f2e496840f1401161e25d90b688c7161c23148318d7a20c25e1c6bd0ce92efe7188d31033a3592178c2f11777430c13d499f8076267a5d7cc5b23e62e6a5d6cd631a5e06747174bab88062ea634d86950b522162215c42b0ecd2b261838af294d32b241808a34928f29a42058946973f21642014b9394be102452c4b9189da0f3c84e4b838be221fa5c0c729056d2de65bf8b27060e29825b9ca5f16fa0c1c5924b69899a48ca4c3c92d131a11a44c34b5784da0bda098c46702612d062048c9283db07b45a0437ba22a0dea2d1c03d0b45024e207809294db00ec80f48758bee21d213cc4cd04f119163228a6c8d4b07a474e46358c8e18d20c8c1910d4918e609e86388b4b10347c342f38b4a0bca40dc3911035050e0a1914a96a7020c03f8b51800200ba23cc20908f12d2601b9020909f213c8b34b418ad248da59fc1ff218d2ce634d91e68e03159c3804b0183ee46e2405d09f10152bb65578a23060a2a02574c27105212b9e85190e521d12b96851823b20292b869228b268a1b0274050850c95af2ca424a8a4291fb0adc15e82070be121fe84f887e909f23f4235884e93a70b2416289d294f703dc0ef4a6d84ea0bda535c27305e9110e221829694a32e6c8358f2e94731c2422f4a3786022c02503cf6f13bd27b657a8a43060a2ca207ac43d01ea113a488c91113d9224e449847293ff22148c340af9b1a375c6e98d7d015e36d23e9c1e7065919de34a8676864f1ad419345ef8d2617ba2a8c4e10fa6154223cc22308f1273626d85928d3b1a7452b849116bd272644c84868e170744385464d839a029c39442f385e603dc13d418f8322063c32642cf84da0b3a4d7c39f2285118e231870309ad1fce3f98d06933f00f467c420f8b1a083a4c9c5f30a2123c60a188f0910317cc440498589da42724b0c5c5238d19ee27c867b1ea124de1f1835892630f445ee492186962f9a48cc36d005d24566ec81571a9924462338b3e921f13bc1ac490d968e292c24a8f891625242e28085f8921308cc4d74905920a27dc4e382c513bd241686282c305922b82480c9f913be268c39d89f28d1f2eac34789c913c11a3e3478ae491f314f432648f188521172320c4e30c8237d2334c4e70cd21652476c69b0d1a1892474c6450c9222c2472c5030e05238634f81d708c117be2a485ee91bf045c01748c18d262302468c45d0bf1232e442862091931a7c0eb911b182d042e6ad8e1b1a42385c0858e1e918315242f84443a146110a45ec64b1ce120e600e883891770ec420048af9a6e181c69c4623801e0dfa168c2d1115a188a167c2cf1f85229e07e802e912f14f432284d691273fec2f984d6905b20b459d488186d6144243dcacd1636416c4ef486983de24a2433c64909ad218e69186051a4d1a3e34782c7159d17c62fa85f109ad01d64c9807490c3227444c848a907b17744e64839804a052a41bc5a50c9920d604e80d4905f)) (q (ReplayFast.packedGroup 6 0x854116439b87363194116496986d6116a4a5c1b9036d1a86350893d12d20c044a5495f943226ac18389e6855328f41198b3b1cae257c8bd8a690eaa1cfc154495f959e290c5948c8d15e923468928a42855f093c128893f055d2316276856303722312252c1db0d461002157c8d102620abc680824f000213b414b84a5133e41f41e783571a0610fa252c2d912be093c4688297055e09142a5843f01f6169c16082d7059a006434e84a492bf0b6409882af0ac6093c4688d0104a2152c16082d7094a23bc52548d1826213b415781b9079e10d40248d01048a093c000812104fe045c0fc88d120fa02ba468cced11d6131c322842b08020ffc35190570c450abe16c813106960aba440c3670ae60ff2157c8810d7e04c42768565049e257c14b82af0b0e089c5b4916507d609144688c15064614ec2fc843f08ae08941cf48d18a7a0e0c64881cf03aa076c17d853b214623424afc881044e2da409884ed0aca45941f58245049e10d48ed804900020b04090827f024a045c731844319da2dac4af89dd19de40cc718495f989e394a157c325055e14ea440c001026213b42ad822711021af4465490d92be25b2440c24f10a6089c1128563000204c41668881080e2dac1cf8367121a349c14b490d89da10d44864881859a093c4478853044e086c112855b000204c42768881052e34841cf8d27887e156c122824f09da405407d90a306de3d141a9881c9a430e0c2889015087d220616b824f044e086c2b181310a960b0421a827f024a22048a489211965347620083ff0ae60dfa681c5a701f633b2680c3d5082d33fe3dc808699fb293c23389a299df38bc71986051c6d3246648841699db23ac656c859080130261fe83ff00c644c237cc1570df12f5e5eb856491df3024477444380020e0c221841286e7481437283731175328602b840299230e0c4254c7980022da48508c0116d52f9660d819f17992e5630285e495a723ac201497180c20e2c5ca48bb805e23ac45d437d86fa25c2139c23904e62d4a55dcdb50346343a0f6ca351486269452f81ed14452a0e21d8be5086129961b8801a937f301450f4995846628f459d8a6508d210344ca490d84fe24320d6c301150506ae0d681aa847f08fc56989be847f11ac55d40d5973608fa032c06501a9316e6ec89dd1b6930260d081a319fd2fc6333866b0b292f968ab84448df31be403c49098292242475d445988b22422173c1ef05cd2d9e07d924895a7119423589ba959309fc8f94a37806e00f466341cb8396319248ec0b3017200ba087c0b30172043a2e0c6670cd6170465040ed8412088c076410f83ee043c48e49ff9f46275675d8c64921b22dc39b85a892133cd4213801a918f186400d42df874227fc1ce426784ce28dc56482df060a099a3dfcb1916c60c1c52947838ace15a457b8bf1060e2ada2e7c44916b1129e6de8db90c0a3702098c2d902610df6204840f12dd072e7f58f468263173c112824f048a094416081cb02621e0c113893f04360b5c8a48561005a152c63c837d0f7e41f4463864521ca006c42c869d1326415419484a715162c6446a88d30de225aa463ca3d16ce27523dfcc5b1a1e068c252c80f15162c6450384a48f07072c127825105821e0c0db811d19591e0e2e781cb0adb267c486444391d61012098c2cd03961054128824f0ada24fc1e58561080e173c01682450436089c16b8131003621644c990551b72110c1468be518b5110e222843b022e049c475840506ea0dc401786cb086104c616086450b86110c07f843b084e41540988db88aeb1a746dd456d8396105a252c56909490fee17a81cd118d04c68a48b3b04661acc17383bf02622b4a125c5690f7d072e1128c91039610442ae8227080e173c1128245049e09442a582c1073a15d416682d7127e45241fd828d087a092c63a83bf148e2fc48ba43fb927e0d6c35f802d0876092c60b8deb1b7237942b6865d00360dac1df878284970d6c35f802d0a96092c00d836b171201d41be8c090419092e2b6864517fe24241118c0320e62e720e5c4130b9e089c112824f048a09445b485870d7e00b41ce8365059a17e4125828d17c6300c5de81cb17fd092e1b283f90876111407884310496049c1fd4b8f8d661ab435b8b8e91d7034447549ff8a7615d423945cf844e093c016855b0abe27fc2e74ceba0fa3762664c225192132ee2b1899e8b9f173c16b8563058232b68b58cac8b9f089c2e791fc933f399c5a145cf8ab6158c112824f005a32ec11385cf133e105a447c68d111d32ee113824f04a224fc8d084070ac608942a582c1082e104c1ce836522922f9c659c3bf164a30145464cb18d1a1442429c68b10a532b65898b4308a625da654c19d1aa5264e1b88992994311e445b4c9398ee117a648c227074131e666b8c791ad636f49168dae814f029c384411986060462645c9e914360c1c4d6476d88260fee1b483fb07ea1db25e8c0d7173922062af802d17a219d4345868d0b52220445b4bd18d2a2f42641c6b1173131e668480d71b6928de51b8b1c932b24f44ca4c6d827e117c5fcc68b17f1121e0c48486916b0f2c45a499f8742267c1ce4bf98d261a6c449499f86ce104a2abc321240d0d0e75982108397267c1a187690dd62fe40ce81cb0aad2fe669f8c6d1aa12f965f2899f06861da43758bf91a96) (ReplayFast.packedGroup 6 0xe6200fc01f02620d2c00f8131044a0abc1138251048a0b6416682810ba60fac2198029073e02bc053836516d5029e5b485870bf22f8c2528b6a805310cc00083eb0b0e2da41a983830052027e053845c805317e4276916507d62f8c0ed8c90803f03641a580d909da09441228001003e01fc1c38391008608a40428739013e10e421985d30b860a440db83eb23f2098c13b853d103a00a4347827b021623c40e589951b31072e1548e0c80530e441c384ed1d7607b200fc0d9000221f404f84390522167400f855b08462e64116401f84a20364122887d013e10e4148859d036e39840b784ed00020fac8fc8353086614f40e5801f045a0e147548c3d04ee09ec478868f0052042c4ca882713f5007e06c81cb06a613b48b2858707d6087c10c8af5003e110a0e5c87d013e10cc1a98439052205bc2768ebb03960e1475481ed98f224846ec41cb864a027c11682b317c500a67068e271a46380470c80291c490366128824500021f2c27588a101b2158c2ae81cb043a01fc11480850106170c49f84d703da36946d38d991a0e068c4ee881d0d261a54288838b06ce25146d041ed80021f2c06c824504a222842b1855d0396087403f8083045202140f684eb0b86135c49f8319103a1a4c34a8511112e0e2c44c431986320a1c851843c863324fc04288b907760a4421b83ab07360f7c1c589dd06310e6e49f800107960e6c44c8995128e18346de43bb9bca36e40d18d1283db15742758251048a304448481411a422e0c143844f03aa1b2a0e5c4eb0002170c5cc81ca81b31f2c2e988a10f9609442a5912d0cea144c49f83bb0d1e36646d38d0716e6068c0f68a431446250c06c857e8777094427590a1043e08a48fc853d225a459412280011e1a19340a082b7050e012c227848b0a76073c0ba8b6b17ce0eec6ec46758f9647e429e88a1225a13ac850858704a209140008675043a01fc041881d127e21844b4868f1b32369c68388d1034645324b4cf0d02823234143844e8ceb44b48fc85870a9608b41d082090cea101c5ab893f12d2366459d8b03185a320c576496993da36f466b8e6b1b71072e11683a1073a10440e548a18b9a1f2a43dc49f1b750c666dc8d871ad636c418c8db68f9711643bdc5290c4d0b4669582d08e7b267439e45c188fe25d2211c2030b810bc605082f0875717cc4b440318ae6264a003c6491749000e01980371a1601bc7308d171a1e0e3c21c8d1b086a34442c5800500623a341ac83c91a1a345423784230f1e000c0038ffd1a3212e4259877b07551a0610387ca89a31a0426842c7863a22820afc2c702bd19b6482887a8bdf1a6c2f746698cda19a2168c5ed05a1316e294907c8937081c24d4bd79242415213bcc0107fe09dc4754bbf8376085400d4459813e0d2c22c4af5845a31941cf445995ea33241498299013e03bc21d8539000211625ccc4e5171b148426b44598b4e006c29083a1072e2d4c22c83b521d129d63ee84ae90ef21dc53a848f14dd2db61c4806c95eb027c1ea81310532049c04f83d502620a4c12285610aba0f641e58001087640542b290a321ca43a40538f348acb17c42b24a9598a630624cec2c91339251e493875d081a1cf4505483390662a52053c1cd03aa029a4a2c947081e2512477c7970346068467d48999a1e36d46d08ddb034622e21cdc117024e0d2c1d888eb11be2d4c1b488650735225e493840f0eb9223e05f893e90ef12542488b8c90eb23bc5df47979ab2383c0cf8d1e8edb02f402542bb98a60aea353c15902ba332a04fc2af013d15966298876813f0a64092809e80fb01f4017447f8d1631da1ddc41306df0e2420242df9caa3884304860d1cb90ad62f884d710b2148410a83670a2109260f98fcc813f0abc14c829301de152c000836f0b0e2da48278245013e13b402483eb086a15948b28bd7024214f4221914919da2dac124826d1d76248465989ed1c5d092613d85f90f2e20741b686e8813f0dbc35f8251048a0abc5b4904f05320a4c0778001049244b40fc812705be01fc10e8b531e1a10ec87488990a760eec34982b5013e122a1ddc2bd18a611fc1dd453b8b0e428443043bb877644dc23942df852609b4896812716d2413c35f858700020b7c786822d0a4e2db485082b5087643a4430817508262dac62d42df824e2da40778001043e3d2415986a711be14ec0c782de8d4f00041ce876d074109261b786bf048a0abc5b4904f0b0e0a6414980ef000209ec8728249024e10ec34790e90cea1a9c1148da5247e214e8198da68d4f161c116852716da225c22b8c3c8ceb087c7a4821884932da42c380851e1e3fc412483a115ea08b21b7c2af05320a4c07780010ab6157c1b78049086a214c44781210cea454443b82b1116e148453483870a2119d644788530a963d1433a86a70d1e34a45cc822d041231941cf845b080e21d46d24b9980020e441c38b989a5300041c783851733116c5698b6b1242387243ac23f17122e6403a436f8abe156c1578293000244b41b791510be221d443b82b1116e1484534888f0a220d9c1c58b6b1a4f2f9c6ec436f855e0a6409382450abe156c14980ef00023d1421d90a3202a3c8c40e81cd039e01fc1b7821700d934862f8887693db27b459d4c8d98a60ada627c21f1e192bd608982191fe245fc7a449ed84660b244f64a698a42))))) (q (q (q (ReplayFast.packedGroup 6 0x18845b047998312101c83e8fd9075a1a540c6881d038f071c7ea88ea8327064c32591628f2f18243314701859a0cea343c31f0d5217262ee86868abf149c5c6455b8d621aac5b243c591de1e5c692819d1ab90c364128ad48253007c12885c9118a292c5898b4312ee07c418d86b9062600b42af855b0a961e64380842d236a2cf43ac87510eae091477687e11532420c0638569080e035c4008cd704120c3457e817b038204a460c8add053e3662186c313005a191418690e5116e0f141ba4701848a0c4c016855f0a96292c41181a30c8a0c3487281cf078a1c0442c88808e032c4c5a187011679220620b84008f332d0c4bb854b037e2a622e4cb1316861ae42a5897703e20b0419687570fc2267c8418a988a47172429186268a730f8c19e43718a720b641b847959256103c4fa437191020dc42b9c6b30d762c6a22ac1f31fa222a21b8c3750ae610040e381d502d614e4160888107fa0d6c1b89055126e11546ec897b1daa1d543ca879892f7103c58c4799881e25ea22ac2c1130224ac22a86b30f321d6c76a896a92f727d422a8b60926f25ec58a845316a914e61ba857307fa140c287822c86eb15cc20080d103aa071c1fe83751102132c29c8043005e021c1128f328a732eb449b813114e614e42c34a738ae60ff4285850314e5321e6ee84dd1b8524de2b9840101a207540e383fd06ea22041128937190e447a49bc57307fa0dd420081c7044a07540688937190f05b42658110926f22042b983fd06ea10041128937175a0dc48189049097642742818f19039e122c2274c8399061ae43578b7c99072c943558b28926f12ec49b83e0975b15cc20080d103aa071c0e783fd06e20dd42878881044a320c2878251049e131425d84cb18321fd48189055035e369444b8bad1171320e26284bb09963064641911f09961fd2641cc83126f010c49b4c8387c2267c6d087f50d1d31e614c8111206131de1d68fd907ba0f8c3218047031a33b262fc03924320674006810498a70fd4643400b89ba002a61ed1df20f9229676f88a4985b18340ae8f2897f3035c64c4bf18f921f7428849cd81ae27325f4c1cf038e06c224dcec109363c325d1c69d1bb505160a282b68b5f43ac2d7467589c22152244c4890c6f02a40ad448997d22e8c31b869903a210d41a5812509121a6435181db0d221104200801f16d619c433a4be98d46076c1eb812515b632425d1cbe91746305c0eb869f086a117c16b905497d32e8c31b86910d3e089c3104ba38c6e421c0eb869f086a117c0908bd7182d18de054843902b5099631b82652045060e10a8b34821f13ac5f8407d8002043a01fc1f7000206cc0db8f13012e060c01f807c8e3307dc08e82dd02da07dc000830f1eaa3cdc05c8718960f2fa46b54b059b5215f46d04a7b840e2e8c0528a7a94770a4421c829290630a0c15c45f19dc217c2411cc2d17f228ec58386cb0602174c41182ff147619e45834823803e2bf2365ca3b160e290c8cf82ff160a14962e382d90a4a171c16c802d0abe156c36588308a4b14944114b05960a292c61e912d134930f6164846b1877114c4a14c2d94762c1c17f91aa97f3007c589481f9162207a5f1c0a9200528ee5f18a3b14852f8e18391d0974b2fe422d4b99838e07540b6476594ea1d9215ecc5311820af25a4c4d31f452cb60d08106961f01841c380869607494415c400ba17a002c5a4459381ae164a576c3d11d6d1b9e0458e890dce1c8478f80b1060a485a571c4d90a323f4c76248939126141a564c39d07ea0e82462c317127d228e451801f1189149601686bd0a3e149462f436f86de1002527ccaf08d6330a48cc67d07762462365c51f0d9520a63458828918b2d744624a4d8d6a18424f6c8eb13da21fa4fdd23f0c1a18246f949ed8d36494420249979972265a4e5c2671876494a474c3a31f6d0b4647482d082c305848e0402980520e8211bc533046d1b4601d86d084d309a462044d5a20213523f3c4d50fce3e3233bc68d0ced187e846861e933b148c4594995874616924c9c28915911906320841689fb13f46fc8e4881fb073c07e4975863e0c6c566496986e21702173c6b305cd033e52680cf14411e4632c84af0f223ad24a3d16914a925161a9804a821b3f240868ff692131a2c58748d1809221a2450c4ed073e06e244cc9a3060e277a434c4e906b10f6e1ed867090c3338c0ab8d52907b2c645298b5b0e762d8a2c9c57d0b2511a652a8a4f08d2268a2fcc1571aa90bd688482f489fb13dc27e8dfe8b3f115c285859f0bf119ce34686950ce5209e6f3857d1bd1141e283837e8c8304c42ae856322fd1206299848084072d9458e82c515c505ce320817280d7080c035802e903b0eb420047cba0a6329c42c46cda2e22c62365c02d0e6e2f0a29dce630a75120626f90d8845717347d540f989c61b32051c0f9014612041154675867a326a326d0e7190e17cc78a461f9f4608b2288c4db0a2115fe2bf8df109be37ca2bfc4db09b237d229dc64509ad144630285ae8a1b15dc792439b83ea0e6a07ec1d501fa23aa071c0e31afd12962ed883c884704947df43bb804a10a451c437d86fa103c596439b83e621a218cc9cb13c50aa65c3900c803f093c00f427b88f208620f6c60d18f5072e3458cb081b3428c10a9014815f0bd45ef861e814f143408840298702) (q (ReplayFast.packedGroup 6 0xe74230845b086a04e2107d2150749078e188893e83b73f9c59141d78e02454c08841d186fe132c01741c98c0a182a0d6c0c9018e28940d68af6836b2f5465641718c0a355a0b6c5cd22ed05ae17c925f12c608542e585bd10cd0426190824a81c327ec9238da481630e545b64077972e0842008c01101c2075c0e490848023042405880e100ee0044111820911920b1c116410981c202c484440e181c208940088439179a43045ce8109177a2f94111805303c6305a0adc08d0a623bfa084cb9d002201dc21c8bcd09de075c35181db03921f5c5768c1702d6303c2008157224103861128b9d01c212245e680b1183e088c61380cb182d03865de8c270162307c26d822309f2038400881fd0d321a445ce815b184604246078671183619640b683c918160ccc29884b9182642945fb858d1d9105b603b8b46821300cc084415b977a2e7401980b1183e01dc00882230d46076c2768ffd06b2303c2b783cf139a10044bc41098afa2732070c0110092010c02380b100ee075c0e481d1182e05ac5e981b1128e00440238c1701622f4c34f81d70392010c024816b00ee415422f842506ae07440d880e1133e105c5ed40e181622f145e48bc70c0a14da058c077002202c40708c0f1a02308a070c407016208a4070807700220c8c0e481d1177a308c2b7824f17fe13940da40b184520424070851300ee00445de8c0f173a000c20b841507920fa460d8c0b011a0ea4298877f1d5a1bac3e780b110222f9421c8c268213076c3518407041e1004070832317362ef45ce8bf31d9e1bac3ec8bbd00ee00440eb81c903a21a7c60d8bef184e10e421981b117ca305c0b5845f19f9038600880770d321a8c0ed869116ba1df45ee89310e1610046118c1b181e302c4be846f182610cc61383db0cb21b5203bc0e1044e004403b8109181e12240e481d1183e05c4611824d02b606cc22040e180ee122400881d70d22072434f80e1070e0e4c3148c1702da118449040e180ee12240088223064a0e1460b85a1173a301c0298bb100f21b5c3b58e8b0aaa084460990a501c10c6639e8319141505c61288077977a0d1c11180530066007c0b882270712035c03b86e10f9a307c11184f91612308a0b8c34700de042400881d70d3e11b41c2852908c2305c0b8856f00e911b61a3806f06490d1e1a383898212303a1a3c01104460c8c1a38385070e2ed427c801f176e13642be851915c61f1c5d08721173631545d3434783b61a8c0848403041f0bbc008415b844613e458487c70e423154605410980220e3c1c88223041208b460b8223173a014c0ad8bcd1762055c23690c10dba1bec084415b983e088c27c8c17002209fc21c8bf7184e083c3028c2682ab01ec040802e81c3088c5fb829d17f500460aa8c1f01c208940088b9c81c30e245fd401182b6300c0aa90b901c2307c03783470446014c01b832f03fa09041278c2317e644d40458c3510aa1b443b4801102020a245e640e181c216240988bfa8b13055460f838982aa42e4601815b044600ec60b82478e26091a1a3c155064b0d1c11141b5836a1a820f6c4dd18ad03860aa8c1f03da05541118209045a300c07081ed02b602a4191825517360a345ce8c350ed22ffc5e68c0b0dd6023490c41ed980605540ad8323015209545cd803b044608941928c61196e13e40f68c16864b2ffc01d8c0b0a62205c32f8c1a81c3056c19187c11736308c601803b18162ffc613853101c105561138c0304460c945fd8229173a05542c48c1702e211ec36b89050ed63a2c1c48c070422155414e90be8b1305541118229173a014c1138bfb02b6300c192856f226a1e2c00f8c2282ab168c2948229173a089c5fd815517fe300c0ad803b0b120c8c2e38c1702ba275c4ef830313f116262fd8c27209e138c2c48f528b4708a4113817082ab05541478c27180618dc5de8241049e2fcc61189891835055611482271806088c5e68b9d17f6014c0aa824f0cea308a2b7cbd1181d14be05f83e689eb00d437c431f8d721f4a177d07d06962daa170c8eb07fd096e23f8a3883c700d40ab85de8197014c23686051d5e1792047c4e30fd9013e26f858d006a03e475e91810cae19443af87690ec21bfc2d181d903c61ccc642817b190216340728201007a0cbc40980cb05de14cc38a804f110213d4170404f809e023c36040cb8bba0c7c09780e5040200f419787490e961d1c39f87f703821f6c5ec8f5f019613d42bb852f04b615ba2a9c4db0af6180c2d88552802302ac0388010916f1a744e5479189be1e42440d22f0ffa3d7a412c3e707ca1044884481d83ce1cd21fdc18b07f503e607c8c328b6f137c2db8f4f06891e662b4826089cb13942b181b9044e468a310c1b9053112fe16c862689330494859447b806e10721ddc017077510ae263842a85e3122423d41298ac604a2174c38b18a50b1e0218b0e8317062c535406380c620d207bc0f705e109260fa824884ef0ba416341bd881e06f2103c20704ed0aee84f82ba835701140d5446391c2118a228ceb7129510ae25f842a8687081c68141c78a0630a209cc8d9176503361a19118816b06240008fdb1fb20eb45b186930d121a5434c8487031a1e643568419084a071c4bf8b55080a07cc1ad80b503ee11444fa40b596aa10640008fd5183a077c24c8139016a27d40d880cd086e) (ReplayFast.packedGroup 6 0x36cc3ba859b005a09540538d4518e612ea0e4c59b005a1ad442c913b0d520fdc21587d70ae20fe4346869b0aea10e421a8b391196116c0e48e411c7a180c34e41c9886a10e40e4869d0c0636e20e4ce431c5238ec0e48e388aeb06dc2ba46b58d520d5420b46a99b721a9e43d8db48d4701ec0884691844a0a622cdc043005a13b440d801f16ba2e442cd87b9048a089404385438d22150c2008d1d21da21622cdc81b1b6a007c83e43ff80860b1c644884e8577230415d40fd98020ffc2cd859d01f9186e1e8861a8bd348f42f4469f875e3002317c62f228d016e030805a880b105420b83b1080918a647586288d3315a40638e791f9e097a348c0571731056e01984d902b519d60ae8609053a0b2c3a087430e661b7c38f841c8c5f1da4370847a864733cc1918c24880722d42014483836e32f40b54111890604422c4c40f16c1071e0e385888b2700cc26c85928bb313e45848fd318a916b62ec862f0b5a1aa43dd8c7c8ce30f2491c4029882600a2337c03d194519ae5ef88228cd309042a441f783ee047483a43938e360e4a267c6bd099d161e2078b7c8b0331cc0b54459834605aa225c19d02d5108e0cf816a86a707f477f420788960d4a04ccb71161610344c34097849a00042c0877d0a521164103834b0b0e108c092809b0132025c11386671bb2208c7158e371c6a38c470586090f21199e8358ff10abd081e10382ee8ca3230415c45f78bde116a103c24d09d21df42c08385044e011c14c8293040e0f4404d84228b0316043be89310b120b640238001038e1a6c346909321351606126907d09d22d7433c877d0b0214ac16c8299192a10d437286e3078e37622c0c2270a3e2d7433c85810efa1b8c6d08dd90c122d922dfc6591c61071e1fe8401038e050c475458989d244fc7d4852a8b0f089c84d45818b0237bc24f8dea8b031df46f044b19d161ccc25890368a6324a4235897287a7412c5a583d2809b0c1c3ff40398072341c1c883d720f2426a01cc81b1b5600e42198dad1b4e196405486c5007210cc11480e10c4e0e4440d8b651dba295201ccd430152160421f86c509de443c1e48043072200e410e8587010e01346cf83330a6202346d18da71ad2039c5dc81fd2031161e0a68d9f0072368c6d380e7044248222c0c81b1b5512ee01c90a8821f043c2df8b688307000425d84c5030514fe9088eab1e79148e01d8037197d126e2c6918088cb3c3410a849a8897270c1648ac686a72b2c57d432d8d762922167ce590cb6396a162c0bf17b905161098144845720cc4d88a7682d708ac1678a5b02d6290c2328c3b14bd08ae521816b058a0b2451a89a512860b3c52d816b08ca297c11591c305fe208c3d48c711dda08bc7858a22859f292c0b5894314860b3c4d282c908d6114c52f416b94c20b640b541ef897612f44ce416b94be0cb44d2816b146a290c16188410eb21ec40f791c3128507be521832d134a297c0b58a35058621043ac87b1149607bc35b8a6110de119c52d85eb0a4641bc1a984a9080e2e4c43991cc86a70cf48cc8425075622720b5ca5f02d6103c4a1416b94860d4c53085ed10de45c417f816b10450d4e19689a503de297c530846714b6292c6178ebb204a466c57c835b0832297452c8b9314c60cf4318856720d245748e787a8865b44b452542cf810a290c167865114c10b3e5218943065a0b041628a351e1a17dc8cd82cf0412288c52c86cb018e112a196c6b5128607c419687590f0e0d4c1ad836514b227c452f43538d6a250c0f8832d0eae1f843ac87b10eaa1fdc7a08001027e4964815869b11e213ec52f8f07081e0cf42c08513073a10cc1a883531e76170429f85868b03175c2c086110a961622328ca5f05ba19443da875b12861ae48da882305fe21b443886f1144519464a185eb1e0e3f5c837833c8c6f070c4154629879210120eec68d0d360772311cadf22e22c92285c30b127d0dde2858377077600ba02dc05b0809118620181d508c1165665085948933005400e8483010d0bc61788498835f011410981491d82117c3404169835e05a2305ce832385115606384548c07047482a45df9e5a495c41081ae87e3279423383f0862b0c540c2458788860e7a02ec05d20610de628186e506f115661c58061223d0e2627385031955043e1c4866f021e00b44214389a442161c29e410f821e199c1c4453d9086139c866853d09ad1396275866b0ab2199c27245cb8066423a29ec53d0711171e27485050a5512d62718c331db61d8425a87c48b6711fc82645b183461b422d1c01f047609522cacfb5080500fe08e803e849707c47d641af8002020403d824a82770474580411b9bf601e203ec11b23fe04ec78981f7062201f40d7458f91623c622c4c5ab1e7515be3cc8eef063d151680680551f5d14de35a91ef103911a62348da48a37158c8d345199a2e32a46de4011802216ca087c011021d120e00884828a0f00442a244e58022224a26dc0111749132e0088506814f0044053449d802230da0d5c011035512260088c6c88eb004431140f3802203ca07ac01101e911ce0088668801f0044007446d8022165222fc0110b1d0f6e008851a8727004424e4389802211d21a3c01108e5077e00881de864b007c12a422b881e45c200bc017024e08aa191c6a719e5092e00881f70fa1088e2f590388273))) (q (q (ReplayFast.packedGroup 6 0x369400e80270b9a1d541a8853517ae0d2c29b463f8c7e3f7a29bc4e7243e10cc26d45358eaa08a400e80270b9a139c1cc921f021e14d21a8c01d044e08a41a88399133e36821a8c227045233546d287550872350c0ab81a4804b089c6d2801d004e009400a85cd0eaa2b4c618914104520d441cc401d89ce140c00e802705fa170c26b43818bba14da00ec5cd003a0e0438d835b0eaa089c28986151b4a3684821846b125d185618c89270eba032440345b5862209522b8c2270b69097e06386150496097c3a8436f8ae20dba2daccd50b6a36923bfd07d0ef7099c6da47358bba094a0dac4110369094e52682530e691de62ed85368eeb24e423589988a6b41548b585b307ba14d41f34743836e495c410843d070a01b43a14747901e2cca3a1c02d008e1de2341c305060220b2337c0c90c83159c7738fa489d719bc6a3437f8ad21ac42c2437186ca0eb47f942ed9ae2337c6f389cd1bd504c600f8130855f0894176413185ae0abc098843916ba190400082d924960a2c2e985c307d60dfc83e899f06e2006a1bfcdd910ea251a07ec04309d6261421c80010f720dd429e80fd118e0dfa31ecdd919ba35346f08ddd019635ba31dc9df04d2275a2e2c4f918f516f6274838523650c5e2de85c5055e1714000863b062e2f0a31dc63d0c76207a2dec5c51db91626868871f180114f60218cfe8a0b216445a8b9e88f716244c044699a86331c69e847b1a9d043e00f822709ce043c341853d098a1404281851f0a0a1d5412881e30b7a0f3c21c843306ae116c1278245152a11a448283c488d322e423445bd84a2043c341853d0a3e1d0c3a383df03c61d542828503098a089c27385130eea00941da83b1049e16f4227828718222f7c48282671b3116f68a48c2f20fa16f23bac2510d0614f43a385030a0213fc262810f09ce1dd426d842508c246fa3bac6830a7a1d1c3aa8775087a08a412886830a7a1414262822709ce093c025824505222e0c57347758a3e140c27f8127022e2b4c82a8cea8eab089c3a4c121045205ba3a3c6830a7a1414262810f044e139c1ea83d9079608a4122874923261d1a3a4cc11152a0a1c0254747821e1d0c341853d07b2147c0f1824f2292101c11385130b7b24146cc8da71a0e1efc0d18a211246290229ed0cd0b7a14f22efc11d0bbd1d0e2b1810e8e7b2e1c2aa44b1853a12c474f45ef8bde230448546d5891e215a251c7070e9e1b5425147338d223142390c0c703ca310418386438eb21b04379902684bf3bb45f1825e8bcf00741de83b7005116a62f385a888a7260c2358b1d0592114a2c7c6430c8e163a043c17b0c663bea006cf5b0ed21bac0ce9219001a3d6202dc08700b61052301c603148d1c7e28190cc8617065400742d186160be413690a7042a39a432482d0823318cc08c41b5836a2e7a38dc227189d1c4e620879d1f411c2e400901d04bd061618881848df304743c64617861209b43809153028a011434b922710151676209841507ae0e7222ad07d05de0e62229c45316c50cce209919b082d00462ce8010865b0fd41f2422b84560ccc493832d08a9130e16e877a85eb493c17a41ef898607ba0b4c2d702d1166e20788e2828f051c61044cf8c92166a1ddc5c5099d00ae01583ba83070b4c0c1447d94e2252478387a90f3628fc23e8a6e8887110c20b450d8af614320dec1f3037917c601685f08a7700b429d40af805a02ba0c6c001080e41f41d6818d06aa15841ee418d875a063430b8ced06ae02f41ef46e5960a36aa200c4010d2a3e9a371c311111d1b5605488e91f411af627b87b6837f15a444a41a5940218840d289e1140a05ac7e3892c834b24b40df89e11402188450281a50c4b0bfc49f41a59f1a06944db41bf93c228043108a050d5602a44968bcb037e318c4db41bf815206fc3108a05140224b432f89fd136d06fe0548a01136e06fc496454f815a153c79446218626187609491aa802f101c1cf8001080e005c021899f16d60e1c04283511b4a17b65e5903d059224321a8cbe706a2045200bc87d002d0f4e5f08322802f1ce44688be1247213a400b86890c3a1af44cf816f0646278431082ff22e23e241e98910802f173439c88690c4a179c2f680168d97007c20b86ca88cb119463246cb89da007c1278251037206dc0b5899f10e9091e26e82468d8b031c35ad0f12386144c35a87a88d83031c0f886b9236a13543a885130d6b3bb443c822c8d2315a437686f31dda1f9445f87988d1b0b24588462984aa0c94866460394e20b244d545e3a45e1ed22d6c8a5089d166e11d82f68aeb0b6439c4379870a0de2004d1dd0011148e2918cd90066342a25dcf2f04a910ae11288aa80bb058c02e442980021054314841687fb0e1c85643f989ee31ea1fbd0551b490cce18c84090eb909d62d6871482b70ccc0ad40d58d5e47c42f140a7814e03541c8841481ab029c1778db4814f029c04280d504ea17343484275814e36e4016804307220e1c1a88bd7022b4794439842915a503560538391070e00b4021811508720d4421a88eb17562e7c0e4834b024a09d486480d5064904560168043014e0e441c38351087210d40e4834b022a03bc7b38baf064907261fe82e101de2ea2053c0a7082e1aa2053c3f70b361aa41e481c900b6010c04380a71b7d0fde35483d71a11029e1eb83c907d2) (ReplayFast.packedGroup 6 0x1734273921f004a00b43aa821f050e3044482402b8c7627e2013c5cd09ce14ac280921f004a00b43aa801d04520e242d58513140e450c82a911b09b610dc92b9149004e15c403689f6804f450c48240258b9a00741c4840709ce087c3aa82270b560a140129223243e14ac84c84731822140435f83470c5a009c82a85b306120e4a013c2ff1b4a45c44168f6d062222e2012c01d0b9a087c3aa82270a26007c1c780251e1a009c0158da4804f144c3aa85cd003a007c1c78227043e0094786802b05fe101c2d580bb1f12310c298802708221c3401740bb8a261d542e6801d003e0e3c113821f004a3c34015839b0002101c2d580bb16ee009c18d8f610eb2265c05e86650e6a273a05ec6f30b9a00741c48fed0822089c3aa822919aa087c786838f003e2e145778a1701921e4c0978157038202a46a1819907ca10dc2af8a7108ba0edc09140bb8a261d542e6801d003e0e3c113821f004a3c34015839b080e16ac05d8531123e239c3428253131a10444c840bb817a093405d40bd844e1d5400e85130b9a007c1c7821f004a3c3401582ff080e16ac0d28c43149e1f9c55640bb8942089c3aa801d0a26173400f838f043e0094786802b07360bfc20385ab08220f941d1866f005e1f9c473868504a6173455a402f93c6293c597402b880e1d74493868f0d6e104418c80c916823e2c320402793ce1d745278b36804b0bfc00e84070b9a1d542d58513004a009c208839b0c4645c43428c69164d009e28987550b9a007417f80250452101c11382ff0b560e6c01380d5051e1682013c39b004e159c56f4027a2e22cbc8e2896e804b101c1f88b8917ce1ae4208839b1f261d5c3f085850ace083200ec5d30452000405d8027050a007410f8227051e09344a28b810b9a009c0158755049a02ec012868e805700bc05e8027051e02ec00e80c1039a046401590390612065208cc2270b9a087c78681190866167c1cc41198b9a073422e85bd0879030628985ab0eaa17340178227043e02f47868da519aa009c1478d4302ae030405d8285003a09344a28709123204641b68457114d04663bb8398818320ec423885d070220fa05ec22719aa369401385cd0eaa093405e81571a8610e47c28da11a0e035c4c340bd804e090401785cd050a1d542d580bd142e26b450d89e9063e1d4c3f78613142622f44ed8495023102f6013824d044e369405d802f0b9a0a1417f821f0eaa16ac28980bd0d62030430887fd0eb60c9c0128b208183175c15c84a4817b26ac506877913cd02ee01385cd051e139c1139223043e0a1490f8c11005e1d548a489050b9a1d542d585130ae227dc4ef806d8e6a271a017c311004f01b405e8229004e00742e6822709ce030401780bb23be049441040bb805a0e640d585a0805f00b403680c1031e02f4013801d0eaa139c05d892b034a0e641b481ab005d02ee016806d035a02f4013801d0b9a1d542738513017606cc28181ab0a560da401781a483670e644fb41ad8b9a139c0d68399243e426423f8460835b140c1b2852a817716ac8e2802d20aa0e641b481ab18fe00be01680bb205e22440179257118606d20c7c06d021e030405e802d0b9a1d5427385ab0a26285c50c8935031e2e2450685db0c1e06943fd8c770f621b54508418f8eaa475c4fa40d5942e2e2450685db18d1030605e806d0eaa043c060852f0349030605e8229044e030483e81250645030603680bd0452043c013802d003a089c1cc81ab064614bc5b540bd8182009c016801d0b9a1d5411384e7043e170c06a855f120a2e0c05e8f0081ab1d54013806d01aa139c11385cd005a030410f8229021e0074289921f07320d6c0c78b57028206cc11986a1167628f416486b1104602f4017887f06d2230457b81ad0746103432041b3873200746da8db9005a1d5466b815d034a02f40178369125d063e30a868f075e0f7206ac243004d030601382430b9a01b4060802704520e64273852b0eaa089c2d58d9904ce439406a8571008a0a1c1fd40c1804e090c2e6850309ce14ac1c6802d0eaa089c6cc8da10182166429d8667050e073c2d081a5036a24ba060c9dd1b4901b6013801d0b9a139c21985bd005a011c0f3818f01820b1421c9257104208a40548755044e087c3a1806d038600bc4618b9f028208aa060c047005a00742e68755044e139c060834b243e087c0d941e7844e36940c7c5cd0b7a0074219802d004e011c374875517ad009e013818f087208a43aa8227036e0694241816b078a057463a418f831e009c2e68755044e2f9c6d285ed1bb1063e0138229005a0074273818f098a140c8ca8652831f08a42e68755044e139c289852b07320d9438d835b16d618546d040278eaa089c0138287036e079c6d28d43045233540ab818f06960f144d141e789ce1734016801d0eaa089c10f818f06960d5c90f81b397062412013c18f0872009a0c7c10f07cd009e1138290804b007c7c8401d831e009c00e85c30abd007600e87550452063c1cc834b087200942e6822705fa069418683d2831f17342e986bf0b9a174c01384e721a2087c90f80250eaa089c236818f03ce41544828c19182209b40e28285050e36e40d9826683cf00943aa801d0b9a30bc48240d5934627d44f989df13f2079c06a855b113209aa06ac90113e6277c4fc819d033e0352012c025044e)) (q (ReplayFast.packedGroup 6 0x3f400f8cba81fb08d42ae8357003e41f41f58001080e13b4098810f01fa14f43dc8375041a06cc1a183fd1a3a07245cc410f89da0fac00f823506ae41f400084070262093c0ca810f18020b842dd842f03920a62087c4ed07d6007c11a8357032a000411d823507d604c4116810f11da071a11dc50f18ca2d24138801a832b101c83e8235000204c42c4822d0d7e06547d18b4908ca41f4000885904e231920cacc31032a302211ac01f133d071e000840706960d5c0e382ee841b04c4106422b8262093c148420d849e28ea046c08d03db04c41278292811b02340098d92811b02346c68d91093e363a046c1ed07aa36241ec8d050796362c04684dd1b22093c2d88d8683db007c10686cb1b1207b43b486eb02522c4c3658d89168e093c1228d871aea0c1c74b420d84a234120f3c5cd03cd07ee09085cd05b6079e8e5816e836b44bc212825a83670d542e0412b825604b436741ad959a2c6c17389de835737846ee8da11b9e181c1fc41979b86377c6da81971bc1068601d876283333c345fa8fba832b04c45df418f868a1fe46604143a2e227aa091cf4b1be9046e5c58a0e823327fc22d8ebb08ba17cc0e683da8183000c033801f0cf102f603380031b86007c0608439017a16fc71b40c19c6a10e405e40678006370c002ce91000a36d432e8dda800b10e4024806709da2d741ac8435079e030471b8e5b1a66394472681a308de125c3d087a504421bac00291228183019c02484ed06b20f3c21a8b5d018238bc7298d2f1c9e392c0d1846f092e1e843d18ead0fe22ee425691888183019c02484ed06b20f3c21a8b5d0232368430484af0fe21e8c6eb8ddb1ba62aec5f64067887237846ec84390cf20464016811b1bba13a421a80670bf618242de921f1c36385426d85ce80cf012421c8067023219e408d8ddd086a21a40168d6f095e1fa43b58dd70aaa373c2de80c102420f1a08dc1190872144c302862716c904660338d6f087204c40338435023202f421c8227086a37646f08ddd1bae2e542c58bf0823304c471b8e351bee38c471684df0cb2162c1138e3719de38cc2d785e4817b1c441674067843610e403380bd024a171c10e843513fe376c6da8119114219e45bc4119824a10d428d8b3b20e221da033c5fb0231000e6e1800300ce376208cc5c705bd02f621c80bc820f13a429540bd843e189a033c21b00ce10d421c80bd0c4e14a44ff40bd80ce10d44ea80bd17ad03ae44e877080cf02f421a8439043a087c313839f135e415422d845d0d161a4c033827a81ab0cf41a5869c817b087488840039b8637646b78003049e10d474886051bae377c2c585e50f921f745338dda8007000c6ee407789b2377a001c289051e0a0c04b8dd90452000c66e8da11ade19d46c640038452144c7118cf51bfa365c001829d017a17ec2de8e4700ee329205ec15d017a12c2060c51f11da050c1b940bd81d610d4728409f8866375a018c08b203608d2017c5a50f0a3c1a013c61912d221646154025871601848188445004a009c1c580010b86299420a4025804e25c41c58061000213942a580251b4a41248188559080e0914127844f03c6064c6dc8c75073628f4119868d137d009e2ac832d07161052012c38b004a170c82a8001043a08a401384150062006a013c38b20aa322403090310ab210f41f2842505d213147b14025871601848188444803b02fc15340159c7605746784013805e03042e6801d071210dc7f68013017a00bc013801f004a139c1d584ba8027027c00a80130182009401688de813f02f406084e70b9a00bc012802d003a0e2421b809f0dd208f426d40bd805e041c0608027003e009401685cd003a0e24273824315b610dc2fb402f8eaa173400e8027005e144c1138229003e0e3c05e80d50152101c1f88b8900ea08fc35c80c70e65035620383f117121ae45f3841107ca01d41d1866f03f502f62e98107004e1484060802f003a0e3c00f8025005a1d5411485cd0712139c14380d50b8602f426b84cf0465035606085cd005e0074013838f04520e2410f8227086e0352083c1250181035666a8d9b1ad236746d180370e790306113801d0452030466a8d43006a00bc0ab8027071e007c01285cd0712087c2898d9b1ad236ac6ce8d991ada138440a83490ebe1da43b586ff0dd644646d3865f18be2d0459840c1805e0074013838f003e009411485cd0712087c11380bd018233646a38d6d09ea06846e340c18b4203046638ce509c2160c0d08ce0818328dc2d080c10ed20d24270811b1aaa1b7437d8b2d1bd9030651b85a10dfe1b8420e8469179e041a05ecdaf1b6236fc2a08cd6805f00946dc85d3044e0074013838f003e00943aa840709ce173410f85ab0a2600bc1438521017a030415c85d7024a2cec8a48c688183139c11387550b9a087c00e8025004e007c1c7802f1b4a148405e82070d06049445c40bd850e369417c91f30a76090c05dc8250d1d00be3aa82270b9a087c6d28025005a009c01785c305f2157c05d88b91a9e06846f240bb8c9208ec823402f89ce089c3aa8025005a087c00e8027071e08a4148843d01f6428c78690e9005e495c4108189183202c426290450b5a00a2017c5a10465009e11380271b4a17343aa8905005e089c01384e7004a087c39192570ba60be4036c2671b7100be11380271b4a) (ReplayFast.packedGroup 6 0xf760eb81b90cee15221edca3709d50f66203899f23922daa08acd7b102d00060008114832b00040ca40eb800203aa1e9c0011231009e0008026878b00042b24155800205521e1c0010bdd0ed6000850485a3000416843b38002163a1d5c0010c2d0aee00082ba8727000434f43898002150a1c0c0010f950446000811086f7000432843778002199a1bac00106ed0dce000891c86b300042ca4139800204e21abc0010abd0d56000869686a3000463c4343800227b215ec00105790cf600084da866f00044b4432d80022ea2195c0010f650ad600082b4864f0004608431f8002323218dc0011a410c6600089c8862b0004569430d800222ea174c00119d90b9e00088ea85c3000424442df8002324a16dc00108fd0b3e00088de858b000459a42bf80021232156c00118010a9e00086e8853f0004264429d80022e0a13dc00108c509d600088c084d700043b3425b8002106a129c0010ca5015e0008056848f000428e401b8002006a11fc001116508ee00088b0846b0004456422380022272110c0010b81083600088728407000433e41f580020f0a0f4c00110b1078600087f483af000439b41c980021ca20e2c0010e1106e600084d6836b055c65f41b185fe47ec133419f86ae1db208ac3650229063621c803881f7000407d85a711d61412053c03d048d00b66de8cd7014e35140c6802d1b3106360988dbe805b36bc01e82470059061e0cf8802820b0d143af803b09ba0cbc0ff8c5d0902145408240db96ca114c4fc40b59686282405a8187107a02a406d8b42830f2d8c18880b516b6123c4bf8b19031a061c4078125066e2dba0c6c0b516b6123c0c68b1903ea3f8c7c480a71686152c203852e830f0b0458c800106062bfc0c381e32362185c77e418d968628244bf8b190d7607d405a8b5b00022d8c318848f031a036c31291b51fc63e2466687590a96101c83e874f1a6a0f9c1f1813b06aa0e8c1d783b113ea11dc2338cb508322d544428a38831b02d405480bf1079036e05a8b5b16c6123c58c81f514a61efc3898fe31f120e8c2a58886816b2c644bf818d0d7602d417f80db16c61efc18188dd15fe192c28590a7154202a477e8c5881b728245a140b592fe06348b880db016a2d8c5a183ad21aa10945aa912f08ce07ec4fa40b581b625fc0f986bb06561d643d8818d187e294c05a8b4281b725fc0f986bb06561d6437987b1031a45c45a684150f2602a40d88b63187e294c06d8b42836325fc0f986bb06561d643798b4d0f2602a420a8001031a45c45a181290c7e0f9c1dd83e306aa0d5c1d981b4831b06345b740cf8a96033c0f481b10f7e1b320d8ca9b22e9033e09889411442294c06786b4832304c411641058aee04120adc1fd02b504162a68274805700ac4d140e78afa490a065c941081e294a016c21d1ad5006600c8dbf0322029c66b8db9003236fc0988d9902ba13b41ea801f03723adc0b7845118e6268a00cc0cb1b6e006401684391a8a039c6dc80a719ae055c01a84ef1b7607143eb8d0918e606c408283c90dee08846d941c5838a36e2016c0cb1b6e00642a5802d1b821aa46dd86790cb2240c0e484e90ce236cc25c846f09e61d9c5af41c99b8236ec32c80cb1b7200642a586791b6e162c6de84a70a222d943f586270d8e17940eb40cb819610d46a240cb803203fc2198dc11b76032c0e48d088197032c0f041c98a9619640cf8679036e295a065cdb90efa1a9a00ccdb91b76071400c8d091b7607242a58db9070636c41a581b1087210d46e084a70cf236dc32c844916fe48145ba401983921aa41c18db11b7a13646dc80a719ae006421c8435094e14fc6db40199b7636f46dc80a719ae351401a8157003237042198db701ce112490887730ede1bfc3c781050922107a00ccdbd1b7213640538cd71a8a00d46168d991b7616ac302865901963d2c21f8d6b1b0e03ec2d382ad0486006421884af088e45f43f441e19b8236f46dc80a719ae351414c80cb03af086c6b541c99b7636e41c781c5893e36d20d8c0a9036e16020c8c0fd1b690626259905e82d30d2c0d2413d82ae351209ac0a9023d036e09a818901b63fbc5a58425038a1a4c0c88fd506f6413206dc16912ca41540e483e704060bfc1dd83c707c60e8c09a80db0312075c0d881e1057e1abc09e41d7867e075a101c33f026a06dc0ebd07d00cd07264b2905520b241140988627049e00b4458416992ca173482a413d86561d643c3818d1ff22a842d28950826b0eb4243840107be10d45f440db91ea27bc2358135169e06241119029038a3f52061c1f1018e190c195401d823a075c160801d04da05140e4401d83ae11ec4cf811d0ae60b040fa80c312ce08344c183030c660cac3ac87530f621fbc101801d1281030e2078aff018615e48da8b6306020c5452940c3881e04f43ac87530f621fbc1068b63060618cc090820314a618e40b4806f01862fa405480da841b28244cf4203892a1e5c35241d78f2a0b2423d41c98002075a08ecb451412043e101810f023a28cc3c58fc715a1043e5458b19021e0476482811d066e2d12087c8d311aa1e2c520810f15e60c2430e820312f61bc461f410f92ea24143c58acd163617743588569021e29040bd81b30c662c7416091968367031c4068efb0e620a7c4004195876a1a8c81a8154821f07940f88a4081fb)))) (q (q (q (ReplayFast.packedGroup 6 0x7dc0fd8ae08273031c0f98f73087a3014878806d0f52015426c84f71dda1d140948f0a81570d6c592856912da031c190890d03e6236c0d280ab02d604cc7b9843d180a01b43d4807100e63bb478588010e4a083c50a817f0da504ce592896d188623342f592051626413420c8b230a52461c59481bd00de04e2055c1a506b625b40638b250d6e24340f988d711b602ac62188cd0bd630bc8268acf164648ec0be85e2815715a4063832103e63dcc21e8c0500da1ea403980ab1dda3c2c4008533142a1b4c049c17b02ee1c2a047c3e912da031c592814d011e10f4878806d00660aa2047c11300ae105c0a6890d164a006c4b680930bf6023c0628ad6811f15a406386b7119e047c879808f1105024e0a6816b12da031c1908b250d6e24340f988d711b62b8409f833309f62b3c59183ed247605f4467811f0f521b4c0198055015604cc3154057964a2a34486896d0306015c5898b1f03f62b840fb816b01260d6c157839924b210d490d40938ad2031c35b81f313e20fcc24a809283072c94546856912da031c0a681f311ae236c7b9843d180a43c403681818f52136477687451e16200427c813580a604a6299808b006601e431586d70db63a9c38a86e704ca08da02bc113162607ec570813f06ce015c7cb4113810a2c4a017c02f074604d447b40c5848e258201fc24d007d00c624a8f070f561fbc38287a90e8a1ed420786ad063a41ec624817b035218cc3a680ab0cc6163410283fb0da60314018411186261492087c6b907f1023e26c8916809f023c02740078612001a085c41106e1041e8f982f481fb0b5416840fb859a0eaa06cc61b0881023e01e808e81a7007c623407b897a01ea046c08d1b29034632b8552819f161c4c740af835e3c3203dc4cd072501763308404805b07ec083401b80ba10bc1228251003e15742b0802d05b60364057801b084e43b403d902c815f007c0168251019e064421780d900ba15742b082db048a02bc094850f0e06413403d80d2819f10bc00f802d01b215842ae824f04a20914094805d0262004c10f81ed1e1a033c26384ff0a062394089833d04a603ec0e681d505f6101483e885b021e3682067c01f003618a4876807b030102be128824f127d01b6207860b11510176127813100da004c14c81ed01de10bc2ae801f04a2091402e893f192a07e4057871f0a0611d4322823a815f093c098806d00260a640f680ef085e007c01680d904a224fc05782e70ac20ed420181dd21a102be00f821f002600b4094813120fa10540338da119ba37846b7862f019d01b600f802d085e15842ae824f04a20914094805d026208b47d1893f01b2034483e8415015e0cfc1f5806d00ce0f1487482990216173408740af803e1054128907d1a1e093c6e18c871b6a1dec00680af1a990366093819e81a741f420a8ba281a304c400f802d045a10bc2b0855d049e0914094805d01b2075406880d305ce0c6c167818b04320a6414888370b9a1afc23c40d9803e04c4016822d1f4610bc2b0824f076a100c2e1905303da325482a827105bd02be098801f005a08b41278245085e191400d8509042e093c122818b003e00b41288523085e04c4057830d050e41f40d58dc280bb10bc098824504a2007c127855d0ac2158c01690e500ba03f41168fa30222060c0e6831b032a121406c85cd03d906560e7842f0d2a0bcc45a806d07bd060e1d9848a8223439421783ad079641f449f877a81fb10bc2ae856100ba158c00f8245049e4394009851f03da4054111826b17820eb41e5877e80bb10bc00f8245049e43942b0855d04a204c402e871f0026087c31490d12132044c0c188fd20aa075420d88b51bb1017600f802d026208b421785610aba03f482a82df0636480402e40fd803e00b4888407b839a3e6c0e2406d867e03f411583d500cd017610a801a805b04c41a880130e7204c402e842f0ac21574016821d058900b6098802d023a3692016c05d085e158c35f85610aba01b483e802d027e0cdc13d402da0fa03f4203805d010201ec098824f0bbe0d44009842f0ac61584128824500de152c1c48111032a113c016818b04cd01b602e808100f604c412785df06a210bc2b1806d07aa0f3c2198319174501b6098805d024218dc5cc83510b860204036807b049e10bc2b186bf0ac209441228221076a3e6c26581d1206a062c47c42218262105408e8da080db093c02e842f0ac61afc1a880130ac21574128813f05c209ec219843704420cdc1ba84150112343c6e18c8710ea1b4202ec351002610bc2b18251049e01bc2a5805d046a24fc03682df005a281c4a3830701b50b7e09889051b4901b61278251085e158c0988235127e087478682f920aa01b211ac3510262004c39c405d843a0d44009842f0aba04c4818806100ba17a411a405d885e15842ae805d06360d442b181310d7e10dc16f845086a310fc2178563026208a431386bf191215842ae824f05320d4402e8061063609ec228c90507ed10fe098824f192910f620784c1238510c64318c6b115d10be00f8417133e094412781e302d62aec6ed441fa0860b2449741a38346399220ec97b12d5077e0fc919d03bd106e2038c3c880300646d7434f869e1db2003d06b000e06e21fec2250b5603fc84d43fb8642031c3874367827e3ed47cb41cb86ce072a1fcc56904bd) (ReplayFast.packedGroup 6 0xc20b2c41102c9013e145828904fa37cc6a9804f1b2505e620e81ac826f0a244184103834a24a409b8103126604044928a0912720c1c00d87130e763e241d180a9080e3edc3ca4137820624cc08084911249040e09b801b125e040c3ca4137826e24e40808925009a24a209bca090349040e19a81a482030c4444781a480db1adc2b480c70b36092c03686f30c1a1f9409b40318062040415540c98642470c87887ad0f5214343fb8e8e80633c1c3d5870503e600c40818338805f032435b802e82cf00f466a408783ca021a0b2cc0d1d8607bc106416382fa155a056c75d0ad2249c0638321015a1bb43798eed0fca1e642c287bb0542180456c40ad924e07ac063875d0582037c037815d0d69015e45c91490eba15a449380c706420b0439089e9138a212442281630bba1a1c0bc90091d021cb42a680dd01be02b402b41638eba15a4493832113d227142ee81b281e320b44e98af081b31b044f440bd86961a3a039c44501c2189c01e839100e602f46a68159010a280a05ec0e10c4e023a039c39101c2007c3138de91bce37642be8072807b01bc05580bd1a8600f46d2801f1b5613841a4875f0ec21dac3638085043a08a46b48da909f2039c3f18f211b4215ec2fd838b1b3a446436c844700ea222c1f840bd80de02ac05e84e11b4a03641c583951b3a36a427b83410a5a1d7c4fd876b086e368c2aa821d1ad1036603780ab017a138400f83410ec21b1c10e82291ad236a437287e2817b007c6d5409f8372026e1de83b70826325a03bd0330862116441740618282225a02fd0a30875009e6ec82291bba009c306818c804f009c0788dc2804f017c1288ddf00ee37646ed80611ba6026c2198dd7013e373c1128026813f3cf437e87c28137376c6e98dd9070e373c79e87c30dfa027a030cdd904a201dc02f84ef07a2026c57683870866373c06c8dd7078213dc79e844907d20d7c3e1405f8306378405e8dd902c6017c8188061071a377430280f18a5a13e410e8d6e80c30cfc114839680bf02f40788dd71bb23784271805f00c235bc6e783a70aa9058e0788dd71bb202f40b38de11b4218242c5859081e303c40c4816502c6117c0aa4189831206361128da08313376c6ec80bd1bc218240c482f12062146c02f8d6f03a601446c6865d050636d20c4cddb003e377c32c8765248102f66f08dc3017a019c1288229070e15fc6ec8ddd1b9e181479e8a750f91060e6f083fd1a99052616481a4826b0d2c4c54129883e0df206dcc490672098c89540938ea21d143ac86f30f4e31440948c6680f30b347864051963a01e44fc8983016a01441608a31012601bc0ae86c51549024e03c80b51306103c04983c7087a031c5524093930602d47868209037e2a92028cb1d130602d42078f610eb21bcc02887a715490146028807913f2260c05a840f163a0efc23885eb101e055c16c85cd10b6350c8cc81250d3901e603c842b00a101e6118805080b30f9c1f283ad082901465b2807900b2124c06d81491d7610945af805114ae0b4c8034079823a2a945b280b50d6e260c20781f3120e240c2b480c7163a3d8483688e70cca092c8c7903b0ea2145428b8eed0e8a04d43cc4059930602d42078b651f8a1ed43ad80591ec22c7202cc2c10536260c05a840f16ca3f143d787e11d021ea477681f3154a031c3cc859b06fe037c10480531ea200cc786871d16b21b7c58e816100f101464c180b5120e240c552840f0d6e48ec3d787e11d021ea43a28eed0f6a05f424881f3064215a406383fb0f323c2c2cd8059210643cc02884f9011602b426c8093025106062a884b3100905fe41380b482ef17646ea415199c615f4672413f9146476209dc30b16a104e689d81e88267075c2a481b88257072415b411f947a103c350411393c63f244d9403b9b5600ec0c487f2818b09247ee839a807700ec68340ab802e366a01cc2db0405005e66a80391b42005c114801b0dca02d200bc34b070e08a400b407386962dea01cccd504520e440c6803900863694313807307920b9424c8435054e36a46d68d9d06ba368a039ccd50452063410e803900e636a46d68da71ad2367c0fe84f909723d72047c34b2079009e1638061008610e421984ef121e2e6432680271a3901ce00d8daa807f2a344868b2512da07cc46b88db0642031c01f81a500e6023c37a80ab01be0544387408f807e06944b688db11ae2c94486807316262334621808f00361ed43c48f0713e22c7c062836502662b5a055c03f034a25b446d88d7164a24340398b13119a310c2f58569018e1adc0f987310dea3c2c40088a901be022c02980330a52461c59480ab0f521f7c61f90830e4a05fc36440ab807e06944b688db11ae2c9448680731626233462185eb011e1e043cd89f1163e0d9486b8133209a10640ed816a80e715a4063832103e63dcc21e8c0521e201b43d487b500e201cc7768f0b100214cc0458093167e015c1d24093a45e1b4c7a8812b0e39015e0638092807f24340c1814d164a15a44b680c70d6e24340f988d711b600fc03780570826105c0bb80ab0952047c8798181110500fe047890d164a25b40f980591eee2c7c0898057082e02ac01f813a8157006c56b83ed07762b8409f836509f5023e1ad80ab0272023c209811300ad04e64b688db11ae2c9448680ab029a04e4589808502ef)) (q (ReplayFast.packedGroup 6 0x35fc198858d01ca14cc0458352822321840ab81708217372428c85831aa504266cb8d571e9a3732080cd7f1b0634fc7a58d74809f37c40278dc8811b37a404681231aa903f667c8d1b1a0a345c7a58d1280e3086405b807081df096413b40e998ca0e7408e4055a2320d8402a8ce881bf04f466b40dba32604940fc40d5912e00b2069c11d229245ec33640c5847a0b3a056ca3d0d8a1a82052c2b303e9028606380dd013b1ac43484097807e025c641898d16f62de40614097829200fa049c07517120fc44ee80c2805b1d740788207124e1aac31980c3005901c613a81f480b7010c20a806f2092322402d83430d360e04493875d07fe05f2034c13b0629019e6bd8ea2809b006c8d283a311ee0692018c0c70ad20c8435583050062037c37686ef1dda1d1484086d30fde0984096804c80630c14063856906421aac03880310e5e1d2c404810904c2013673a84d080631c1c0e0814f067100be20383a1073e2f5c1b282ee800f031c35c84d5236a183426c8515207615bc83680530125000e003802f05b2000c43e8a8a80570b742e68c94800f000c3108a968007000c00340158d7246d43ab87e10eb21e1c37981f1081a10b48d789f11d4a153c0bd40078c4201a2001c02b0bf6000c4a8800714423f1c00a400780560c5c0288007061e00c42478a9f20e22a6405f81b7086a0162018c02b062e001c38c89b500062544207880f058603f453c402b8a5215d2001c0030c422b0a001c0031456193c003830f018a00ba001c30712b2006c24a80031f11001e03480a100562a5c0188a2f000e0bfc06240078056028454b8031145e2b0c0348f8d0eb21ec402886f9138202945578ac312ba006c034800702ca2ada018cac312ba0c046268aaf09222b045528ac312ba006c0038335156d00ae00d80690142025c01889591136227c5498a2b0ad6000e203802b00062aaa018c249014218cc026840f00ce22244468a1f060a00c424a8c3f13661ea43d582dd0e8a1c143f780db0b563c5a033cfc7015a0274247816b1452019c4cd82dd07663f7c0f08a210386130c808878c80cf119c5138a210bd641348cc86350a520dac344823e809b253c49e893b092a254c02681fb0206019c6664097812e1b8c4a94097812e1b8c555409d8606313204bc0a1013a025c056c40f18dd02760508069030a027437180ad007d031616c816c815b17ac1818c4d091e2aa454c904d233214a41b586890c8e08fa04ec09d003602844dd8a9106062a74553800701a62ac204ec01b0142119c4d989b50606069400380d3137101a6034809c814b257455e8467238502860508a870c4201a2050ca8102222a244a68a85014228747e38a7c81430fbc53f409d805e2b1203dc01b202501a60178a9700d22b0c2078665138244b40284069805e18844ae402f805e256c4a9894f00d2040c164846b193e1b8c49d4069805e44b44a8402f80d22ab4371802e80d301a403d89bd15260b240b0846b0cca0ca455c802b016a123c555810b157d01ee03d802f012f1b8c01f407b881e01a40178665020101a60c2802f805e28b45108a1f1456103c332912d133500be00d802f15562a4c02684070056000e00180b4805f3f1c2078495007e006c5458069082200bc5474069881e376a015c40f0055019e4ac895100ce119c0b2895680cf102420789548057102c559401580562a8a003cf8d235e1d640548787132a23da001cc41060e1d6425180e9157d0006113874909d20054294821f000e09341208227071e08a40008003064605a2001c227002608a42748015071e0e1400385290482093410f831100020a541898003112e01e4138835700ce2f5c09485a1055a0ee44d48cf680cf1684081405793d226b450d826913b5000e6d28cd50bc2040c06b8d068003007c19f800300ae225c6d2804917ae0004177405785060cfc0018049057a04ac19383bd05dd001e1138015003e0e3c2748229067e144c02b8013043e148412a8299052601240778067039e0274173800708020a6414980ef0092007c5dd8b9b053e21fc41480c5024a14e451e811f0f0643ea033c22909d200541c280570a42007c12a822700260a641498067014a08f41ab901501420afc64a823d067a0a4c138883905260a6409281de80cf03bc0248b5110ca03dc0038bba80af004c04b401580260052015c11100a1005600a8229044e05bc14c829504c6434c18483130b4200aa00ac21f002900b60568056802b13a400a802d2132012403d84e9086a0054016921f067a089c84c88d1009208a419f8067038e11541d88359053a225c1fb402d844e10e400a88ed005a234400a804904520cfc034807b822e10a2034c06700f61152016c51f087223b4274843500920cfc12d823b121203bc0ca842918b6019a00ac43909d210d42de8379002a0cb4468801b044e0a4c42d85a904760ebc33440158872025c11385bd00d20a0c00d826304aa03dc27484350b7a0de44688fb1003609541178439044e23b4281832b005a08a40928a51000e071c015826701aa005445b419588520c52034c529043e08a438d885f00d2187a0c8c1910cb2197c6e041919b76196c6f7418d9b86337401b819683130ad420941838c9e21dc23e8b0d034e1c143d58fe882fb031c21e405980360162069c41101a505ee2b38e92806305ec355840f092a) (ReplayFast.packedGroup 6 0x2e6c2a38411020d00d612180e2802b066c6ea400d800e0a34144800d029a0b6400a8035140e04944a3830722d62824028403585b205340238125006a013450489dc809b02dc0228243051a0a2413f899305ee1914349834b07a62a0a01ac28904fe00d2023c1250512095411782d9029a00bc001827f0582049c08b8f43008e28241a589dd19920e745ef841106b62d44086836d16562e2481d8074808f011c03d8cc9073a104c1b28be6808f27745f38bdf099e0b6c1e94035824a19ac7df40159b7a100466b84a71b8200dc25a400d85120b0400682d905ae040c3ca8a070006043c05a400d801a049416b81130349003614482c104aa08bc10d800305b20b5c0828125034a050c504834b001a332402688fb0822278a006c103143240ec4f540078582001c188821b05b20b34001800d2496090c05f80b3008e005466f8d4f02a635fc6b882591bd246146f380a901be0c8401a8407104e40f41ec83a10cf62bac359815f027e1ef432a80ce806b337c6a7814f02a600d46bf8d7104b2379c27c8de9230a037c09d841307d2013c6e8838307ea371401f8c99022a1abc12f404f80aa15143b985570e4e02441718236808f001c006924b017e013c0328046809f001c006924b017e01f416c821b005e04ec20980b3017202fc03e8be70faa0d941538373073a10cc5b34047882e04ea006c00700fa492c05f81a4800f0b0416b914904360b340068047000e0934121804f01be021c66f8d4f006a02340bf813a811b0f5c1e6814a810f093406f800300ca022c50480a900a206c4183896b159a2c5c0978162809f013c50480a904ce064c480404f819235aa003c047001a0b5c00182d904360b040038255045e013c0468a09010d023606f8d711bce37a466f8d4f1a26164c0ce808b816a25040878a40810f037c0018947196a281c183903b0ee9013e12a822f009d001e7308047001a0b5c00182cd05b2086c8a482c104fa0a2c1898241061215fc07e8007010e35c46f38de919be353c6bf8d8f1bd6039404585330b1a056c1a98dd5065e37141e48122810f15fc43080870222055c080808d1a7a35046ab81ff0a6623fc27c89a6810f33946638ce719a2333c66980e50b1a1c5c12b90dd01a203ba003c0fd0006040c043812d000e035c31e40878206031c19089ad00ae285c4e88a1b13d2276c2b785690d560a941518086800f03f417f812d000e35c46f38de91a9e363c6f580e503b216346e2815b07923752003c407000602d44d189df18ce040c8a480b510a2268c426800713bd019643080b50afa17e40a84047801a0b5c0d28015882e267c09d400d85ae0b6410d8015008e003412181f90226037c03283a1027611040178d711bce05dc6f44065816e0d3c1eb83cd082216741ed80650296282407a414b9bd237946e2865f022903d616c89dd0326062c5a8814701e9044e8a482c11fc2000c08180c70152101c208859d01ba0d6c3768e810f021d5c7b08112801b011c50482d7043600540238325045e0b0416c804f020a04ec06f8325045e39840018407082200346b88de71bd2337c6a78d1300a606741a5839d1b8a0d6c89a9243021a40ec522400d81be0c94730834f10c227742d182390072052c6e58cc7197e003466c414b82ae34f46a3846b0b8900e61a6838300722f5a027c003059a0b641608143160e0324504804e819310048398cd6809f0c8408181431916257c28c8bfd0af615a481d8f0b13d6271439686550b91011e00a82d700060b3410d81f90192090c8588f67034a013c1d0813b008e0f640a5849c809f3d9c1668413009e174c14b88290ce63d141a381cb021213c45648279026504267b380470882110a027c407034a037c160804e81930b5c16c821b0192069409d8105805e35c46f38de919be164c68940c985ae06940648d13036a33e2064c01505ae0c940d280df0826086c08280c90c9e042443083e902ae355469e84d9191e352c56482e5175e352414091190222355c3b587c30bc903261608407034a032400141438206268481d89aa8277245466e40df81be36e2091c1231ae2379c6f485931bb1048e43081571aaa34f42c98d4c8213112c66341059b72112c6a740c981be013e01f8b7302d6043c183898e802b0b5c00182d904360bfc13e828b062609041268e6101fa058431e81230822032400a804f198e339c669834b09363362027ce61051609f409d8383009e04140ab8d710b8a3712082cd57096a351a00ac103135a285c50d89e9002a282a064c28b05b2398413e80fd02c218f41898003064204b40828103051615fc17f8003058204246b88de71bd2050c6f58c390bfa0322084c28b0afe09f41a5804f0c0a0422091c28b05b2398413e80fd02c218f42bf831305fe0c8416081a50826048c1f4903302ca04f409d886119ca331c6738cd319a2333c66d85330e2e163410084f904160d8a0b2c41306ca1d1c85a8c9d007d04ee09d813c82c300bc0a44123851609f40d2810582460e0c0824149904e0bb2082c28b025a0a2c13e82c1009e044404681011a9e37ac0828dc481fb03f465f413d8afe35c46f38de909fa37446c78deb1afe07f4198858d0a661eda09dc57f10c2055c04681011a82355c6a481ff0a66163419886bc8247048c096cce319be181467341238afe04446b88de71bd2353c6e88d8f1bd6))) (q (q (ReplayFast.packedGroup 6 0x514193837b059e3b042f340158a4605cc0b38dab1b3636b46838d771b0a00cc0c78d69065e317400a858d17f216dc53686c3034214cc175875f00a62cfc018403382ce366c4358d68805f0024009800900021112016c0112325009e0c88df51b7e19746f6400f95b60e647dc83690146003a008c22700110036144828f0c4d002e6dc8d451b7a10040538d6a8013007c0038739001a0024008801f225a001c005807f043a00bc013806106e50036004802f01660044001801f000e44b4016800b00de08745a98141001900be00f802d127e0022008c01f000e00f40174009803e0022006c00d017e1a3a006c407064a08bc1cd80408013002c10e8007007a000c896802d002200cc03c82f902822d4c00480b7104636fc6dc800d16e10026005821d000e00b48968003007a0044019814116a601e4192823d001217c415c91a3050e01ec1f380e1207a349a004c00b043a001c016912d000600f4008803302822d4c192823d05f22e6c03c808300123d0c7db8327050e09c404b804305d202646dc4009805a002c10e8007225a000c01e801100660be41928b9b0522098c01a8129023e0fa46de84011b7e35ac6d9800901cd00d66ec8ddd006a3532019d14900de225c0138041045e0c92008c00b043a001c01e8003225a00b4203838b002200ec1218adb006605045a98f43012a02dc1bd8287012e19cc4254033807a01bc001803314121a3a01dc391080e452401e806f00060c94117803b0ba201040a0915116a6282411e818880831d7434c89268077101c001803300f20be45cd8097200a00840218db88023002c1c88dcb043a001c001912d005a01cc14880112346101c01e806f006609bc5a980b7012d00d60ac860d00ad00ce2039149124e22e40788e791d021ebc61f401185220c9413991a305220e44203807f007a000c04b8411106a07e4079801116a601e404480211b7237146a78d13033a1b42010cb8f0125002e010800b0486078a005c0070042090c017822d000644b4016803307420e7429180e91e92101c2878035001600ec2e89151018a06e201dc007045a0e7428783a1080e3d240748003005a010c14384d31e3a025a005cdbd19ae10046df8db91a1200fc00581810c1a036201ac22d006603a4121829100960ac405281f90a0d00ce121822d00760e7c57a850f006601ec0248019006a010c2d1915309de06ec0dc403395ea090c19d8b9b07c617b4019403b807601ec01d8407003208bc00180410872010e070925f167501068a4875d124e03c478580c70d561cbc34887b10082037201dc5a1234600ea020d1490eba068c45c403b803208cc38080bc804300bc003822d225a00b4192802107420e740748f490a1e00ec07680b901660294148403b81f6101c0548007045a08240019149007616840228adb007e01042e8915100e204cc09c841280832cec51e80a10d4100fe66b815d1b7100ee8a48103018e03743768eed10021e6433f860313ce27641808c62804300b41928007045a44b4020802d064a0064003822d225a00841cf8af50a1e03ec01c807b006b00d459d403981f6110400c85a105322ba411984ef07b9008600c8003080e0f5c7b380390872008201cd1490152168408180c723460374645809d12bd00be003912d005a00bc12181e3000e00b4896802f0486341c1178dab1b52366466a822d0006010c01c83a1073a366c7a4840706b6143c01d83450016043481d875f007e3ab478e8411075207e426980631b3e049c53d40399a0e00e46d086e501ae04d201cc07b009236946cc89dd0b4608e401c843900ee369a021c5a11a8606740a1402f845a0c940178041817e03b4032402f9b5635dc29983251b4a366466a822d005e01041ce8d9b18ca03ec479864f13b901061928da909b211040218040805f36940178da080870e0c21c80e1086a01d2020cd990b42350c6d38067089a2cb2010c049045a006419f829301c200841cf8af500d609b405b8b3b207a0302010c3d70042476485886732262454c59d403588720382016c241049a00b4003803d05fe0c4c2da830900fa00d4020821d05060a3c25f8003008613c406a8079026e04ac18f83270bea026a021c007005a00f4141821d051e12fc07082ff058e04f406a807917ad00d6003887d005a001c039828500fa0c24120824d0b6a0c4c01e82ff006a0874041800301aa01e4095831f0572165c2fa85d5013d00d601e8043072213bc10e800301aa04ac18f832705fa0edc01a407d810a00b6189802c80eb33546d48da51b3a14fc6d140658b420692016c00710fa00b414780070b42486c142822d00ca0e841ce8f4909a6143c3cf81a480cb00b41478007243616840b4405580060bfc06a402d8622001c07082ff061209341208055050644448a480ff1e86049c01681451d8229a415d83a3103210d41a5808f01d640cc0c1811b1bc900b6001822d18ca2bd41ce8407069600b44294055a436168414a826300ad013e065808a809b03346e84047904e376201ac2ef0067376c68784231a9900861eb8108802b00dc0108659096e23ca006cbeb1b79001e1128007051a0a2400680151bd236e46f5865b234e014200ac007051a00346f582891b7209fc6c78de9006a37a46dc8deb0cb6363c2c6820119be379c2bf82551a26086c01981491ae2376427c8015175e) (ReplayFast.packedGroup 5 0x1cfc3d88751003e41548b58a09024a27747e080d2803f15cc1cd801b02fe12aa00bc01b1b96003c00480b5001a0044001800b000e1684495879513be27dc03686c5021e02a4306810a801f003400485730022000c005800705fe007c00780170002168414780e0802f002c18881f90012001c001800d0ae60bfc0078011003e0c4c184824d016a0e6c00d856d0b420a3c0b980e10a26087c00b869b026e047466a8da51b36341c6b48021140d009621a91a2801b0024006852500a215d4009801b004d008e6cc803f003d003612682ff0022002c1cd801b0006001c00491a906120c440fc801f0b420a3c00688ed0a2600042b680178036045c09380590d3a005c203907d07c20ec4034402197f2135200fc0b512561e5436089de802310ac010821d0012002c114801b0006001c05a8011003e05e408e86e5082e1b8c504804f060e014200fc0b500360a6c03c83f720aa35c44138dd9082e105400f802507d20132010c21d0012002c114806f0036000c00382ff049a0904189842b171e02d4028800f0ad203842d5828f050a00844828dab0156341c6bb8da91b4a350c3618a6d0bfe061a010c009016a006c14d8199160641546e88d71104e376401180cc803f105c1e4805a802f02d42b490fa801704840054015823a00ba008c5731b7a36646dc860d001f02d458d847b01862602005c00f0056001c00782990ba643f410e8007001e0a640098009030a002c133833b0036000c003800900a2047402784951b4d002e0058d98801f001c0f38009000e0c240b78229043a00441428cc500de0534007401180120384222829502de0204037814d002e305414d81411896244c16581550d361d040ca805d1d1641f46b782111b9d003e08e8d431b0a108405540078262089c0034009801e08a4004400f8042090c0088009002a004c0198001052600d4138835700f200c409280db001e3efc48d90b1005202541b7400f824a011413880090a4e14a4000801f016e07d4340800f0785008600880090a52005401680130066007c000802f052600d41388357000600c412a823d24be01e40928127059e07d40e48175200204a401080ad1b7100d601a82430062011400880090a52005401680130066007c000802f0526049402f837706aa070c0e681cf02ea051c05890b10252003c0c64035802200242948015005a004c00f8001005e149c290829304aa03dc5288ae5057e02ea019c21f001100be6cd8c45005d00c60048013002a004414c402f9b3236ac6d6865b102e12dc07c40158012004c00f800900020044294802f048209341888309062600b4001821f0a4e4524141801500aa)) (q (ReplayFast.packedGroup 3 0x281c82a8011000e004c000822d0412003c00c8a3b000602d42b4839b00360954117825d1dda1d448bd811d04da3aec0f1802504cd005600480070026000405a80110036000c6f48cdf008e105c20a83c90b721b141f48dd50b96344a009c00f001a004400d80030016001c00480170026087c0b9801f20aa1c6c00a401f816a337c6e28d7100a61b1485e40178012001c00580030022003c01180b5001a006c1168017003e090c07681f9004241540578119023a10dc01740218036002466f8dc5008e00dc0468416803f005c0088007045a0824004800b0006003c01180b50ad2003400d8255045e0974395872f1dda) (ReplayFast.packedGroup 1 0x480b5001a004400d800b000e003c0098001147608b400a8a070006090c2dc86e5023a0074109821504de00141b9803880070034004800b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27308 : (runProg 6 (evenMask 217) (s27308,get4 s27308 0) p27308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h48 h82 h84 h86 h88 h90 h106 h108 h110 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5026 u38 38) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,(R (R Z6192 u18 18) u82 82),Z2027,Z2027⟩,⟨Z3080,(R Z7429 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z181 84),Z4186,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1318 90),(R (R Z5445 u38 38) u87 87),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2339,(R Z6584 u108 108),Z2339,Z2339⟩,(R u63 Z3237 63)⟩,⟨⟨Z460,(R Z4584 u36 36),Z460,Z460⟩,⟨Z1503,(R Z5671 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R Z6896 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3434⟩,⟨⟨(R u15 Z634 15),(R (R Z4866 u36 36) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R Z5825 u120 120),Z1817,Z1817⟩,⟨(R Z2882 u24 24),(R (R Z7199 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3978 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),(R (R Z5092 u36 36) u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2107 u42 42),(R (R Z6224 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3118 u108 108),Z7670,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4362 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1350,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1350,Z1350⟩,⟨(R u48 Z2466 48),(R Z6660 u110 110),(R u48 Z2466 48),(R u48 Z2466 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z4726 u120 120),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5719 u38 38) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2683 84),Z6975,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3517⟩,⟨⟨Z690,(R Z4910 u96 96),Z690,Z690⟩,⟨(R Z1870 u108 108),Z5970,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z7231 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5138 u36 36) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6348,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3154 127),(R Z7727 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4476 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,(R Z5502 u87 87),Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6719,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3317⟩,⟨⟨(R u79 Z550 79),(R (R Z4758 u36 36) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5756 u36 36) u38 38),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3581⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4965 u87 87),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1919,Z6056,Z1919,Z1919⟩,⟨(R u90 Z2998 90),(R (R Z7247 u18 18) u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R Z5163 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2240 u108 108),Z6486,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3199⟩,⟨⟨Z406,(R Z4530 u96 96),Z406,Z406⟩,⟨Z1452,(R Z5615 u36 36),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3359⟩,⟨⟨Z590,(R (R Z4828 u36 36) u72 72),Z590,Z590⟩,⟨(R Z1788 u36 36),(R (R Z5786 u36 36) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2798 86),(R Z7133 u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3633⟩,⟨⟨Z758,(R (R Z5003 u38 38) u96 96),Z758,Z758⟩,⟨Z1973,Z6148,Z1973,Z1973⟩,⟨(R u63 Z3031 63),(R (R Z7277 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5033 u120 120),Z917,Z917⟩,⟨(R u48 Z2038 48),(R (R Z6200 u18 18) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3087,Z7586,Z3087,Z3087⟩⟩,⟨⟨Z194,(R (R Z4325 u87 87) u96 96),Z194,Z194⟩,⟨(R u90 Z1326 90),(R Z5453 u87 87),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2344 u110 110),Z6608,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4610 u38 38) u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5684 u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2633 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3458⟩,⟨⟨(R u79 Z648 79),(R (R Z4871 u38 38) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1850,(R Z5860 u120 120),Z1850,Z1850⟩,⟨Z2912,(R (R Z7217 u18 18) u82 82),Z2912,Z2912⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4008 u72 72) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5097 u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2113 106),(R (R Z6232 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3122 u108 108),(R Z7701 u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z247,(R Z4428 u96 96),Z247,Z247⟩,⟨Z1364,(R (R Z5476 u38 38) u87 87),Z1364,Z1364⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6676 u108 108) u110 110),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,(R u63 Z3265 63)⟩,⟨⟨Z512,(R (R Z4740 u72 72) u96 96),Z512,Z512⟩,⟨Z1629,(R (R Z5724 u38 38) u96 96),Z1629,Z1629⟩,⟨(R u84 Z2693 84),Z6981,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3536⟩,⟨⟨Z695,Z4916,Z695,Z695⟩,⟨(R Z1894 u38 38),Z6000,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2961,(R (R Z7235 u18 18) u82 82),Z2961,Z2961⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4079 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1111 86),(R Z5146 u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2191,(R Z6436 u110 110),Z2191,Z2191⟩,⟨(R u127 Z3165 127),(R Z7788 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4494,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,(R Z5589 u38 38),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6737,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3321⟩,⟨⟨(R u79 Z557 79),(R Z4766 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5762 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2750,(R (R Z7044 u18 18) u82 82),Z2750,Z2750⟩,Z3593⟩,⟨⟨(R u79 Z745 79),(R Z4982 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1951,Z6098,Z1951,Z1951⟩,⟨(R u106 Z3005 106),(R (R Z7254 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4146 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1260 u26 26),(R Z5169 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2252,(R Z6516 u108 108),Z2252,Z2252⟩,Z3210⟩,⟨⟨(R u1 Z423 1),(R (R Z4542 u96 96) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1464,Z5630,Z1464,Z1464⟩,⟨(R u113 Z2570 113),(R Z6774 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3378⟩,⟨⟨Z612,(R Z4848 u72 72),Z612,Z612⟩,⟨Z1798,(R Z5791 u38 38),Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R (R Z7176 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3641⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5010 u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1977,Z6164,Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z5048 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2057,(R (R Z6208 u18 18) u82 82),Z2057,Z2057⟩,⟨Z3093,Z7640,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4330 u36 36) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5458 u87 87) u96 96),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u48 Z2352 48),Z6624,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u106 Z489 106),Z4686,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5707,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2645,(R (R Z6911 u18 18) u82 82),Z2645,Z2645⟩,Z3464⟩,⟨⟨(R u79 Z659 79),(R Z4881 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1857,Z5914,Z1857,Z1857⟩,⟨(R u49 Z2929 49),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3704⟩⟩,⟨⟨⟨Z35,(R Z4026 u72 72),Z35,Z35⟩,⟨Z1037,(R Z5116 u96 96),Z1037,Z1037⟩,⟨Z2135,(R Z6280 u110 110),Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z7714 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4450,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1381,(R Z5482 u87 87),Z1381,Z1381⟩,⟨(R u49 Z2512 49),(R Z6688 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z519 15),(R Z4745 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5731 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7018 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩,⟨⟨(R Z719 u110 110),(R Z4953 u87 87),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1901,(R Z6014 u110 110),Z1901,Z1901⟩,⟨(R Z2987 u26 26),(R (R Z7239 u18 18) u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4083 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5152 u36 36),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2211 u47 47),Z6460,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3182,Z7822,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z341 79),Z4510,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1424 90),(R Z5600 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3326⟩,⟨⟨Z574,(R (R (R Z4803 u36 36) u72 72) u87 87),Z574,Z574⟩,⟨(R u106 Z1752 106),(R Z5767 u36 36),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7049 u18 18) u82 82) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3614⟩,⟨⟨(R u79 Z749 79),Z4989,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R u90 Z3009 90),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3811⟩⟩,⟨⟨⟨Z146,(R Z4155 u38 38),Z146,Z146⟩,⟨(R u90 Z1265 90),(R Z5190 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2301,Z6548,Z2301,Z2301⟩,(R Z3224 u110 110)⟩,⟨⟨(R u65 Z441 65),(R Z4550 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,Z5652,Z1490,Z1490⟩,⟨(R Z2593 u82 82),(R Z6835 u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3395⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1808,(R (R Z5804 u38 38) u120 120),Z1808,Z1808⟩,⟨(R u127 Z2846 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3649⟩,⟨⟨(R u15 Z766 15),(R Z5015 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u47 47),(R (R Z6172 u18 18) u82 82),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3057 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u87 87),(R Z5055 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2083,Z2083⟩,⟨Z3097,(R Z7662 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z226 65),(R Z4350 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R (R Z5464 u36 36) u38 38) u87 87),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6636 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨Z496,Z4706,Z496,Z496⟩,⟨Z1553,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1553,Z1553⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6915 u18 18) u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3500⟩,⟨⟨Z680,(R Z4903 u72 72),Z680,Z680⟩,⟨(R Z1866 u108 108),Z5954,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2943 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R Z5128 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2182 106),Z6320,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3140 63),(R Z7719 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4464,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1389,(R (R Z5496 u87 87) u120 120),Z1389,Z1389⟩,⟨(R u49 Z2524 49),Z6706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z539 79),(R Z4750 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5751 u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7030 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3559⟩,⟨⟨(R Z723 u110 110),(R Z4958 u87 87),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1911,Z6026,Z1911,Z1911⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R (R Z7243 u18 18) u82 82) u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4110 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R Z5157 u38 38),Z1142,Z1142⟩,⟨Z2230,(R Z6474 u108 108),Z2230,Z2230⟩,⟨Z3194,(R Z7828 u110 110),Z3194,Z3194⟩⟩,⟨⟨Z368,(R (R Z4518 u38 38) u96 96),Z368,Z368⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5606 u96 96),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2542 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3352⟩,⟨⟨Z581,(R (R (R Z4810 u72 72) u87 87) u120 120),Z581,Z581⟩,⟨Z1761,(R Z5778 u36 36),Z1761,Z1761⟩,⟨Z2787,Z7107,Z2787,Z2787⟩,Z3618⟩,⟨⟨(R u79 Z753 79),(R Z4999 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1966,Z6140,Z1966,Z1966⟩,⟨(R u63 Z3019 63),(R (R (R Z7273 u18 18) u82 82) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4172,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1277,(R (R Z5433 u36 36) u87 87),Z1277,Z1277⟩,⟨(R Z2317 u47 47),Z6568,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R Z3228 u110 110)⟩,⟨⟨(R u65 Z450 65),(R (R Z4578 u36 36) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,(R (R Z5660 u96 96) u120 120),Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3413⟩,⟨⟨(R u15 Z620 15),(R (R Z4860 u36 36) u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1812,(R Z5810 u38 38),Z1812,Z1812⟩,⟨Z2865,(R (R Z7191 u18 18) u82 82),Z2865,Z2865⟩,Z3665⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z5020 u36 36),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z2009,(R (R Z6184 u18 18) u82 82),Z2009,Z2009⟩,⟨Z3068,(R Z7365 u108 108),Z3068,Z3068⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5027 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2028,(R (R Z6194 u18 18) u82 82),Z2028,Z2028⟩,⟨Z3082,Z7431,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z183 84),Z4188,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1320 90),(R Z5446 u87 87),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2340,(R Z6588 u110 110),Z2340,Z2340⟩,(R u63 Z3238 63)⟩,⟨⟨Z470,(R Z4585 u36 36),Z470,Z470⟩,⟨Z1504,(R (R Z5677 u38 38) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3437⟩,⟨⟨(R u79 Z645 79),(R (R Z4867 u36 36) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1845,Z5826,Z1845,Z1845⟩,⟨(R Z2883 u24 24),(R (R Z7201 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3998 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1005 84),(R (R Z5093 u38 38) u87 87),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2108 u42 42),(R (R Z6226 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3119,Z7672,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z238 65),(R Z4366 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1355,(R (R Z5471 u36 36) u87 87),Z1355,Z1355⟩,⟨(R u48 Z2467 48),Z6668,(R u48 Z2467 48),(R u48 Z2467 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u106 Z503 106),Z4730,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5720 u38 38) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,(R Z6977 u108 108),Z2687,Z2687⟩,Z3521⟩,⟨⟨Z691,(R Z4911 u36 36),Z691,Z691⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5139 u38 38) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6412,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3162 127),(R Z7729 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,(R Z4478 u38 38),Z300,Z300⟩,⟨Z1400,(R (R Z5507 u87 87) u120 120),Z1400,Z1400⟩,⟨(R u113 Z2529 113),Z6720,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3318⟩,⟨⟨(R u79 Z551 79),(R (R Z4759 u38 38) u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5758 u36 36) u38 38) u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3586⟩,⟨⟨(R u79 Z742 79),Z4979,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R Z6084 u108 108),Z1920,Z1920⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7250 u18 18) u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4130 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z5164 u38 38),Z1235,Z1235⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,Z3200⟩,⟨⟨(R u1 Z408 1),(R Z4532 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1455,(R Z5616 u36 36),Z1455,Z1455⟩,⟨(R u49 Z2549 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3372⟩,⟨⟨Z593,(R Z4836 u72 72),Z593,Z593⟩,⟨(R Z1789 u36 36),(R (R Z5787 u36 36) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2799 86),(R Z7153 u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3635⟩,⟨⟨(R u15 Z759 15),(R Z5004 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1974 u110 110),(R Z6152 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u63 Z3036 63),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,Z5034,Z934,Z934⟩,⟨(R u48 Z2039 48),(R (R Z6202 u18 18) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3088,Z7636,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4326 u87 87) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1327 90),(R (R (R Z5454 u36 36) u87 87) u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2345 u110 110),(R Z6612 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4618 u38 38),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1532 90),Z5686,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3460⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1851,Z5862,Z1851,Z1851⟩,⟨(R u49 Z2920 49),(R (R Z7219 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4012 u36 36) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1016 84),(R (R Z5099 u87 87) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 Z2115 106),Z6248,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3123 u108 108),Z7705,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z249,(R Z4432 u36 36),Z249,Z249⟩,⟨Z1366,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1366,Z1366⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6678 u108 108),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z513 15),(R (R Z4741 u36 36) u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1630 u24 24),(R Z5726 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2694 u120 120),Z6985,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3539⟩,⟨⟨Z702,(R Z4918 u120 120),Z702,Z702⟩,⟨(R Z1896 u38 38),Z6006,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2965,(R (R Z7236 u18 18) u82 82),Z2965,Z2965⟩,Z3759⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4080 u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1112 86),(R (R Z5148 u36 36) u38 38),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2197,Z6444,Z2197,Z2197⟩,⟨(R u127 Z3166 127),(R Z7798 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4502 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5596,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2533 113),Z6741,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3323⟩,⟨⟨Z562,(R Z4767 u72 72),Z562,Z562⟩,⟨(R u106 Z1749 106),(R Z5763 u36 36),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2753,(R (R Z7045 u18 18) u82 82),Z2753,Z2753⟩,Z3595⟩,⟨⟨(R u79 Z746 79),Z4983,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1953,Z6100,Z1953,Z1953⟩,⟨(R u90 Z3006 90),(R (R Z7255 u18 18) u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4148 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1261,Z5170,Z1261,Z1261⟩,⟨(R u48 Z2261 48),Z6536,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3214⟩,⟨⟨(R u1 Z426 1),(R (R Z4544 u96 96) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R Z5640 u120 120),Z1465,Z1465⟩,⟨(R u113 Z2572 113),Z6807,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3380⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4849 u36 36) u72 72) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1799,(R (R Z5793 u38 38) u120 120),Z1799,Z1799⟩,⟨(R u63 Z2824 63),(R (R Z7177 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3642⟩,⟨⟨(R u15 Z763 15),(R Z5011 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,Z6166,Z1978,Z1978⟩,⟨(R u127 Z3050 127),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z951 84),Z5049,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R Z6210 u18 18) u82 82),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨Z3094,Z7642,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4334 u38 38) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2358,Z6628,Z2358,Z2358⟩,(R u127 Z3253 127)⟩,⟨⟨(R u90 Z491 90),Z4688,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2647,(R (R (R Z6912 u18 18) u82 82) u108 108),Z2647,Z2647⟩,Z3465⟩,⟨⟨(R u79 Z660 79),(R Z4892 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1860,Z5930,Z1860,Z1860⟩,⟨(R u49 Z2930 49),(R (R Z7224 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4030 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5117 u36 36),Z1038,Z1038⟩,⟨(R u106 Z2170 106),Z6292,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),Z7715,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4458 u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1382,(R (R Z5485 u87 87) u120 120),Z1382,Z1382⟩,⟨(R u49 Z2514 49),(R Z6696 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z524 15),(R Z4746 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5741 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z7021,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨(R Z720 u110 110),(R (R Z4955 u87 87) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1905,(R Z6016 u110 110),Z1905,Z1905⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7240 u18 18) u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4084 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1122 86),(R (R Z5154 u36 36) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2212 u47 47),Z6464,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3185,(R (R Z7823 u108 108) u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4513 u36 36) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u84 Z1428 84),(R Z5602 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2537 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3327⟩,⟨⟨Z576,(R (R (R Z4804 u38 38) u72 72) u87 87),Z576,Z576⟩,⟨(R u106 Z1753 106),(R Z5774 u36 36),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7050 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3615⟩,⟨⟨(R u79 Z750 79),Z4990,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1960,Z6122,Z1960,Z1960⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7265 u18 18) u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3813⟩⟩,⟨⟨⟨Z152,Z4158,Z152,Z152⟩,⟨(R u90 Z1267 90),(R Z5191 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2303,(R Z6552 u108 108),Z2303,Z2303⟩,Z3225⟩,⟨⟨(R u65 Z446 65),(R Z4552 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R (R Z5653 u36 36) u96 96),Z1492,Z1492⟩,⟨Z2594,(R Z6864 u108 108),Z2594,Z2594⟩,Z3397⟩,⟨⟨(R Z617 u108 108),(R (R Z4857 u72 72) u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1809,(R Z5805 u38 38),Z1809,Z1809⟩,⟨(R u127 Z2849 127),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3651⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5016 u36 36),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2002 u47 47),(R (R Z6174 u18 18) u82 82),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3061 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3895 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5056,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2096,(R (R (R Z6218 u18 18) u82 82) u110 110),Z2096,Z2096⟩,⟨Z3099,Z7667,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4357 u87 87) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R (R Z5465 u36 36) u87 87),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6638 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u90 Z497 90),Z4708,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5715 u36 36) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6916 u18 18) u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3501⟩,⟨⟨Z686,(R Z4906 u87 87),Z686,Z686⟩,⟨Z1867,Z5958,Z1867,Z1867⟩,⟨(R u113 Z2946 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4050,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R Z5129 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6328,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),(R (R Z7723 u108 108) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z291,Z4466,Z291,Z291⟩,⟨Z1390,(R Z5497 u87 87),Z1390,Z1390⟩,⟨(R u113 Z2525 113),Z6712,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z543 79),(R (R Z4753 u72 72) u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5752 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z7035,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3560⟩,⟨⟨(R u15 Z731 15),(R Z4960 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,Z6028,Z1912,Z1912⟩,⟨(R u106 Z2994 106),(R (R (R Z7244 u18 18) u82 82) u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4112 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z5159 u38 38),Z1148,Z1148⟩,⟨(R Z2236 u108 108),(R Z6476 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,(R Z7829 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4519 u38 38) u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1436 90),(R Z5607 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2543 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3353⟩,⟨⟨Z584,(R (R Z4811 u72 72) u87 87),Z584,Z584⟩,⟨Z1765,(R (R Z5780 u36 36) u120 120),Z1765,Z1765⟩,⟨(R u86 Z2788 86),Z7111,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3619⟩,⟨⟨(R u79 Z754 79),Z5000,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1969,Z6142,Z1969,Z1969⟩,⟨(R u63 Z3024 63),(R (R (R Z7274 u18 18) u82 82) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3820⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4178 u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1287,(R Z5441 u87 87),Z1287,Z1287⟩,⟨(R Z2318 u47 47),Z6572,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3229 u110 110)⟩,⟨⟨(R u65 Z452 65),(R (R Z4580 u36 36) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,(R Z5661 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2609 49),Z6889,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3417⟩,⟨⟨(R u15 Z621 15),(R (R Z4862 u36 36) u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1813,(R (R Z5814 u38 38) u120 120),Z1813,Z1813⟩,⟨Z2870,(R (R Z7194 u18 18) u82 82),Z2870,Z2870⟩,Z3666⟩,⟨⟨Z811,(R Z5021 u38 38),Z811,Z811⟩,⟨Z2010,(R (R Z6186 u18 18) u82 82),Z2010,Z2010⟩,⟨Z3071,Z7368,Z3071,Z3071⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5028 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R (R Z6196 u18 18) u82 82),Z2029,Z2029⟩,⟨Z3085,Z7575,Z3085,Z3085⟩⟩,⟨⟨(R u84 Z187 84),(R Z4318 u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1321 90),(R (R Z5451 u87 87) u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2342 u110 110),Z6600,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z481 u42 42),(R Z4586 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1510,(R Z5678 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3452⟩,⟨⟨(R u79 Z646 79),(R (R Z4868 u38 38) u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1847,(R Z5835 u120 120),Z1847,Z1847⟩,⟨(R Z2884 u24 24),(R (R Z7215 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4002 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5094 u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u106 Z2110 106),(R (R Z6228 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3120 u108 108),(R Z7673 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4422,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,(R (R Z5472 u36 36) u87 87),Z1356,Z1356⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6670,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4733 u72 72),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),(R Z6978 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3524⟩,⟨⟨Z692,(R Z4912 u38 38),Z692,Z692⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨(R u113 Z2956 113),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4077 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5140 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6416,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3163 127),Z7731,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4482,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1401,(R Z5508 u87 87),Z1401,Z1401⟩,⟨(R u113 Z2530 113),(R Z6727 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3319⟩,⟨⟨(R u79 Z555 79),(R Z4760 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5759 u36 36) u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩,⟨⟨(R u79 Z743 79),(R Z4980 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R Z6086 u110 110),Z1922,Z1922⟩,⟨(R u106 Z3003 106),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5166,Z1254,Z1254⟩,⟨(R u48 Z2248 48),Z6490,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3201⟩,⟨⟨(R u1 Z414 1),(R Z4534 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1456,(R Z5619 u38 38),Z1456,Z1456⟩,⟨(R u113 Z2568 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3373⟩,⟨⟨Z602,(R (R Z4838 u72 72) u96 96),Z602,Z602⟩,⟨Z1796,(R Z5788 u36 36),Z1796,Z1796⟩,⟨(R Z2800 u120 120),(R Z7154 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3637⟩,⟨⟨(R u15 Z760 15),(R Z5006 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1975 u110 110),(R Z6156 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z3037 63),(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z937,(R Z5044 u120 120),Z937,Z937⟩,⟨Z2040,(R (R Z6204 u18 18) u82 82),Z2040,Z2040⟩,⟨Z3091,(R Z7638 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4327 u87 87) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1330 90),(R (R (R Z5455 u38 38) u87 87) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2347,(R Z6616 u110 110),Z2347,Z2347⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4638 u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1533 90),Z5700,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2635 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3462⟩,⟨⟨(R u79 Z657 79),(R (R Z4874 u38 38) u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1854,Z5868,Z1854,Z1854⟩,⟨(R u49 Z2921 49),(R (R Z7220 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4014 u38 38) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5100 u87 87),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2116 106),Z6256,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,Z7712,Z3124,Z3124⟩⟩,⟨⟨Z258,(R Z4434 u38 38),Z258,Z258⟩,⟨Z1369,(R (R Z5479 u38 38) u87 87),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z6684 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z517 15),(R (R Z4742 u38 38) u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1631 u24 24),(R (R Z5729 u96 96) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,(R Z6997 u110 110),Z2700,Z2700⟩,Z3540⟩,⟨⟨Z708,Z4919,Z708,Z708⟩,⟨Z1899,(R Z6010 u108 108),Z1899,Z1899⟩,⟨Z2966,(R (R Z7237 u18 18) u82 82),Z2966,Z2966⟩,Z3760⟩⟩,⟨⟨⟨Z88,(R Z4081 u36 36),Z88,Z88⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5149 u36 36),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2198,Z6448,Z2198,Z2198⟩,⟨Z3175,Z7802,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z318 15),(R Z4504 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5598 u36 36) u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2534 113),(R Z6744 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨Z565,(R (R Z4801 u72 72) u87 87),Z565,Z565⟩,⟨Z1750,(R (R Z5765 u36 36) u120 120),Z1750,Z1750⟩,⟨Z2755,(R (R Z7046 u18 18) u82 82),Z2755,Z2755⟩,Z3596⟩,⟨⟨(R u79 Z747 79),Z4985,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1954,(R (R Z6102 u18 18) u82 82),Z1954,Z1954⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7256 u18 18) u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R Z4153 u38 38),Z139,Z139⟩,⟨(R u90 Z1262 90),(R Z5184 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,Z3216⟩,⟨⟨(R u65 Z434 65),(R Z4546 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z5645,Z1470,Z1470⟩,⟨(R u113 Z2573 113),Z6818,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3392⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4850 u38 38) u72 72) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1800,(R Z5794 u38 38),Z1800,Z1800⟩,⟨(R u63 Z2826 63),(R (R Z7179 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3644⟩,⟨⟨(R u15 Z764 15),(R (R Z5012 u36 36) u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,Z6168,Z1989,Z1989⟩,⟨(R u127 Z3051 127),(R (R (R Z7288 u18 18) u82 82) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),Z5050,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R Z6212 u18 18) u82 82),(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨Z3095,Z7653,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4336 u38 38) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5462 u87 87) u96 96),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u48 Z2364 48),Z6632,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z492 106),(R Z4698 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 Z1545 90),(R (R Z5711 u36 36) u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2652,(R (R (R Z6913 u18 18) u82 82) u110 110),Z2652,Z2652⟩,Z3467⟩,⟨⟨Z669,(R Z4893 u72 72),Z669,Z669⟩,⟨Z1863,(R Z5934 u108 108),Z1863,Z1863⟩,⟨(R u49 Z2932 49),(R (R Z7225 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4038 u72 72) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R Z5118 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2171 106),Z6300,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3136 63),Z7716,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z282,(R Z4460 u120 120),Z282,Z282⟩,⟨Z1383,(R Z5486 u87 87),Z1383,Z1383⟩,⟨(R u49 Z2515 49),(R Z6700 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z529 15),(R (R Z4748 u72 72) u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2712 49),(R (R Z7027 u108 108) u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3555⟩,⟨⟨(R Z721 u110 110),(R (R Z4956 u36 36) u87 87),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1906,Z6018,Z1906,Z1906⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7241 u18 18) u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4098,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5155 u36 36),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2214 u47 47),Z6468,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3186,(R Z7824 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4515 u36 36) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1429 84),(R Z5603 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2538 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3328⟩,⟨⟨Z579,(R (R Z4805 u72 72) u87 87),Z579,Z579⟩,⟨(R u106 Z1755 106),(R (R Z5776 u36 36) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7051 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3616⟩,⟨⟨(R u79 Z751 79),(R Z4991 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1962,Z6128,Z1962,Z1962⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3814⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4166,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z1268 90),Z5192,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2304,(R Z6556 u110 110),Z2304,Z2304⟩,(R Z3226 u110 110)⟩,⟨⟨(R u65 Z447 65),(R Z4558 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,(R (R Z5654 u38 38) u96 96),Z1494,Z1494⟩,⟨(R u49 Z2595 49),Z6868,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3399⟩,⟨⟨Z618,(R (R Z4858 u72 72) u96 96),Z618,Z618⟩,⟨Z1810,(R Z5806 u38 38),Z1810,Z1810⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7189 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3661⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5018 u36 36) u120 120),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2004,(R (R Z6176 u18 18) u82 82),Z2004,Z2004⟩,⟨(R u127 Z3062 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3931 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5090 u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2099,(R (R (R Z6220 u18 18) u82 82) u110 110),Z2099,Z2099⟩,⟨Z3108,(R Z7668 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4358 u87 87) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z5467 u36 36) u87 87),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6640 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u106 Z498 106),(R Z4722 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5716 u36 36) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,Z6960,Z2681,Z2681⟩,Z3505⟩,⟨⟨Z688,Z4908,Z688,Z688⟩,⟨(R Z1868 u108 108),(R (R Z5962 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1059 86),(R Z5135 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6332 u108 108),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3152 127),(R Z7724 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4470 u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1392,(R Z5498 u87 87),Z1392,Z1392⟩,⟨(R u113 Z2526 113),Z6713,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z544 79),(R Z4756 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5753 u36 36) u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3561⟩,⟨⟨(R u15 Z732 15),(R (R Z4963 u87 87) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1913,(R (R Z6034 u18 18) u82 82),Z1913,Z1913⟩,⟨(R u90 Z2995 90),(R (R Z7245 u18 18) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R Z5160 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2237 u108 108),(R Z6480 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,Z7831,Z3196,Z3196⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4520 u38 38) u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u84 Z1440 84),(R (R Z5608 u36 36) u38 38),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2544 49),(R (R Z6757 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3355⟩,⟨⟨Z585,(R (R Z4812 u72 72) u87 87),Z585,Z585⟩,⟨Z1783,(R Z5781 u36 36),Z1783,Z1783⟩,⟨(R u86 Z2789 86),(R Z7114 u110 110),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3620⟩,⟨⟨(R u79 Z755 79),Z5001,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1971 u110 110),Z6144,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 Z3025 63),(R (R Z7275 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3823⟩⟩,⟨⟨⟨Z176,(R Z4180 u120 120),Z176,Z176⟩,⟨(R u90 Z1315 90),(R (R Z5443 u87 87) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2319 u47 47),Z6580,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3233 63)⟩,⟨⟨Z455,(R Z4582 u36 36),Z455,Z455⟩,⟨Z1499,(R (R Z5663 u36 36) u38 38),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6891,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3418⟩,⟨⟨(R u15 Z622 15),(R (R Z4863 u36 36) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1814,(R (R Z5815 u38 38) u120 120),Z1814,Z1814⟩,⟨Z2871,(R (R Z7195 u18 18) u82 82),Z2871,Z2871⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5023 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,(R (R Z6188 u18 18) u82 82),Z2024,Z2024⟩,⟨Z3073,Z7382,Z3073,Z3073⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5030,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2030,(R (R Z6198 u18 18) u82 82),Z2030,Z2030⟩,⟨Z3086,Z7585,Z3086,Z3086⟩⟩,⟨⟨(R Z189 u72 72),(R Z4322 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1324 90),(R Z5452 u87 87),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2343 u110 110),Z6604,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4587 u36 36),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1516,(R Z5679 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3456⟩,⟨⟨(R u79 Z647 79),(R (R Z4870 u38 38) u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1848,Z5855,Z1848,Z1848⟩,⟨(R Z2885 u24 24),(R (R Z7216 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4006 u72 72) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5096 u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u106 Z2112 106),(R (R Z6230 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3121 u108 108),(R (R Z7678 u108 108) u110 110),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z244,(R Z4426 u96 96),Z244,Z244⟩,⟨Z1361,(R (R Z5475 u38 38) u87 87),Z1361,Z1361⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6672,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3264⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4738 u72 72),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R Z1628 u24 24),(R (R Z5723 u38 38) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2689 84),Z6979,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3525⟩,⟨⟨Z694,Z4915,Z694,Z694⟩,⟨Z1886,Z5998,Z1886,Z1886⟩,⟨(R u113 Z2958 113),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4078 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),(R (R Z5145 u96 96) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7781,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4490,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,(R Z5587 u96 96),Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3320⟩,⟨⟨(R u79 Z556 79),(R (R Z4765 u72 72) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5760 u36 36) u38 38),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2745 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3591⟩,⟨⟨(R u79 Z744 79),(R Z4981 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,Z6090,Z1923,Z1923⟩,⟨(R u90 Z3004 90),(R (R (R Z7253 u18 18) u82 82) u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u26 26),Z5167,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 Z2249 48),Z6492,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3208⟩,⟨⟨(R u1 Z415 1),(R Z4536 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1457,(R Z5623 u38 38),Z1457,Z1457⟩,⟨(R u113 Z2569 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3375⟩,⟨⟨Z605,(R (R Z4839 u36 36) u72 72),Z605,Z605⟩,⟨Z1797,(R Z5790 u38 38),Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R (R Z7175 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3639⟩,⟨⟨(R u15 Z761 15),(R (R Z5009 u96 96) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1976 u110 110),Z6158,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z3045 127),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5046,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u48 Z2050 48),(R (R Z6206 u18 18) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3092,(R Z7639 u110 110),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4328 u87 87) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1333 90),(R (R Z5456 u87 87) u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u48 Z2351 48),Z6622,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3251 127)⟩,⟨⟨Z486,(R Z4682 u120 120),Z486,Z486⟩,⟨(R u86 Z1534 86),(R Z5706 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2636 113),(R (R Z6910 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3463⟩,⟨⟨(R u79 Z658 79),(R (R Z4875 u38 38) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1856,(R Z5872 u120 120),Z1856,Z1856⟩,⟨(R u49 Z2927 49),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4018 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5101 u87 87),Z1023,Z1023⟩,⟨(R u106 Z2119 106),(R Z6276 u108 108),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3125 63),(R Z7713 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4446,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1371,(R (R Z5480 u38 38) u87 87),Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R Z6686 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z518 15),(R Z4743 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R Z7017 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3542⟩,⟨⟨Z718,Z4920,Z718,Z718⟩,⟨Z1900,(R Z6012 u108 108),Z1900,Z1900⟩,⟨(R Z2986 u42 42),(R (R Z7238 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4082 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5151 u36 36),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2204,Z6456,Z2204,Z2204⟩,⟨Z3177,(R Z7818 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),Z4506,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1423 90),(R (R Z5599 u38 38) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2535 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3325⟩,⟨⟨Z567,(R (R (R Z4802 u72 72) u87 87) u96 96),Z567,Z567⟩,⟨Z1751,(R Z5766 u36 36),Z1751,Z1751⟩,⟨Z2764,(R (R (R Z7048 u18 18) u82 82) u108 108),Z2764,Z2764⟩,Z3613⟩,⟨⟨(R u79 Z748 79),(R Z4988 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1956,(R (R Z6104 u18 18) u82 82),Z1956,Z1956⟩,⟨(R u106 Z3008 106),(R (R Z7258 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3810⟩⟩,⟨⟨⟨Z141,(R Z4154 u38 38),Z141,Z141⟩,⟨(R u90 Z1264 90),Z5185,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,Z6544,Z2300,Z2300⟩,Z3221⟩,⟨⟨(R u65 Z440 65),(R Z4548 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R Z5650 u120 120),Z1471,Z1471⟩,⟨(R u113 Z2575 113),Z6822,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3393⟩,⟨⟨(R Z615 u108 108),(R (R Z4851 u72 72) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1801,(R Z5802 u38 38),Z1801,Z1801⟩,⟨Z2829,(R (R Z7181 u18 18) u82 82),Z2829,Z2829⟩,Z3647⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5013 u36 36),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1990,(R (R Z6170 u18 18) u82 82),Z1990,Z1990⟩,⟨(R u127 Z3056 127),(R (R (R Z7289 u18 18) u82 82) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z953 84),(R Z5054 u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z6214 u18 18) u82 82) u108 108),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3096,Z7660,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z225 65),(R Z4340 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5463 u87 87) u96 96),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6634 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4704,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u86 Z1546 86),(R (R Z5712 u36 36) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2658,(R (R Z6914 u18 18) u82 82),Z2658,Z2658⟩,Z3498⟩,⟨⟨Z671,(R (R Z4901 u72 72) u120 120),Z671,Z671⟩,⟨(R Z1865 u108 108),Z5950,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2940 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z5125,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2172 106),Z6312,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3137 63),Z7717,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4462,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1388,(R Z5487 u87 87),Z1388,Z1388⟩,⟨(R u49 Z2518 49),Z6702,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z531 15),(R Z4749 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5750 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),(R Z7028 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3557⟩,⟨⟨(R Z722 u110 110),(R (R Z4957 u38 38) u87 87),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1907,Z6022,Z1907,Z1907⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7242 u18 18) u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1141,(R Z5156 u36 36),Z1141,Z1141⟩,⟨Z2229,Z6472,Z2229,Z2229⟩,⟨Z3188,(R Z7826 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z366,(R (R Z4517 u38 38) u96 96),Z366,Z366⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5605 u96 96) u120 120),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2540 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3351⟩,⟨⟨Z580,(R (R Z4807 u72 72) u87 87),Z580,Z580⟩,⟨(R u106 Z1756 106),(R Z5777 u36 36),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7052 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3617⟩,⟨⟨(R u79 Z752 79),(R Z4992 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1963,Z6132,Z1963,Z1963⟩,⟨Z3018,(R (R Z7272 u18 18) u82 82),Z3018,Z3018⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4170,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1271 90),(R (R Z5432 u87 87) u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2316 u47 47),Z6564,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3227 u110 110)⟩,⟨⟨(R u65 Z449 65),(R Z4572 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,(R Z5655 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R (R Z6874 u108 108) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3412⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4859 u36 36) u38 38) u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1811,(R Z5809 u38 38),Z1811,Z1811⟩,⟨Z2860,(R (R Z7190 u18 18) u82 82),Z2860,Z2860⟩,Z3663⟩,⟨⟨(R u79 Z785 79),(R Z5019 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2006,(R (R Z6182 u18 18) u82 82),Z2006,Z2006⟩,⟨(R u127 Z3063 127),Z7346,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5091 u87 87) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2105 u42 42),(R (R Z6222 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3112,(R Z7669 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4359 u87 87) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,(R (R Z5468 u36 36) u87 87),Z1349,Z1349⟩,⟨(R u48 Z2465 48),(R Z6656 u108 108),(R u48 Z2465 48),(R u48 Z2465 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u106 Z500 106),(R Z4724 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5717 u38 38) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),Z6971,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3506⟩,⟨⟨Z689,Z4909,Z689,Z689⟩,⟨(R Z1869 u108 108),(R (R Z5964 u18 18) u82 82),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2952 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u87 87),Z5136,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6336 u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3153 127),(R Z7726 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4472 u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1393,(R (R Z5500 u87 87) u120 120),Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u79 Z545 79),(R (R Z4757 u72 72) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1712,(R (R Z5755 u36 36) u38 38),Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3575⟩,⟨⟨(R u15 Z735 15),(R Z4964 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,(R (R Z6036 u18 18) u82 82),Z1918,Z1918⟩,⟨(R u106 Z2997 106),(R (R Z7246 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R Z5162 u38 38) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2238 u108 108),Z6482,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,Z7832,Z3197,Z3197⟩⟩,⟨⟨(R Z378 u24 24),(R Z4522 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1447,(R (R Z5614 u36 36) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3357⟩,⟨⟨Z588,(R (R Z4827 u72 72) u96 96),Z588,Z588⟩,⟨(R Z1786 u36 36),(R Z5782 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2797 86),Z7121,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3632⟩,⟨⟨(R u79 Z757 79),(R (R Z5002 u36 36) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1972 u110 110),Z6146,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 Z3030 63),(R (R Z7276 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4182,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1317 90),(R (R Z5444 u36 36) u87 87),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2338,(R Z6582 u108 108),Z2338,Z2338⟩,(R u63 Z3234 63)⟩,⟨⟨Z459,(R Z4583 u36 36),Z459,Z459⟩,⟨Z1500,(R (R Z5669 u36 36) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6894,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3420⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1815,(R Z5816 u38 38),Z1815,Z1815⟩,⟨(R Z2881 u24 24),(R (R (R Z7197 u18 18) u82 82) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5024 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,(R (R Z6190 u18 18) u82 82),Z2025,Z2025⟩,⟨Z3079,(R Z7389 u108 108),Z3079,Z3079⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27308 ok27308)
