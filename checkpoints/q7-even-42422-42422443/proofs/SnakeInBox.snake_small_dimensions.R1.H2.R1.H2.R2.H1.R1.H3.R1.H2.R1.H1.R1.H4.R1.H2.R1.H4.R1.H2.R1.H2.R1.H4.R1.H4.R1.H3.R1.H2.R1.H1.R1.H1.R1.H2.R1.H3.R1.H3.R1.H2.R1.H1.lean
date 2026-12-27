import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s32245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7453313358275015016484) (lf 57349)) (node (lf 4362346521) (lf 783705508053106704) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 1008919572671742004) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1062960575552520266) (lf 1990891) (lf 1990891))) (node (node (lf 9740061023700435124228) (lf 3408225) (lf 882806686598234160) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 95665028186136) (lf 11342766217) (lf 11342766217)) (node (lf 7315480645) (lf 9298167939321234718810) (lf 7315480645) (lf 7315480645)) (node (lf 7584210991) (lf 6789203534629336137736) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429036952849055752) (lf 116561319460888) (lf 7453367412465659838520) (lf 82209907429036952849055752)) (node (lf 64325255864371) (lf 8265096193911231774748) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211795902611) (lf 909832138022010900) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315739) (lf 801717705660317708) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 10537361547) (lf 10537361547)) (node (lf 106115288719529) (lf 12885884992) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 134148203995184) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248821441) (lf 9002812830075578630164) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3473729) (lf 9002902910864219226148) (lf 1204363)) (node (lf 1351843) (lf 7896134284241535614992) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 8265105217603160948794) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 129749620613212) (lf 1876133) (lf 1876133))) (node (node (lf 5033517067) (lf 3539313) (lf 1062957271447273520) (lf 5033517067)) (node (lf 837765199679471754) (lf 927847081589604376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285802479628) (lf 1004413776705437704) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7986896947) (lf 846751502910849032) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 11275624488) (lf 8707809059874974351416) (lf 10134659219)) (node (lf 64324987297813) (lf 123156577386536) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 860288694903832612) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245805) (lf 8707709956493916209164) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127537679366701088780) (lf 123156241973344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399648939) (lf 14362280022) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 105015709237304) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 7453367392674450538516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 91265639514150) (lf 4630814725)) (node (lf 56628540203047) (lf 79172891181072) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 105561170247744) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 666607514862911496) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 3506557) (lf 134148203970608) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 1008923970718318616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191291231262545068174) (lf 105012756086796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 7674512144379207122956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371656237074) (lf 1597552) (lf 8707800054874742849596) (lf 83418980840616371656237074)) (node (lf 100617327796375) (lf 116559910174766) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1098968476817285156) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007727) (lf 1098955282677727244) (lf 1007727) (lf 1007727))) (node (node (lf 846763051944411276) (lf 963849490866044944) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311931) (lf 1008901980485484590) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 936856487451033668) (lf 778331) (lf 778331)) (node (lf 3473693) (lf 1098959680724238356) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 936842186350526506) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 12214255640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 1008919574282502222) (lf 6107553867) (lf 6107553867)) (node (lf 15772246187) (lf 9002749773083725561864) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 8707746006181656166450) (lf 11745222795)) (node (lf 32439284441139) (lf 10469900316) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 76972190040076) (lf 14027448465) (lf 14027448465)) (node (lf 7986667575) (lf 765688905688498188) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 8707809066472044118084) (lf 12282159251)) (node (lf 31339772715033) (lf 116560447045686) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553853078) (lf 105015708942384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958111) (lf 9002776801278559600660) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 1135012671898730652) (lf 1008901981559586862) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 1004413780866187334) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 891802890870849572) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 9002839860469435924516) (lf 155655)) (node (lf 6510092321) (lf 954842291477315600) (lf 6510092321) (lf 6510092321)) (node (lf 141300197728441) (lf 123152819290164) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 945870277333106768) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454791) (lf 3514795) (lf 945857082320945200) (lf 92918464454791)) (node (lf 12416524425) (lf 102258474123288) (lf 12416524425) (lf 12416524425)) (node (lf 7315480589) (lf 129755190755423) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 6936804508817045258248) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697043081) (lf 123156241842200) (lf 8707746009480191049784) (lf 114908697043081)) (node (lf 29140480991253) (lf 8265123215508996046876) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953375891) (lf 945860935041040404) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 7231952416195958210572) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1008922877850550356) (lf 14698111123) (lf 14698111123)) (node (lf 12416630952) (lf 123159127523406) (lf 12416630952) (lf 12416630952)) (node (lf 104576584825608357357961242) (lf 909832140035276850) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 7674674278363839266836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3178821) (lf 8707800041680603316260) (lf 1597587)) (node (lf 1351717) (lf 7896161305839299887120) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 927847083871420480) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 1099008064269221996) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3309941) (lf 1098987168514752560) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 105560632983576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465414) (lf 74773166784520) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846332147) (lf 882780299929878536) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 12215148598) (lf 9003074058645175894072) (lf 12013723795)) (node (lf 65424767508531) (lf 819747494782468136) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852499029) (lf 891817740586237988) (lf 7852499029) (lf 7852499029)) (node (lf 141304224719037) (lf 882782498953134092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 14630715482) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321749) (lf 882810542942093372) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 8707745989688981749780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 9002812839971183280166) (lf 13221568645)) (node (lf 100617059377319) (lf 864776894657298456) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027382981) (lf 954876378217087054) (lf 14027382981) (lf 14027382981)) (node (lf 15436906664) (lf 7231790284410349322248) (lf 15436906664) (lf 15436906664))) (node (node (lf 85771370446980) (lf 3408255) (lf 7674674294856513683506) (lf 85771370446980)) (node (lf 35737416622121) (lf 123153356161048) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 846753702135431180) (lf 1712209) (lf 1712209)) (node (lf 112434676543674628493180980) (lf 6789140486433576091660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108525670547) (lf 107214061633582) (lf 1098981670956793916) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 11677925422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 122606687322150) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 909407) (lf 6789140490831622602772) (lf 909407) (lf 909407))) (node (node (lf 778273) (lf 85771570872336) (lf 778273) (lf 778273)) (node (lf 35738221977629) (lf 7822284274044454305838) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 3408159) (lf 6936723459416915230756) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 9002812842170206535722) (lf 13355835527)) (node (lf 22542605918217) (lf 14227767320) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 963886876006727764) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389533805) (lf 7231871349203642138632) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 1335320) (lf 9002920932959310135346) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 1008892084880834588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1098983321835044876) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 846753699786522636) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 102265521111098) (lf 9003074065242245660740) (lf 14429905047)) (node (lf 35737953542169) (lf 105565599039546) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167513) (lf 107758515421232) (lf 5839167513) (lf 5839167513)) (node (lf 8658067577) (lf 882786895388868628) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 117657408552976) (lf 1826971) (lf 1826971)) (node (lf 532543) (lf 837769590141796404) (lf 532543) (lf 532543)) (node (lf 942187) (lf 108858027245638) (lf 942187) (lf 942187)) (node (lf 3326251) (lf 1098968476816900132) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 846766896073637924) (lf 1138821)) (node (lf 12953329809) (lf 819734305072136208) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231151776) (lf 8265069186607118663734) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693637) (lf 1062972121565462608) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731907717) (lf 3342691) (lf 882808885621522480) (lf 9731907717)) (node (lf 58827831894059) (lf 117653515960344) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628113) (lf 860277697908342792) (lf 7315628113) (lf 7315628113)) (node (lf 62129722499121) (lf 828737104401334280) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936828446616682632) (lf 13087211544) (lf 8707755016679445807160) (lf 936828446616682632)) (node (lf 33538930286613) (lf 95668786282536) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 122605479362580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366077) (lf 7748461250260765179916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624059232307) (lf 119860995244116) (lf 67624059232307) (lf 67624059232307)) (node (lf 1126021967331868874) (lf 1062954527366152242) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3318163) (lf 9002839851673342902292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1098968476817260580) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 8043744265628499492880) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504854511682) (lf 954868681635692608) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3449251) (lf 1098989367538040880) (lf 13624369291)) (node (lf 25841409253391) (lf 981897974504865816) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 1098953083654496264) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 8707800026287440527368) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 13825761358) (lf 882808887232200764) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 7896161319033439420456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433429) (lf 936838888822538276) (lf 7852433429) (lf 7852433429)) (node (lf 9445872513900345131196) (lf 7674755338759085572108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 702640708586242064) (lf 88521223348365) (lf 88521223348365)) (node (lf 7010609527555859234970) (lf 138553498501216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 103360469106748) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326229) (lf 8707773011286746021908) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 7231970444888118886438) (lf 11074183301)) (node (lf 127005875314855) (lf 11274616856) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027382921) (lf 8265105228598277226574) (lf 14027382921) (lf 14027382921)) (node (lf 16040960235) (lf 738665108900970504) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3539327) (lf 7231970451485188653106) (lf 1140973575)) (node (lf 62126769446959) (lf 10469408796) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 891789698409218060) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135041812513980628) (lf 7674584201973245181964) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558702747794) (lf 123158389325876) (lf 7674755369545411149892) (lf 116558702747794)) (node (lf 1515577) (lf 13825065012) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 882798991828877354) (lf 5839151175) (lf 5839151175)) (node (lf 2105583) (lf 7674584206371291693076) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 7822122127965194256400) (lf 188431) (lf 188431)) (node (lf 11658900736126696767540) (lf 927837188803641390) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510321745) (lf 122608700588100) (lf 6510321745) (lf 6510321745)) (node (lf 3178789) (lf 8707610890496253411364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 846774590507466800) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 917528) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053955576127045770) (lf 8265123247394833252438) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906717924) (lf 801715503818473480) (lf 15906717924) (lf 15906717924))) (node (node (lf 44531361898505) (lf 13086654488) (lf 1062947375842820146) (lf 44531361898505)) (node (lf 837769598262853778) (lf 8265006121918684200988) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 63228026183699) (lf 105013292957716) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710259515448) (lf 76971988353036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3825410069) (lf 105564055928896) (lf 1062960569982353482) (lf 3825410069)) (node (lf 66524279119897) (lf 12483231802) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967253) (lf 114362027737136) (lf 8120967253) (lf 8120967253)) (node (lf 8658034801) (lf 1098959680723877908) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 9664659472) (lf 1826959) (lf 1826959)) (node (lf 1581247) (lf 100063611633716) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 936859779543466058) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 7305712384087305895972) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7674728330355460833316) (lf 1138823)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1008906380142968886) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 122609640112210) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3441009) (lf 891820483057057840) (lf 1138699)) (node (lf 102816082649227) (lf 864791188308672536) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241689613) (lf 882810539452432392) (lf 6241689613) (lf 6241689613)) (node (lf 13577380161132323012656) (lf 7305757404690416893960) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1204243) (lf 963877533110681628) (lf 936849883737489464) (lf 1204243)) (node (lf 64325255864341) (lf 105564391079976) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433491) (lf 1098959680724262932) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658419772) (lf 7231970430594467725324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237020685) (lf 1008926174237950042) (lf 51129237020685) (lf 51129237020685)) (node (lf 67623924883483) (lf 138552693194836) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956382669815962) (lf 882806688410271800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 7674692292762348781588) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 846767993437683750) (lf 2483134469)) (node (lf 125355399856260) (lf 9298122862643030704144) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 963875880890449984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892519) (lf 630578720796672008) (lf 1892519) (lf 1892519))) (node (node (lf 15944059559947) (lf 3219847) (lf 1098992666072973360) (lf 15944059559947)) (node (lf 131403384971431) (lf 963886874261880856) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 738667311078342668) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 666609713886167052) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 14631067738) (lf 909830484996472892) (lf 46731190542357)) (node (lf 135802102669491) (lf 11677368366) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 122606553104420) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609204256956) (lf 936825694481678348) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 6936696433977169445004) (lf 819734300642705424) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227823600260169882) (lf 819750793317351470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 1004411581708681284) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 9002947938064399990804) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3162451) (lf 9002893904764476096550) (lf 1105927)) (node (lf 6715398561535624495238) (lf 954855485616750616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613961) (lf 8265123242996786741326) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 7231862342004387381256) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 89619861766160) (lf 9002857882564526833714) (lf 9731956875)) (node (lf 62125695639569) (lf 116558702215196) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510223377) (lf 936825694683004940) (lf 6510223377) (lf 6510223377)) (node (lf 1135041812513980628) (lf 6936723446222775697420) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 936856480807256132) (lf 1237015)) (node (lf 66524279136309) (lf 917556) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164759) (lf 105014769713194) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056431) (lf 6936723450620822208532) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 756683909751963664) (lf 1319067) (lf 1319067)) (node (lf 139100906021021) (lf 963865985285799982) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668512) (lf 1098986074036666436) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309861) (lf 801730896981262372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293829) (lf 3277149) (lf 97862709297200) (lf 22541129293829)) (node (lf 101716168335525) (lf 819750793317302296) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241787979) (lf 1008923972329013334) (lf 6241787979) (lf 6241787979)) (node (lf 1957999) (lf 936823494652854280) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 107214866432024) (lf 7674692312553558081592) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 8043708243428550230044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 882810540257738772) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599027) (lf 6936777489418304241676) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1008919577168183374) (lf 1098993765584699474) (lf 3959660571)) (node (lf 66524279021593) (lf 117660629778496) (lf 66524279021593) (lf 66524279021593)) (node (lf 1549304248956272724) (lf 6376095792) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8657969217) (lf 7305712375291212873748) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 7822203192758487072784) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 954868679756480564) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 9002812838871671652388) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 7674674287159932289060) (lf 155653)) (node (lf 6509830169) (lf 9297942718657935556624) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268288176160) (lf 963886874261880884) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 1062960569982378058) (lf 1925315) (lf 1925315))) (node (node (lf 9740061028098481635332) (lf 3440993) (lf 891813885987192880) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 95665565057048) (lf 101716168319113) (lf 101716168319113)) (node (lf 5033730061) (lf 123153356292192) (lf 5033730061) (lf 5033730061)) (node (lf 7449731119) (lf 7231925392399170682888) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 117658683621400) (lf 7674728341350577111096) (lf 79724190736521)) (node (lf 33538661834789) (lf 954848890426392604) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361361107) (lf 909808494965243924) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315707) (lf 8707664920497642422284) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 963886881576763476) (lf 12550643867) (lf 12550643867)) (node (lf 105565532897448) (lf 138551351017536) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626206978075) (lf 860290894866645042) (lf 67626206978075) (lf 67626206978075)) (node (lf 141304157438144) (lf 6936804515414115024916) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1335435) (lf 3506497) (lf 909817290856939556) (lf 1335435)) (node (lf 1368227) (lf 8043708236831480463376) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 7896134310629814681664) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 129757338239068) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3178869) (lf 1098986069003108400) (lf 9597722763)) (node (lf 1053944579064422562) (lf 954868679756480536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285802430476) (lf 936823495659749384) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8255332403) (lf 8707709954294892953608) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 92369916395560) (lf 9002956965054864048184) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 11275206696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 860290893927120932) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245757) (lf 9002857861673805905932) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 123156242038880) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 138552827412566) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 1062954527768805432) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 7674728321559367811092) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 1062940778772693030) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 10469212184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430036103) (lf 7896161339924160348238) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 6567707497755597504520) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 3539325) (lf 1099008059235991600) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 117655261069336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125297806) (lf 860285394758287372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676557187077582389332) (lf 9002677717688710758412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840614172431630340) (lf 1335416) (lf 9002947960054632546364) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 119858445107246) (lf 135801968418983) (lf 135801968418983)) (node (lf 134154714497220) (lf 860288695038050342) (lf 134154714497220) (lf 134154714497220)) (node (lf 1007711) (lf 9003074034455920082956) (lf 1007711) (lf 1007711))) (node (node (lf 846764701413179532) (lf 1008885487810838544) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 33539064504349) (lf 1135002771930906670) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 936856481008582724) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 9003074038853966594068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 1098971775351783466) (lf 10134560903)) (node (lf 1384489) (lf 12482723864) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 113257751642190) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 747672308155727880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 89619862257680) (lf 9002893911361545863218) (lf 13892706443)) (node (lf 32439284424723) (lf 10469965852) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085573265) (lf 122604942491660) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880279) (lf 7674611223571009454092) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 1008908582051905594) (lf 9002956971651933814852) (lf 14429642899)) (node (lf 66524279136297) (lf 123157516910646) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 105015977410608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958079) (lf 801722100888240148) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 105562780467216) (lf 1269911) (lf 1269911)) (node (lf 138551150198940) (lf 1008901982096457774) (lf 138551150198940) (lf 138551150198940)) (node (lf 827427) (lf 936857580520210502) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 936838887815643172) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 7231970443788607258660) (lf 155659)) (node (lf 10805813393) (lf 1008885487811067920) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 7822284278442500816950) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 114355585384528) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907719) (lf 3539297) (lf 101161244229680) (lf 9731907719)) (node (lf 828755251310133384) (lf 105557411659800) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241787973) (lf 630578720997998600) (lf 6241787973) (lf 6241787973)) (node (lf 16040911023) (lf 7231952413996934955016) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817677) (lf 123158389325848) (lf 9002893914660080746552) (lf 114909770817677)) (node (lf 64324987412517) (lf 9298140883638609985564) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056162730178) (lf 945837291984273428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072701) (lf 7305739392490930634764) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 116561319755860) (lf 12550627467) (lf 12550627467)) (node (lf 105565532897448) (lf 13825343566) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357895706) (lf 936846585403932722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 7748461254658811691028) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 9002947946860493013028) (lf 7158066364012550996100)) (node (lf 10773132748219717271556) (lf 8265096187314162008080) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14295801989) (lf 927847084408291392) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 1099008059235991647) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3252619) (lf 936859778536783920) (lf 11476787339)) (node (lf 1433647) (lf 105561169854488) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 122604674056200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 8707745983091911983112) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 12483584058) (lf 7453367414664683094076) (lf 14161207443)) (node (lf 30239992635415) (lf 7084369471799921393704) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820693) (lf 891802892548751396) (lf 6241820693) (lf 6241820693)) (node (lf 141304224653501) (lf 8707745985290935238668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86322065875085) (lf 10939727984) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 882808887433527356) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195157) (lf 9002893894868871446548) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 7674674288259443916838) (lf 10000375941)) (node (lf 96218610196615) (lf 1008892084880637976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630405) (lf 954876378753957966) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798148) (lf 3441023) (lf 828760194145517618) (lf 85771571798148)) (node (lf 26941189333009) (lf 8053981208) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510223439) (lf 882810539720867852) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187076642734132) (lf 6936714439023520940044) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117108525670533) (lf 116559171977268) (lf 9003074060844199149628) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 138550143057966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 1098969576328912934) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 115457138689183988937637950) (lf 6936714443421567451156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 702640710196887568) (lf 221207) (lf 221207)) (node (lf 68723839311925) (lf 7896071250339426730030) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 7231871364596804927524) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 9002857878166480322602) (lf 11208417415)) (node (lf 31339370061863) (lf 14362001432) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314768011) (lf 8265123246295321624660) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 7674593206973476683784) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 1597464) (lf 936846585202606130) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 85769423585308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026200147) (lf 1098955282677751820) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577650871) (lf 882782497342357516) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 107214866939962) (lf 9003074066341757288518) (lf 963870385950048390)) (node (lf 66524816023605) (lf 116560715481146) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967255) (lf 122608700391472) (lf 8120967255) (lf 8120967255)) (node (lf 8658067569) (lf 936830091722620948) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 119856431841296) (lf 1237135) (lf 1237135)) (node (lf 516155) (lf 864791188308672564) (lf 516155) (lf 516155)) (node (lf 942115) (lf 122608834805830) (lf 942115) (lf 942115)) (node (lf 3359023) (lf 6789203550022498926628) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8707709969688055742500) (lf 1204357)) (node (lf 15100813457) (lf 7084387473004291375120) (lf 15100813457) (lf 15100813457)) (node (lf 1153027620231119008) (lf 954863184614424630) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693605) (lf 1098992666073096272) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342520453) (lf 3244397) (lf 936852081955274800) (lf 11342520453)) (node (lf 10994736881380318601250) (lf 123151745187864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241787917) (lf 105012487651336) (lf 6241787917) (lf 6241787917)) (node (lf 13577380161132323242064) (lf 8707691939896383438856) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 936836693155233932) (lf 138549404860440) (lf 7674755362948341383224) (lf 936836693155233932)) (node (lf 64325524332597) (lf 11274715176) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 1062954525352886292) (lf 1744981) (lf 1744981)) (node (lf 68727329235005) (lf 828739303424589836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 117658683834454) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 1098983324385181746) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326211) (lf 7231970434992514236436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 9003074047650059616292) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 8265105194513416765456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027664488512300269574) (lf 954868682172563520) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1958119) (lf 6936606350433440595976) (lf 1958119) (lf 1958119))) (node (node (lf 13624500363) (lf 3506553) (lf 945870276460675120) (lf 13624500363)) (node (lf 61026049810471) (lf 1008919572671741976) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 860268902083624972) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 1062924286098636808) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 8707746011679214305340) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 8265096200508301541416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 945860936114782244) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153060609606975676) (lf 909804096717406220) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638229) (lf 9663873040) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 983152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 1098983325056270396) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 9002920916466635718676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 9002857875967457067046) (lf 13221666949)) (node (lf 100617059360903) (lf 92362466721816) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630345) (lf 963883577471844430) (lf 1630345) (lf 1630345)) (node (lf 16846266603) (lf 6567779555349635563528) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 7453331380370105925682) (lf 3154255887)) (node (lf 62125695688721) (lf 102265050841116) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412305) (lf 909832137485139980) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554908754148) (lf 738667310877016076) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 116558232961156) (lf 10939662388) (lf 909834883042984004) (lf 116558232961156)) (node (lf 35737953558581) (lf 14227767348) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 891806191083634730) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105567) (lf 738671708923527188) (lf 2105567) (lf 2105567))) (node (node (lf 778263) (lf 7895909104260166680592) (lf 778263) (lf 778263)) (node (lf 11658900734477227950108) (lf 9298086850338686091310) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106390194929471084095471648) (lf 1062957277017636932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195173) (lf 6936741473815424745508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3490139) (lf 882803388063301680) (lf 1122313)) (node (lf 26940786647049) (lf 983064) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173196812426) (lf 981902374027870294) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16913375466) (lf 828737101985349640) (lf 16913375466) (lf 16913375466))) (node (node (lf 26939175837705) (lf 100066497314840) (lf 1098976173398655026) (lf 26939175837705)) (node (lf 1089973376620322978) (lf 864776897878818844) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020456222141603906) (lf 860285395295158292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 1062926485121531916) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410057) (lf 105564055994432) (lf 1062963868517236816) (lf 3825410057)) (node (lf 35737953443865) (lf 138550948364346) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510256153) (lf 114355585286192) (lf 6510256153) (lf 6510256153)) (node (lf 8658034785) (lf 6789203541226405904404) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 138548129792016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 954865381221548084) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1004417079669555274) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 7674647265562168016932) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 882795693092667428) (lf 1204359)) (node (lf 319523) (lf 864770300809052176) (lf 319523) (lf 319523)) (node (lf 680003) (lf 100063612108854) (lf 680003) (lf 680003)) (node (lf 1941733) (lf 1062964968028889170) (lf 1941733) (lf 1941733))) (node (node (lf 2885787659) (lf 3457393) (lf 909834881834975280) (lf 2885787659)) (node (lf 129205167055019) (lf 1008906378532012056) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315431437) (lf 882780300131205128) (lf 7315431437) (lf 7315431437)) (node (lf 1990771) (lf 7453331357280361742344) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 1008895937198424092) (lf 8707800052675719594040) (lf 3422724115)) (node (lf 33538661720085) (lf 113260972589096) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933397) (lf 860280998322323492) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792889672658288700) (lf 7453331359479384997900) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 1008926176385433690) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 119861129461846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 936853738202202168) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 846758099980615700) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 882796790993518630) (lf 4630618117)) (node (lf 1368103) (lf 8265123208911926280208) (lf 1368103) (lf 1368103)) (node (lf 14430101703) (lf 963875881427320896) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 8707493781512778776584) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946296333) (lf 3375485) (lf 1062964968028782640) (lf 1946296333)) (node (lf 131403384971407) (lf 1008922871206674456) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 747674510333100044) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 6789068428839538032652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 15033720928) (lf 8707773033276978577468) (lf 46732801155093)) (node (lf 101717107859607) (lf 100067235512366) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1062954526426628132) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056891) (lf 8707800028486463782924) (lf 1056891) (lf 1056891))) (node (node (lf 720662262378037388) (lf 864770297587499024) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1548349) (lf 837765192095268910) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983196) (lf 909834889686761540) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3375389) (lf 945837291782946836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 8707800042780114944038) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 92367030124568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712265) (lf 981897975981359182) (lf 1712265) (lf 1712265)) (node (lf 16040943787) (lf 7674584199774221926408) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 7305793456577180106802) (lf 9731956871)) (node (lf 62126769446929) (lf 117658213859356) (lf 62126769446929) (lf 62126769446929)) (node (lf 7583965201) (lf 1004417075508805644) (lf 7583965201) (lf 7583965201)) (node (lf 138554908639444) (lf 7231871351402665394188) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 3691192343) (lf 100066497790006) (lf 8707800059272789360708) (lf 3691192343)) (node (lf 35737953558569) (lf 983092) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 1062942977796333610) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056383) (lf 7231871355800711905300) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 95667175669776) (lf 1319063) (lf 1319063)) (node (lf 139101174472861) (lf 963865985822670894) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564843680) (lf 1098986069003329604) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326245) (lf 828752495148138532) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666230281) (lf 3342685) (lf 1062947375842476080) (lf 22541666230281)) (node (lf 11342766245) (lf 864786790262095896) (lf 11342766245) (lf 11342766245)) (node (lf 7315529803) (lf 9298167937122211463254) (lf 7315529803) (lf 7315529803)) (node (lf 7584211051) (lf 74772965097480) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907356971112272592904) (lf 105564055535640) (lf 846777891189915704) (lf 82209907356971112272592904)) (node (lf 33538930286643) (lf 8265069172313467502620) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 882786897200971796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599019) (lf 7231925394598193938444) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 1008919579315667022) (lf 9003074072938827055186) (lf 6107144219)) (node (lf 94298575369917379513745432) (lf 119859653066816) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1549291054145634328) (lf 14966030384) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8657838145) (lf 7674647256766074994708) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 7895990169053459496976) (lf 4362346525) (lf 4362346525)) (node (lf 35738222010417) (lf 105560632983604) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 111063492952138) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 6936804524210208047140) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 828752497564123172) (lf 286725)) (node (lf 4362346513) (lf 819734300642934800) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268019740704) (lf 116555749425204) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925283) (lf 1062972121162809418) (lf 1925283) (lf 1925283))) (node (node (lf 9740061028098951421958) (lf 3473761) (lf 909828284765110320) (lf 9740061028098951421958)) (node (lf 12416524453) (lf 1135002771930857496) (lf 12416524453) (lf 12416524453)) (node (lf 7315628107) (lf 105014367084580) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 8707664918298619166728) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059469) (lf 117660831105048) (lf 7748515317645549535288) (lf 114908697059469)) (node (lf 33538661834773) (lf 8043744272225569259548) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410819158163) (lf 1004413777510744084) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846250203) (lf 9002812825677532119052) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 981901280086278228) (lf 14698127515) (lf 14698127515)) (node (lf 105565532897448) (lf 116562057658446) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357961290) (lf 882810542271004722) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 7231952420594004721684) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3522881) (lf 8707773020082839044132) (lf 1597579)) (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 8043708263219759530048) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 134153237332060) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 3195253) (lf 936857579513495600) (lf 10403029131)) (node (lf 1053937981793255562) (lf 963875879145439256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 945830694914506760) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 9002857859474782650376) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 11678277678) (lf 1062950674377703480) (lf 12013707411)) (node (lf 1499191) (lf 11275272232) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 882810541331480612) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067180221) (lf 7453367388276404027404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280076) (lf 123158389522528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 123159932829786) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 1062950674377728056) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 7748515297854340235284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 1098969576328527910) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 85765396856856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 8043735292514105196622) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892521) (lf 6789068426640514777096) (lf 1892521) (lf 1892521))) (node (node (lf 79174300680324) (lf 3359103) (lf 6936804531906789441586) (lf 79174300680324)) (node (lf 1071961176664227982) (lf 117655797940248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125265038) (lf 860288693293219852) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434676557187077582258228) (lf 738667307924226060) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840616371454885892) (lf 1597560) (lf 9002956967253887303740) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112082825364) (lf 882796792805621798) (lf 117112082825364) (lf 117112082825364)) (node (lf 974959) (lf 738671705970737172) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 79172353589264) (lf 270363) (lf 270363)) (node (lf 68723570860085) (lf 819750797746552878) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 1004417079266902084) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 747687701318516772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 6936777505910978658346) (lf 11208302727)) (node (lf 26940786663461) (lf 12885426200) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8043744303011894837332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 6789149491433807593480) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 89619862323216) (lf 9002902918560800620594) (lf 11745222791)) (node (lf 63225878470707) (lf 138548935098396) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101206673) (lf 1062926485121916940) (lf 15101206673) (lf 15101206673)) (node (lf 16577880247) (lf 801717702841729036) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1008913531397734458) (lf 1062957271447470148) (lf 12282159239)) (node (lf 66524279136281) (lf 12214730806) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510272597) (lf 103360468844592) (lf 6510272597) (lf 6510272597)) (node (lf 1827007) (lf 828743699055116308) (lf 1827007) (lf 1827007))) (node (node (lf 1269903) (lf 113259361976336) (lf 1269903) (lf 1269903)) (node (lf 138551351550108) (lf 95665565597742) (lf 138551351550108) (lf 138551351550108)) (node (lf 876647) (lf 945864779774967878) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 90166127886372) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 7453331372673524531236) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 79172353818640) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 122609505894480) (lf 1876069) (lf 1876069))) (node (node (lf 11342520455) (lf 3162467) (lf 1062950674377408560) (lf 11342520455)) (node (lf 1400875) (lf 113254932578328) (lf 1400875) (lf 1400875)) (node (lf 7315529797) (lf 860268901815189512) (lf 7315529797) (lf 7315529797)) (node (lf 16040714415) (lf 7453313342881852227592) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 10939662360) (lf 7674737348549831868472) (lf 720655664502898824)) (node (lf 64324987412501) (lf 1008892085954936860) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 105013293318164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926889558077) (lf 7453313345080875483148) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111115) (lf 1135023667417153620) (lf 14698111115) (lf 14698111115)) (node (lf 12886417576) (lf 13825409102) (lf 12886417576) (lf 12886417576)) (node (lf 138003407855819) (lf 105015306584114) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 828743701471100948) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3260741) (lf 9002956954059747770404) (lf 1089541)) (node (lf 10773348927599102173218) (lf 954842293356625936) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1026937276495052932) (lf 7896161332227578953792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3375481) (lf 111056849027120) (lf 13624270987)) (node (lf 26941189349415) (lf 954876376337989656) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1062924286098661384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 9002893888271801679880) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 12886237248) (lf 7674728343549600366652) (lf 12013756563)) (node (lf 65424633258023) (lf 819747499211669544) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852433477) (lf 909832139095752740) (lf 7852433477) (lf 7852433477)) (node (lf 139104664527037) (lf 9002893890470824935436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 138549404860536) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260109995) (lf 15033303136) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 945859282216828988) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 9002902902068126203924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 828753597075750950) (lf 11074117765)) (node (lf 127005338443943) (lf 85769423388696) (lf 127005338443943) (lf 127005338443943)) (node (lf 13356277897) (lf 9298113889528636407886) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 9002677715489687502856) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3473791) (lf 8707691962986127622194) (lf 1171471)) (node (lf 62125695688745) (lf 92369446043676) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583965263) (lf 882782499154460684) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 7231862344203410636812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85771907383428) (lf 116561319460916) (lf 7674737355146901635140) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 12482723892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134154714382484) (lf 860285396771553322) (lf 134154714382484) (lf 134154714382484)) (node (lf 2105595) (lf 7231862348601457147924) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 6862891436130552741904) (lf 221199) (lf 221199)) (node (lf 68723839311901) (lf 8265006131814288850990) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 107764958068804) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 7674593222366639472676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 7674728333653995716650) (lf 13355901063)) (node (lf 26940786663433) (lf 14630469656) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212802) (lf 1008922872280514644) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 747672311108517896) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175854093) (lf 107214061027352) (lf 9002947954557074407474) (lf 26939175854093)) (node (lf 102816619585683) (lf 837755300114546716) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033483997203) (lf 860277698713649172) (lf 50033483997203) (lf 50033483997203)) (node (lf 1112522164304265398) (lf 909804095509233676) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 936859779342139466) (lf 31337759285257)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510272537) (lf 108858027065392) (lf 6510272537) (lf 6510272537)) (node (lf 8658067553) (lf 81370034864148) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 123154966773776) (lf 1564823) (lf 1564823)) (node (lf 516151) (lf 954863182198259764) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1062958370959122502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 6936777502612443775012) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 9002857874867945439268) (lf 1335429)) (node (lf 15101075617) (lf 7822284257551779889168) (lf 15101075617) (lf 15101075617)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 115461539463250) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342585993) (lf 3285391) (lf 103360267518000) (lf 11342585993)) (node (lf 10994736874783047434250) (lf 7516618776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315529741) (lf 860285394489851912) (lf 7315529741) (lf 7315529741)) (node (lf 13577380161132323242032) (lf 9002839845076273135624) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 936836693155233928) (lf 10940022812) (lf 909828285973217336) (lf 936836693155233928)) (node (lf 31339638464533) (lf 100066832859176) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820755) (lf 1062930883168428052) (lf 6241820755) (lf 6241820755)) (node (lf 68726792364093) (lf 8707691942095406694412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537319477269) (lf 117658683899990) (lf 33537319477269) (lf 33537319477269)) (node (lf 67623924949035) (lf 14227996756) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967331868826) (lf 1098976173398679602) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3350935) (lf 7305757411287486660628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 801731996492890150) (lf 4630585349)) (node (lf 125355601207458) (lf 963849492611383312) (lf 125355601207458) (lf 125355601207458)) (node (lf 12027736546106338197510) (lf 8043744292016778559552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023655) (lf 7231754255613330292744) (lf 2023655) (lf 2023655))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 114355383959600) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 113257214492696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 666609717040283660) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 1098953083654471688) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 14362632278) (lf 9002893916859104002108) (lf 1220629)) (node (lf 101717107957927) (lf 8265123222106065813544) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 945846088077295652) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606910140) (lf 8707773006888699510796) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103914654638221) (lf 783705503086870544) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 16912449648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 891820491177246788) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 936830092528189460) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 7674728331454972461094) (lf 13221798021)) (node (lf 127005875364007) (lf 819747494782369816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712325) (lf 963883578008715342) (lf 1712325) (lf 1712325)) (node (lf 15906726091) (lf 6789140484234552836104) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 10939924496) (lf 7674692309255023198258) (lf 5301739535)) (node (lf 35737416572945) (lf 105563585773596) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434513) (lf 909804096918732812) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554908754132) (lf 8707601870102859120652) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 954848892909928580) (lf 138551552344116) (lf 8707773037675025088580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 14630469684) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 936842187357421610) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105535) (lf 8707601874500905631764) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 92368640737296) (lf 778255) (lf 778255)) (node (lf 106115557187741) (lf 954858786031042606) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668560) (lf 1062957271447494724) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227941) (lf 7674611236765148987428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271623) (lf 3178845) (lf 891810587452260400) (lf 13745036271623)) (node (lf 31338833158153) (lf 16912449560) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 9298140915524447191126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554371817700) (lf 846751500763267080) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 44531361882121) (lf 107214597963800) (lf 9003074055346641010738) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 864776898415689756) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102157552558725185994768402) (lf 860288693830090772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 1098955282677366796) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 954876381639639118) (lf 1098992666073071696) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 113262583201856) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120868889) (lf 122609505796144) (lf 8120868889) (lf 8120868889)) (node (lf 8658034753) (lf 6936777493816350752788) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 7084333429808762830864) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 102262098051124) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 945866985240674378) (lf 1876163) (lf 1876163)) (node (lf 3195187) (lf 801730899799851044) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 8707745998485074772004) (lf 1335431)) (node (lf 352291) (lf 864770301345923088) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 864793390553235514) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 1098993770618060882) (lf 2007269) (lf 2007269))) (node (node (lf 5033271307) (lf 3482023) (lf 936856480001851440) (lf 5033271307)) (node (lf 129204361715851) (lf 100063074762776) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315628045) (lf 891787499385962504) (lf 7315628045) (lf 7315628045)) (node (lf 7852679251) (lf 7674692286165279014920) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 89620667564060) (lf 9002947957855609290808) (lf 5570207763)) (node (lf 64325524299813) (lf 116559507521576) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045651) (lf 105014366699556) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672121417788) (lf 7674692288364302270476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 119857707090010) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 936849883938816056) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293449) (lf 8707709960891962720276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 891803990382477350) (lf 2483200005)) (node (lf 30239724216359) (lf 1008885488885170192) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503843527) (lf 1008911877164236864) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 9002641686692668473352) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3391869) (lf 1098993765584617520) (lf 86321394720907)) (node (lf 131403384938639) (lf 116555749425176) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 860280996711710732) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 6936642381429482881036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 15033983072) (lf 9002920938456868274236) (lf 46732801187861)) (node (lf 135802102669479) (lf 102266258800686) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1062939679261450276) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056863) (lf 9002947933666353479692) (lf 1056863) (lf 1056863))) (node (node (lf 846764701413228692) (lf 927820693310210064) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738222026805) (lf 864786790262145070) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 9002956945263654748180) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 9003074048749571244070) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 11677319192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362498449544) (lf 981897976518230094) (lf 114362498449544) (lf 114362498449544)) (node (lf 16846250187) (lf 738665111853760520) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 7674728338052042227762) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 119857237147676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 62128917192721) (lf 945860934504169484) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 7674593209172499939340) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 100066497855542) (lf 9002947964452679057476) (lf 5838675991)) (node (lf 35737953558553) (lf 16912449588) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 1098971775352168490) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023663) (lf 9002758786880050085908) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 9664102416) (lf 1319055) (lf 1319055)) (node (lf 105565801365660) (lf 9298122879135705120814) (lf 105565801365660) (lf 105565801365660)) (node (lf 843877) (lf 909835989198389318) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 846766893926055972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 1098976173398310960) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 963865983540641816) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436432397) (lf 117655798153302) (lf 5436432397) (lf 5436432397)) (node (lf 7584211047) (lf 1062924286098276360) (lf 7584211047) (lf 7584211047))) (node (node (lf 82209907429036952849072140) (lf 113260637044760) (lf 9002857885863061717048) (lf 82209907429036952849072140)) (node (lf 31339638579237) (lf 927827292662120476) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 891817739512496148) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599003) (lf 7305712370893166362636) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 113260637323342) (lf 1099008059235991644) (lf 6107389979)) (node (lf 94300641436780481776877592) (lf 123158187999296) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1549304248956256280) (lf 129749620613168) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17249050849) (lf 801722103706828820) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830173) (lf 8043564121643404345360) (lf 6509830173) (lf 6509830173)) (node (lf 96716463925156082222497824) (lf 105561169854516) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 111057050501194) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 7231952429390097743908) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 8707691955289546227748) (lf 548869)) (node (lf 6509830161) (lf 864770297587728400) (lf 6509830161) (lf 6509830161)) (node (lf 106115557171361) (lf 1008923970718318644) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 1098989367538212938) (lf 1990851) (lf 1990851))) (node (node (lf 9740061028098951421956) (lf 3490145) (lf 936849882931986480) (lf 9740061028098951421956)) (node (lf 11342749833) (lf 100059182432280) (lf 11342749833) (lf 11342749833)) (node (lf 6241738765) (lf 107764958093380) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 9002812823478508863496) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 119859854393368) (lf 882806688208945208) (lf 88520417976457)) (node (lf 64325524299827) (lf 8265105201110486532124) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 936830092729516052) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 6936804511016068513804) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1008922875703066708) (lf 12550627475) (lf 12550627475)) (node (lf 12886417590) (lf 117661569302606) (lf 12886417590) (lf 12886417590)) (node (lf 104575551798932480008470554) (lf 882803389875388466) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3187075) (lf 7453313349478921994260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3547567) (lf 936838888621211684) (lf 1335443)) (node (lf 1466531) (lf 927820696129224720) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 8265069192104676802624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 134148203995228) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3277173) (lf 1062958370958917680) (lf 11476770955)) (node (lf 1053944578863022218) (lf 1008911876090232856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523139655) (lf 105012488011784) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 7674728314962298044424) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 1335348) (lf 1098979471933538360) (lf 14161191059)) (node (lf 31339772796967) (lf 138549740404776) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820741) (lf 882795693293994020) (lf 6241820741) (lf 6241820741)) (node (lf 141304224719085) (lf 7674728317161321299980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 14630649946) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 1098983324787834936) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522833) (lf 882786896999645204) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 6936777503711955402790) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 837755296490422296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 8265096221399022469198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876137) (lf 6936642379230459625480) (lf 1876137) (lf 1876137))) (node (node (lf 85771571798154) (lf 3383707) (lf 7231952437086679138354) (lf 85771571798154)) (node (lf 8781505959233624260750) (lf 123152819290136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 828739303625916428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434528969722038816768052) (lf 6567779557548658819084) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371656237060) (lf 16912769148) (lf 1062952873400959036) (lf 83418980840616371656237060)) (node (lf 7010591510958326464662) (lf 11677859886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134154714497172) (lf 936839988334166054) (lf 134154714497172) (lf 134154714497172)) (node (lf 974943) (lf 6567779561946705330196) (lf 974943) (lf 974943))) (node (node (lf 270351) (lf 79172890460176) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 9297996778346138517550) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 945863686705791044) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 6789149506826970382372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 7674647268860702900266) (lf 11208351879)) (node (lf 31338833174565) (lf 13825064984) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 8265105231896812109908) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 6936723444023752441864) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706439) (lf 286744) (lf 8707773027779420438578) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 864776894657495068) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123159329751184) (lf 1062972117002059788) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781975) (lf 828739301008605196) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 102265521045562) (lf 1098986069003305028) (lf 14429642887)) (node (lf 35737953542185) (lf 12214796342) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120885333) (lf 107764957872176) (lf 8120885333) (lf 8120885333)) (node (lf 9445859000902036996286) (lf 846758097833033748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 116557896908816) (lf 1564827) (lf 1564827)) (node (lf 1564735) (lf 1135002771931463726) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 108864469696582) (lf 942183) (lf 942183)) (node (lf 3195179) (lf 1062939679261065252) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7674692301558441803812) (lf 1106053)) (node (lf 15100813469) (lf 7084369458605781860368) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545760) (lf 864791192066850870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852630117) (lf 1062963868517261392) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3309923) (lf 1098979471933243440) (lf 92918464454789)) (node (lf 32438747488267) (lf 116553870114840) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436383245) (lf 666607518017028104) (lf 5436383245) (lf 5436383245)) (node (lf 1076488969238724782) (lf 7674674271766769500168) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7674566190327676371080) (lf 10939727896) (lf 891813887463702584) (lf 7674566190327676371080)) (node (lf 33538930286629) (lf 9298167905236374257692) (lf 33538930286629) (lf 33538930286629)) (node (lf 8929206032956583854226) (lf 81370236551188) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329366109) (lf 7674674273965792755724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 138552290541646) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 97862910967858) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1062939679261425700) (lf 872488965)) (node (lf 10773348921001831055364) (lf 954842293893496848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6567671468958578475016) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3424633) (lf 1062960569982206000) (lf 11476885643)) (node (lf 26941189316623) (lf 963883575726948376) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 1098983321566609416) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 936823495458422792) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 13087801408) (lf 7748515319844572790844) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 864783495485456424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704818709) (lf 1004413778584485924) (lf 5704818709) (lf 5704818709)) (node (lf 1153060609606975724) (lf 7674737324360576057356) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 103914386186381) (lf 138551552344184) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109979) (lf 15033368672) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321693) (lf 105015977672764) (lf 6510321693) (lf 6510321693)) (node (lf 3293461) (lf 909808494763917332) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 8707691956389057855526) (lf 13221601413)) (node (lf 100616656707719) (lf 85769960259608) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712327) (lf 8043744299713359953998) (lf 1712327) (lf 1712327)) (node (lf 7181262891) (lf 6125057697579801018376) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3506559) (lf 9002839868166017318962) (lf 1140973579)) (node (lf 35737416622097) (lf 95667980976156) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436465169) (lf 1004410478438940684) (lf 5436465169) (lf 5436465169)) (node (lf 139104664461525) (lf 7453223273088327909388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954848892909928580) (lf 123156241842228) (lf 9002902928456405270596) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 12885426228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 882810541734133802) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 7305649324896429572116) (lf 2105591) (lf 2105591))) (node (node (lf 778267) (lf 7084252365015470014480) (lf 778267) (lf 778267)) (node (lf 68723570810909) (lf 864786794020339758) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 107758515617860) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 747687704271306788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 828760191729549360) (lf 13356032135)) (node (lf 31338833174537) (lf 15033171992) (lf 31338833174537) (lf 31338833174537)) (node (lf 981897982089117834) (lf 116556286525524) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 8707610875103090622472) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175854089) (lf 10939170840) (lf 9002956961756329164850) (lf 26939175854089)) (node (lf 133603213631667) (lf 7822284264148849655836) (lf 133603213631667) (lf 133603213631667)) (node (lf 63227623530515) (lf 860280997248581652) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121131065) (lf 936825693676109836) (lf 8121131065) (lf 8121131065))) (node (node (lf 1677893641) (lf 1008911880586788928) (lf 8707800062571324244042) (lf 1677893641)) (node (lf 66524279119913) (lf 12483166266) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120885273) (lf 111063492804656) (lf 8120885273) (lf 8120885273)) (node (lf 8658067521) (lf 1062930883168043028) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 9664593936) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 100063074762804) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1098987168514957382) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 7231925407792333471780) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 7453367401470543560740) (lf 1597573)) (node (lf 1335331) (lf 7896071233846752313360) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 8265123229802647207990) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 115455097012306) (lf 7852564517) (lf 7852564517))) (node (node (lf 756683911430455428) (lf 3375473) (lf 1098981670956531760) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 8053489688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7315628101) (lf 860288693024784392) (lf 7315628101) (lf 7315628101)) (node (lf 111225898279995991998988336) (lf 7231970428395444469768) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936836693155217544) (lf 927831143905607708) (lf 8707773031077955321912) (lf 936836693155217544)) (node (lf 64325255864357) (lf 102265856147496) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933445) (lf 1098983322371915796) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792889672658419804) (lf 9002839847275296391180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 117660831383638) (lf 33537050976269) (lf 33537050976269)) (node (lf 67623924949019) (lf 14228062292) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967331803290) (lf 882810542673657912) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178761) (lf 7453331363877431509012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 828753594659766310) (lf 1409392645)) (node (lf 1026913085091496068) (lf 963849493148254224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736550504384708614) (lf 8265105220901695832128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892551) (lf 7674476113383164837896) (lf 1892551) (lf 1892551))) (node (node (lf 1155085) (lf 3187075) (lf 1062963868517138480) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 113257751363608) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 860277698176778252) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 9003074032256896827400) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 14362894422) (lf 7674755365147364638780) (lf 29139004497941)) (node (lf 101717107957911) (lf 1008898683024703528) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045589) (lf 105014367060004) (lf 64327672045589) (lf 64327672045589)) (node (lf 1139548161054703804) (lf 7748569336651822268428) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103914386137229) (lf 79168327057424) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 16912449656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 891820484734795844) (lf 68725718556701) (lf 68725718556701)) (node (lf 3424537) (lf 8707800032884510294036) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 8707745999584586399782) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 864783491727163416) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027366537) (lf 9298122896727891165262) (lf 14027366537) (lf 14027366537)) (node (lf 15906726059) (lf 6936714436824497684488) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 13087408144) (lf 846774592655032370) (lf 5301985295)) (node (lf 62126769446953) (lf 113260167282716) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096337) (lf 1004413776973873164) (lf 7584096337) (lf 7584096337)) (node (lf 134706416615636) (lf 9002749775282748817420) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 116558702747780) (lf 1008906383028650038) (lf 7748569367438147846212) (lf 116558702747780)) (node (lf 31339772813337) (lf 15033172020) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 945849386612178986) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 9002749779680795328532) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 8264898028930557345808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472891) (lf 8265105211006091182126) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709957996704) (lf 1062972120760156228) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260709) (lf 8707628904894762926116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 936846584397054000) (lf 13745036271621)) (node (lf 31339370061833) (lf 95661001654296) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436432453) (lf 1008923971792142422) (lf 5436432453) (lf 5436432453)) (node (lf 16913375460) (lf 882780298319101960) (lf 16913375460) (lf 16913375460))) (node (node (lf 44533509398541) (lf 102265520603160) (lf 7231970454783723536440) (lf 44533509398541)) (node (lf 1089973376418857106) (lf 7896134290838605381660) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438002440724053245970) (lf 860290892853379092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255135803) (lf 6789203536828359393292) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 963883580894396494) (lf 9003074071839315427408) (lf 1269787)) (node (lf 66524816023577) (lf 116561118134336) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967193) (lf 12818546736) (lf 8120967193) (lf 8120967193)) (node (lf 8657969249) (lf 7231925398996240449556) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 7600842263873569800208) (lf 2214830105) (lf 2214830105)) (node (lf 1564847) (lf 927847081589604404) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 945866978798223434) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 8707664933691781955620) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 9002893903664964468772) (lf 1597575)) (node (lf 417827) (lf 7822347307946563190800) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 8265069188806141919290) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 129755190755420) (lf 1876165) (lf 1876165))) (node (node (lf 2885902347) (lf 3506545) (lf 107758314094640) (lf 2885902347)) (node (lf 129205167022219) (lf 100063611633688) (lf 129205167022219) (lf 129205167022219)) (node (lf 12249052440094292082700) (lf 909832137216704520) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7852679219) (lf 7748479262460251439112) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 89620667629596) (lf 945857082992246840) (lf 5570453523)) (node (lf 64325524299797) (lf 117659019165736) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995624981) (lf 860285396368900132) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792886373586534460) (lf 846753701934104588) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85835946946058649289785356) (lf 119859854639194) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 14362214486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 945860937456959544) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326217) (lf 9002857866071852417044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 936839987327270950) (lf 4630683653)) (node (lf 30239724199943) (lf 1008885489422041104) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893165191) (lf 1008911877701107776) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 6051198663690790535176) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3416479) (lf 129749620588592) (lf 86321394720901)) (node (lf 855780147877691534) (lf 116556286296088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125297862) (lf 765688908842614796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528305913909) (lf 7231790286609372577804) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980732527781374738436) (lf 1335408) (lf 936852082760745020) (lf 83418980732527781374738436)) (node (lf 135802102669463) (lf 105564793733166) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 1098983323445657636) (lf 134704470319253) (lf 134704470319253)) (node (lf 1007735) (lf 1062926485121892364) (lf 1007735) (lf 1007735))) (node (node (lf 846764701413228684) (lf 954842291477086224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026781) (lf 954858784151732270) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 1004413780731969604) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 1062930883168403476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 846770192460939306) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 426008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9298140911126400680014) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 8707601867903835865096) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 882803389674061874) (lf 13892722831)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 945832893937762316) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 8707610877302113878028) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 107214598504502) (lf 945863680062013508) (lf 5838921751)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 105015306240048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023615) (lf 6936741465019331723284) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 100065222246416) (lf 1564833) (lf 1564833)) (node (lf 138551351550138) (lf 8265123225404600696878) (lf 138551351550138) (lf 138551351550138)) (node (lf 876645) (lf 909835982755938374) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 882795691481890852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 846777889042399280) (lf 9739988966106397196292)) (node (lf 12416524455) (lf 1008901980485435416) (lf 12416524455) (lf 12416524455)) (node (lf 6241738821) (lf 1008926170815397978) (lf 6241738821) (lf 6241738821)) (node (lf 7584211023) (lf 1098953083654111240) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429036952849072136) (lf 113262784528408) (lf 7305793459875714990136) (lf 82209907429036952849072136)) (node (lf 31339638579221) (lf 8043735265026314502172) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605092925651) (lf 891794096455729172) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980598971) (lf 7674647252368028483596) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 113262784872526) (lf 10537361555) (lf 10537361555)) (node (lf 94300641405253634983526424) (lf 12885819456) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1794139) (lf 134153237332016) (lf 1794139) (lf 1794139)) (node (lf 17249050817) (lf 8707664924895688933396) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797329) (lf 8264925050528321617936) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288241712) (lf 954876376337989684) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 122609103241290) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 7305739405685070168100) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p32245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182a597cb81077e2dc21dac3f307691fa640c87e886c30d841b9835d16590d865978361181d4a3e02a842c86b72a7c52d835b15554a36093850ea517019412f52898b92172c285463d8c8218f43b342e9843e0ba2943c3fb143a3104942c2d3179d4a0e21181270a194a0637f83b4a4ff1dfc207527d884614323cec87d0f3949ee111863904b549e606982b4876f0fcc1db527787e61bfc1db5275830606fa939c66101660a9a938c7690d7a1c6a162c3f7058949be1f8820d081508e6110862b047149b6160926b8d161a1c30544138f02104a5fecbfd24d63ca42408f3ea4d72ff4935847f1e5549ae2428bfd9e6a3ccc24b8f2497e3124c247847d22a503de07b8e7301ea3b9a07bc0f701f238c25f5cf6502de39ca54bcac5152e2ff45f5837717e12ff61ae836517f92a5e5628a97150e0d7c545526980a20532933c76b0e354996243848322c9497e110925ea4c71b543558544905f21f44175261a37e050a3d7c87d0f5d497e0268238a4bb20c43d8c8190f61496e02a8f2e9c77125c24c8e3aa357190c8d552598c3618e490c525787e21e0410a840ea4ab1dfc39a5253910a494644e889b0d31493e3c082150821493606e8112a4970f6c924c77f0821491e3b78400a48b16fc3bb84dd0ba5490e1088410a483183c8ecc03323b148fe7ef8691203148f610992148bb71e042ed523b82e605bc7c25239858e02b40748470a46f028414a47f3916e1fca75fc6691761045e0b78ebe8223045c0ee8110846f088402882368bb7171c10a85daa46b48d430b861322d148d680e860f203d3f2e139826d1f9540ee7ef8269207548ce919915b0c2a45da919c60f0c224572918c1310a210cc61f68330a45f1e64415522d8c423cba8f7c3e923dd48ae20f806901d2111a914c621244f01347975225815211ba911c185030211ba910c5cb0cee00ac0bf81f28fd7231c3f5521f83be07bc08741a18b7e174c0d0921d9102486e45f87bc907f1a6441f884ca4331bec37c860aa42f084490ac0dd0229484e7f1903f04d239e2065c6590d1d031e063801101950976111825ca42302a423851ab844646aa907d0b7090242aa901d20f22b6480c8a8520fa41e120c2408f3aa41f45bc24d8f30a41b1974238846d00461c04305520b87e2104a904c61d0c91481e37e8734a40b107c108811500d2037c2235203891212047935201815211ca8ffc7010a0616528fed1fd22b6126479d51fd892e127479351fb9e7245cc24d9158a3f3186c8fbc6550ce147d62df820923de174c8f9c823110f222444351f1842204528f7c209080947b60258079005547ae37b817d073917662e385d8a3d317241f987090ecd479e35b813105e9070e06e8211021907060e081d9038547961868539023605128f1c63100be10da8f0c26923bf08bc8eec08123b71f4c3ccc8b90f31476610c831d0465475e025814ca3ab04948e851d389ca46e28e8c04b036e05328e7c0eb018947363c38828a3971c3c29b86c8a3930e9c0f948939156224a8e3c6eb02d20d2a8e2c6b50e120bda8e1c6eb02d2157a8e0c145237f1f5c3d6c8950f5946f60ee81db058a1d741a651bb8dfa16520abc621046905460ab801302a146e62e385da906b108441a51b58c7209fc19d806b04bd46a603c814c906b1984059847081e31c1c1d94005800a000c41a4079824604840f9400781de034c078807901aa001a161c3f705851ce62e6868d098d001e8d48007006646d239bc7370e9a1ce28d4c0072371426611391a8906b1a7c17444c38b9a130a003d1bb006a427441a9099000e00140008631048a10d444bc7e3107721f441d483f918e225a419c8b7107d1e1e3c388329e5f088411b485f883a3cba3f2c8b70fc92036242909e8f2b1e54406478d8f1a217a8ddc62d005a46ca41ac0350c420884016903b04f608da3fbc78d0fed1e263c488348feb18b48d947df8fbe22e43fa51b9806a00cc7ef51b78896429284cc44f213146d622a8fe29e5f18a42a0842c857f0fdc15f484388963cba3c8c79110851f9e3ef88b90fcd1f7645b87dca367088411c4101820246c644287a3913a1e8a33bc16302ce00aa339c6770be219ca8d7c16502c200aa208c3f1082146b637e81850b2946ae037825e8db70f54106841088070fa4201408f824a0bd2044c089011e00aa36ac6db0be61b52562cac523560dc41ac8a98a3572b14607835715552b161b5835306d22a7a2b2c5730ae215945624eaf892e3aba8d4c1250d5a0bd28d3c1db03c606fa8d2d1a5220e120c88a51a5890e126488051a3a346445c24d9100a34712242419108a343126c89542fba3420bec864830722390bee18982fb21d9468686a90f90602450a8cfc223003e17f4130519d83ba07940df4f1f9e3e3c8424c91469e3f126c24b8f1ea3370cd41c3422f843208ba8cac2230bf60bbc130518da32246548c6518ba316466c17d830f1fe5466e86a82fd201d466677c8ecb06163c8a8cad195202a0bf486c5191a3220c4c17d830f1ff1463e8c78313061e3fa28cbc7550e9a060c1da519586020c5c7f651939fba0c2c838518da31a46468c88307063a3faa8c8d0090606433a8c7cfdb063a423a8c6cffb218a0c2c87e518ba192400c18190f8a313019c03581f2a30f0b4416d8a00a30b013c2165183809605528c0c5170a4e3eea8bfc2090801) (ReplayFast.packedGroup 6 0x1a62978c18f0e12165a977c13903454bb63ae8560a5d707f421852e98ef2100a973c7a510454b962e584fd23594b8e06e82c2a5c31dec20152df808e3cba96ec6cf0e5d4b6e922921d03494b663bd840323e747cc21852d781aa12b293cc77b24f14b5684f848f1de14b4e05480c8a5a3123477552cf834a487421852cd8dfa165a450c82511414b2e2969080a57b139494bc213237149e61b98826a4db19fc34c526588624966443889e8f831a3416147a38f461f02923c71d2473229c440441387e2104a91bc05124594836846908109363b9a031c20d24150186030806303e51e3e3c787cc8203137408092449123075c44847a781fa1a5c3d388a0a3fb006404b51fb8c364a728fac44b0ac1479621d8560a3c33f7c30a8fe8a397038415f51bd808e48b28bfc80f073940ee09886b705ed3f2e007801b02a9295e453871e857b0fdc15e48d184464af2467c3f724d906860fe81a0919b108491c48cb80664782463d2a1252d22fe7e5903a917b183c8e548b987d247d245bd1fd23f522c6244926491570fbc93c435b94ae0d6a44ec22324b122261f4924690fb193c91b487383be46f22e9c42124190b9e01f91e48457087c1734219843208aa202c3e908090a4e10e8292852f087414b4295843a0a52232c41908c910c62df85d2882f105c2184437882e10da199c3ed0665091e10d82468487086c12142458436091215ac3ef05690cbe1f6832e87370fac1cd42b787de0ada118c219046108b610c822c8467086411942eb843e0baa413c3e922fd10061f4840087ff0fa41ff43fd87d20ff227bc41b09ed10ce20b8432886b105c21a4439882e10e2279c41b09e513ee20d84fa89eb106c27a45878b82161a2c5c5c10b1512b62e284ac8b0b17042c247cb904e1f2a412c8271049205641388149013209c40447a7904e1e9a0ebc88903ad1f0e44487c290ab222442a4819911221ca3d2c8890f491ee644487b8801b206400647db90321f6a3cfc8190f3d1e3e43e878e90c321f4430489b913a226a429c89d10a521964588864914f22fc45e4871917e21c2424c8bf1091204645f88108ffb22fc3fe488d918e22323c9c8c70f2521be463886e909b231c426480f918e203a400c8c71001225644a88a690f3225443c486b912a21aa40bc895102d202e44a880a90ef22ac43b4841915621023f8c8ab0fe121a645c88688fdf22e43f745ed916e17b23c2c8b70f09216645b88588e9723343a548c991a21d2a462c8c90e952246467874a911f232c3a5488d918a1d2a2f6c88d0bd91f3e44885ec8f9b223c2f641d78f9a075a3e5c7cf03ad1f1e3e581d68f271f1c0eb400d8f2600323c7c78f00191e2e3c5800c8f0b1e1400647bd83fa16fc2e98881117e1ef40bc81a3117a1bd438d887f118e203c186839d87d60e721cfc3eb073d16262e085888aa7170c2a944ab8b8a12aa254c5c5095112be2e284ae89f3106c27c51818a5e4602954c41d25514a9e2e492a6a53f09ec94f4ac187e62b028ddc5c9237549fe1f8927e88270854209528b84464a2a8c2c41d23094a3e20e928e981f0894607528187e64a02946c423251949161039244a3df1dec8f7524d84224932911c421244548962109224a4631adc918520188424802964c20f0bb1471611391c4a3d70fac8f541578442055a908c4212421478e20b91e2a3ff17248ff40f187e603c2160c3f705810b1e1fb82c6846b088411a44c78b9a131a150c22505410a9611282a48547089415152c7884246122c8c5c90b2110b620e842c88eb108423a446f884211ba236c42108d9023e113808e8983173426044bf8b9a12fa262c5cd09890d261fa8348869b0fd41a6434f87ea0d3a285c4230a150ee61f983b887670fcc1d943b187e60ec212fc22304bd096e111825a84c3088c13042a7844a0a9a178c22705e10bd611382f48a23108c2884259844609622b1c5cb0ac515862e585608abf172c2af434787ea0d1a1a5c3f506951b6e1f986da85f3089c17c42f3844e0bca17bc22705ed0aa611282a8888f107c2234471884211c2239c42108e5143e211850e8ab7172c2ad455d8b961572206c3f10819103e1f8840e88170fc420545998b9216622cac5c90b29164e2e485928b2f17242cb45d78b8e175a2eac5c70ba94a9620f92a4a513108c9445273844a49ca962c62b046d492e106924aa387172c8e151e7844e479a8e3c3f5238d46d611191b4a587014c42f52c18c3a1b4a3dbc8b10f6d4afe0e6819ea57b18e412f52bb824e055295cc2bf01ca037404b47c98f92075a0a2c145256f497421352b58c3a1924959c5fb0da520164588804a56301ec73952af82361432956c20d08214aae3d788a8a553189421652a7831a46ea15ec767057a07ca952c06f0c86111a951c0e501c200aa213c415084d3db67b69095032e3bc2950c5190a6214b47d2436188460d8294fc2210c7248b4007825e965707f444581a30f8b209c3e24ac18dfe0eca54cc5750ae2159c56048af916222ba52bca991656295c1af8a5496570ddc1b28b2a95330de41b1837515314a7631c8648a53701940228096a4b718b492d52998fe620a294bcfab0a36458a94ac74f0eae1cba286c415007e050c92e842686c31adc286435b86c20d6a597cb2f15c54a4e2e586e708821582948cf9f228a148c89a450d82621432607c4210cc2)) (q (ReplayFast.packedGroup 6 0x4546b785d102de03e44e14ca79bf634342648df503de077c22c844b194e379c08a8d7702de129c07c89bc99a713246fa81ed0eb61d540ef81e70ebe4b0c29e91b90b2a157c952946319a638546f38dfb0aa2129c6eecc5109ae314a669c49308f238046ee8cd29c03124423c8e00a8c70fd41fb846d08de51862fc801904c137d63b181ef07ea0fdc262843d087e09826eec47903da1d7c2af81e70eb616543aa81df099246e43b181ef28be37d426185d1254a37742a88c710b4a168c5838c7b036e1ccaa2fc655240151760b98082a8b74c9c119545382da514aa2cc3f307ea04c435b82f8a8af195433654558c3e4612a29c3f114c951461f983f7286d513e5c0835d16cd51361f983f72661512e34f811b28920ba43fc87f30f5e228c0a183770d8d51261af835d2557050c95586c6a88f06dc1ee54458d5a0bcaa21c62724bd51060288238a87f00840a94d439a8650f61fa83f1070d50ee35594398c3a1b5aa1bc0a7054150d602e8436a86700f40a191bf046150c6352811f09ed350e6a1942f87ea0fc454b542d8a7e50ae0938152a85314bc0a154278d8e509644a87d6a8470fcc1fa82f305e217cc0098f2ea8431cb41ef528d8d564a32a0fc3f507e20e0aa0ec62b1e5d506e1fa83f700ca096298ac779040a0b6c98a5419844a088c160534f8d6a4d3a38ec6f50e39505e7c4911d0642400aa0ac03d0431504e32b866ca6a3035c9a85411898613142339308a81f020c8ed8230a81b063c3848594a817036406d802aa5cf4b9c20254098dd20d3aa03c76d0b3a10c2370c59b08c2132c8b6415f8dc2057c1995405858a4ca43a886da918b0f1c5b7481190222312a01c4d114cd5006349889b0e954ffe30c8426a47348e438f53fd8cee15828f6c0a7044a47b29fdc0a701914fe636f83650de14fde75f8baca7eb15bc2ba8c66a7e705a42b151718de64c0a8a9cbfd1162454c24d9170a7e304bc09581f2a7df19a45db4b0b8b5a16bc2cd8b0aa7db29d43348a70a7d713f42ad53e9801e006406453e584024f929f3c20f0bad4f961e5876f06d210029f0c3f3030607ca9efc183076d4e0e152868527054c7e26492ff263e4f7c9f093e3899a31829f0c4d727bf132497f93d1a7a2320a9eed3dd190629042698c62a7bb4f7426e84d518c14f7651f84d1144d4f6e34680e909894f669d7918ca7af029c9e9531f89924bfc9e6820b263d4f5604a8114a7a7195c152536387b24d8a970c20925c14f462658c62a79b4f3451f84d714814f3e0c19280a79b136426d8c82a797150436b53c98d5a1b5a9e3c1f90ed602ec9b747bba36203f2077c4fd0abd03b60bc83eb03f203bc0cf80ed01e61f1c3db817481df1efc3dd87b70f2603bc0ba53b780b6091a923d3b71766491c5c0539b8d1a4e6a9e2c2bf03d60d3a923d2470cd20f54927870b175e16b43399146a787197c15352478cd2491c2d693bf175d491e92393c18f021762923cb71175e1bd492353bf8f024b229dbd3b713e14ef644d8692a77704dc0fb81a2a77307f426b9334a76f2ecc38580c70ce62b8c33480bb0b723cfa9dac6f30e394ece1858e7ea763214c44251eb85c247aa9d3c15f274d4ebe09282f0a75b05a42b053ab85a62d229d4c2d916494e9e2e183eb0dc20b8419893a590122322981c76d26054e8e162824b04a60e229d0d2a305894e7e21184210b254e761709070a73703a41625399803605329cbc74d0ea24e562cb939383ca130a9c6c38124161d3c3a8938ca723230c38d47bd8b621ef29c7c1e50b2d4e3612482c503d60d329c5c4fd23851f0607487c0a713013c9544061808a0184015538780c2025a9c2c1e502294e0e33084c2a70306140df52d984124b629bfc12502a54df604a923ca41f483c84e537b84264de63be91b8a6ef17c430086d6846b18ac11a530f854a0a84330930ea6eb011c31391b290e321c44405373880606943e18822a6e3035407e5327a64e109a9b7c669267d4bfe3be92fea6db07748dc536b83ba1042358c6b10dd94da63be92c8a44302fc910439f82f20e7a9b3c17f030200aa1cfc3c7073d4d961089248909f21c44275363830649da9b0c17f029206f29afc74f0eae1cd29aec77d0dfe1cd29adcef11dd611fc776535984f64b129abc48321414d563718766a6a711849a8c68309594d3e3588766a69b195c9a5c61b0ce14d2602891b2a68f1d441625345a68a1264243909aa68b427c24190aca6871c1c1db534189fa16543ab855ea67f034c34087a6a67b1a9c36b533b83ca49da99cc179077e069299bc3cd0ede100a99ac5b10eda10c2999c759076d0e7e37a839ea663195c151532f88061c74996c8a710394cae3c092fea48f1ddc9239244a6530afc1628687054d07360e69314a64f1f6c41853258dee11842c553238efa4af2990c4c90ba94c7e04a930aa63b025490b531b89ba0b6c96c52d78cfe4b5a98cc2cf01a64c5298bc04b01854c5620192e701f94c4e06d8114a623228434b52f78cd21dac2dc817b0de6118438e92f70b154c3e0c785968f93486c3e448c38f8a230a986c09502214c2e06f81148f4706943d180fca61310f4305530780ca0972982c4c508a60452981d24708614c0631c825ca5ff083c8dc52fd830a165a97dc1e5021d4be60bd85a70de6162a97bc81911814bd6396854ca5b707f496d52f3913e) (ReplayFast.packedGroup 6 0x101252cc2430ecb179c17446c78d8e296465b945907e60fd41f882f1275e0bcc01086ad198a0f7c6998d2519da148c3ad83f30eca1d541f883dd235a34dc2a5872f28be34b42c08b90998b0fcc30083f70552346c69f8d331a4a33b4291807d1a460c7c66282ad1a3933161fb854b177d29661f983f528ce0bcc2f98a5924be33a252cc3f307ea0bc417985f30c020fdc01082a90d3604646d08a5900fa331466e925f199632f466082ad0a7200fc18c83f507ee0fc45dc94491779337692f8cb2998b0fcc1fa82f30be6508c92f828519892cc63ee824494b31b1c52c86150c1e349466594431ba5296636383f307ea36d430894451a7e33a4a218e288d8f0b7c36386190c2e51ca363ca591b3e2cc46e38da114b2367c659945919ba0104363807d04ca33026cfc3f307ea0bc4684c01300420312657c019018932360098b338042030a52cd42f1b8e01046d094591bf6296466e8cb30d8e2cc6a338ce894b301046468a59166214e4190947a9663519c075945900fa38746578523239d2966646804128b20fcc1fa810914b2367c36394451b4d2966a2c946703da1d540ef875f0512157c2a491b914b11b1e19086c7046129662978b31166615b452c4c8da8b207b43af8d0919ea519c68b852123b63234144855f0a922cc42299468a3b7516468494671a2e1484075807d239f016ca4f4dfb80fa099413183f507e20e0c6b04dc79b42516416f807d1b8e33e401e8dfb1b6a1b1c118919f84ca359a363c69d0a4a04743e887d90fae21643d7889509ee050c2b786c69bf70c84a394db585be51ca6d0c3f307ea4eba148c241052217b26a1c23104ca099c6b04d3b87e60fdca384d299a9e347e1568d6699fb0fcc1fb865728e132160b881429437326402e8db494270b4c16d8a7a8f5b476ca0a43918d5649f2194c54102a509661ae8b3a80fb350c1fa83f704b249ec13d82811b4201f43d68cfd0652010401a8c9086530fd41fb863904c2006c007927b050209ec6948d3f2132347c6fd8d2306520fd41fb927b0c3a09ec31c83f507ee467c111875b03ce34dc24b847f1a7634b4a2f86550b2a1aac30543299a3a0fec6488c8507e607bc1f381df07ea0fdc1f8810d294632dc50789f514260ca41c8849b091e4a1c50d87710d0250026fdc14d036e32dc24c8d369a530fd41fb863904c2006c02c800f24f6098c14086191a520c3c17e94791b0632546af814d036e37ec6614d298c320fd41fb927b04c634a41184de7836e0322694c7d9105e0fd41fb863904c2006c007948102a533f63d6807d1b420fd41fb927b04c60a0413d8de71b6a349464c8dd9006642646c282fd292e08623d6c07d1b420fd41fb863904c2016493d8263050209ec3d68d25193233e4019816d062a020c3cc87d304311eb61fa83f724f60a0431c8261003601641318de70f5a18640208d29191a33f48e78231292f1f643ce942982e6522a8e7c2fd28f233ca694c0410c320c5411887d90f5e1e7429781710286046c08e8d2901063252694c3f307ea516417c86ad1c391eb61fa83f724f60a04131827b1bce34a46488ced006a05b4a45879b0f5a473ca1482ff28f2347a8e7c11b023a347ca2c8d3280fb36841fa83f70c72098400c8059001e49ec131828104f6379c8e7807d0c2a525c6948c9119da00d40b685392916526e9178426a92f525c0b981711919525e30a8041062e08c43ec882f0f3a020c6468539084d01f66928c991ace33e430b8317006605b411887d90f3a01f407580f3018a332a8e7cda107ea0fdc31c826124f6098c140827b292e349430b8c9900660c5c11887d90f3a006402c800f293605cc8e7807ca937185c64c8033062e08c43ec879d1ace016466580f302e601f2a4bc3f507ee18e4130801b00320164007927b04c60a0413d94970c2a526c01a8427293e20c407587db018a528c18b8230a94734740798cb6a9371854a4d8c90a9430104993822ea93f00d4213922f0101527630a949b862e5266020947aa92f144c0a94da187ea0fdc93d827f1b2e0fd41fb927b04fe09ec690804104c6186411787d9105e109c2938da0a92b1e7c041549386ca0ddc5af546187e60fd41fb82a328c20a823e3c8050f8d524658882cf1631523e2fc866c97930b6c1698bc8a91b195490852af8a724abaa45c05d0105522601e816d04ea503aa43c66d290b180436954838d56049c29f927ca903144c213547f801e006c0a9547d86163612a3dd327046151e61f983f507ee51de17982f10bf651d600d8260a8e70fcc1fa8dd9288a3612a38c0a7055151be1f983f728db198405982a884b3187c12c48bda84a22f2a35c00f085951a6684855119f9366e3c287d1046109666a1825908aa366aa33c3f307ea5112a32c4370bce13daa31c617061608c26cdc3f507ee49ec1fa83f104fe2a5c6cd4e15a3b6020a700c56f0aee28ca51fca37138e15b451f4dfb81e6477a6fad1db045d368e2e280d703ad334e4dc835f1375329e0b78082993f1e5c041425987ea0fdc64f842d001e09643228260993f13241fa83f707e237d46698c9f28c6329c93d845904f618e413f8261003211c432a8a97192e369c6b08cf51a42368c0b783210d222a52653c75b03ce14ec2ca4c9f99a613243aa81df2372329c23c8c9e9bcf0fd41fb864300de098264fcd01099207bc0ef8459193e))) (q (q (ReplayFast.packedGroup 6 0xc2419090eca29f3ee41858f7a9ef33de418583091f593de67bc832121c9436e8a7830b21b551be14391bca8d301f413482651925516e9a782f6920b173406f81f29207240c482860a98f307ec1028201136126564ca856d13452bbe5778497090244e2577d131090a44aa564cac915de2fe409b8aa295df04f409c8a8a95932924573813b15dd15962b28ac90aca15a463c432385c20c8aa2cc6850c1551263ac84c2a8630b4c06984dd0f76491245cc77b1171508e06a84d50cfe12ba9e0c2152781508605382a6a81f1d443ac872ea803166c92253f582f64fce0fe81a4a67307ec99c537385b627b29adc35f06ba2b22632c5510a2a31929a2c85909ed4cbe2a89430a64f1aac28852fb85b203fa96fc6ad0da5470601e91c104614a9618a8230a51f312463684d314594a1e0008426a4a720ec3ec47f580aa1fd2928c629230946fe8df91ea990b047428d8c84a463509411847ab8f321eaa8f5c03d0285476e5aa8b570b3e2b428e7c6010be619d28cfc0a7054946560db91829ca71e7c41e4bf380b6503a549ce5317e62a4a729c56b0aee2a42714c62d24bd040610381009c3b098c92d4dfb8e1e1b0a6e6c0210299232e02d88ca9b8f2c8458f856d14a13706092814c9b6b18b4947478b894e34fa2f6c657054d13c63c284f10bd908ae20c822b023e1e2a6d3c5cb0b92321a6d0c053255135266a492a51bd508ae2c0822a9b3f1ab46cdc12505ed364e19a90989b230a0c96f42eb8d5a0baa6c4c047236535362e485cd2449350e2bb93f49a7f017c31884349887312c2b78c428f171e343c54d3b8bde523a69bc70b0da534ce35682f69a5b2acc694c4d7156933e616d8cf89a434cb438c4d1fa88606ea68dc62b24bd344e1d083de9a1b0e841ee4d0188220e1a67ed253086120ae2bd8869105533e63bc867f040a1354676cced080933de3bb84dd24a64912408c6f7102247aa677c77907fd33b6928882099bb195c33983d7054d330e01780f3197b37d40434cb3855a0912643c1270a212fce2b78c0697d3108c9184bc3864208c25ddc627269129662e485cd147f195423641cd8b72136c05d81f90ed60f3416d81cd26e5286e384818f076d001630a88a311521fcc4178005084d224e3b786f3265d205e9a2935a8fbf076497d47cf866a465417a46a39c0228fa350c05f048919ae31c82e28c97192c185830d1c7d192e72183211ca513e637e859087cf195c33843d38caa11c21e8c66108e50bae1d082f685cb017421a42e3866a097a154c33505e90a5e05880b3076d0a4637593f2848700e40198e3484670084064421b84ca08ba04fc04127fd026665b86c70132027c10d823304860c0c1848cf684671864020851319e633b46c1421b813e026465b86c7287a086c119829084370fcc1f882912842086a148c2910c3201046a1807c852318640208513264d090e289823f8c320104a2d4233847e33cc1908d928437086c68983091b21086e10d83090521086e68684971a25027e65b86c700fa0fd41f88d85199633e404f8327070e365a04fc07d233e00f4184811b00fa086c1194099996e026404f423384661f4411885e10bba0ba43ef824284671f743f98a5884375144694409f99961b1c6c28cf906120fdc04f8bbf28a2353c68f807c813f33e42958dcc8133027c65b86c7046632cc29786c71986086c65e811b06121864020841500fa0fcc1fa83f717da2fcc5df82e5047a08c43e887db0131086e08d83090a5e086a149c7931035086e03e83f307ea0fdc5f68bf304362efa119c2330a4e08cc2978d0c851f07ec9b94233a8a208cc67794511a9a0c245a94233851e08cc6798d930642357c03e83f7055a2efa147c233047e0a5c03e83f307ee2dac5a082e304370a3c10d423f86160c2468b4233846608fc23f8d0c847f028403e83f709020a4c184811b052e2efc10dc6190082105410d823d047e366a14bc3f516c10a4e1f983f128423642119c2330c32010420a8d8905263402120c3f307e25082119c2970552344c6c8861900820c24119841504810aa63968cdc852f0a5c24b8d0c8457047c11542978c32010420a829105270c24119824184821f42148c4971b1908ae35284f8813f32dc363809f1b0636a467b80410c320c2411587d9105e109c2978cf6848301f410d83f307ea0fdc5f68bf3177e0b94148422b80fa08c41328d62813f32dc36381df03ce027c66181b9060608aa04cc07d04360fcc1fb8241047e1f3c3c2864b01320aa2115c3f307e206565a68b4f077e2b4204fccb70d8e2fa467c86c71b0a0c0c03e83f307ee027c6a7838f1a3e2eea04fc11b007a0c0ca378cfd1a7636ec6e9864b0be2180420c861304661f443ed87f3032a1c2c04f419580fa086c1fb86d91bb21a7c38887cf05d209045e1409f807a0c0c643807d0c2608cc3e887d90fae1f543f287f30f3a205c449809f1a9e51bc6dd8d6704ca11ec6e0844f08b6286c6538c98813f046c03e83e7071e1934149829705d60f441e9822b0cd60acc158809f0d421a8c3bc81950656224266ec62328ad2fa61f98be91a3633cc1818bf3071e337268dc619008233b618d945a97d32fa42978cf297d32fa42978cdc99d30f045a74cdda8a233ba5f4c303071e0fcc1fa8be900fa0fdc5dd8327055a3316a1e8d60916b209445a4cb7a85e50f46904b918eea) (ReplayFast.packedGroup 6 0x55ce17183c707425082aa1cf5520663fdc1869542aae327b416c8b20aadf176c9d4953b071215dc2b793ad17392c7e2038b1f2a22139422786470712559e9d69521aada3f5453794c18ad629aa7eac5770ade2e7258fd5670c8e4ea430f861d2a760e2458f864d8d22183472d923f205600d4a9082cd05b209b44ee8fcd0d7e1af4a608427248a3f5441483db0fca031c3268ed0aa432c4c4ea86bd01e6548492255679cbe191c9d4953b07122c7c81480f92ade27543469566963f113c58f556f81f213344f2556d94e62ebc2b68ba0aad70b4ca6789b2963f4eb42b789e905b22c7aab4c56f163d5566aac9567859a0b644ed4b3380962ccaab2c4e30bb5558e52e82cd14a1558658982cd1671557e3348ae4aabb0b845b655118be217bca885521aa423b423f3c7e704891f8e3f1883b23c5556e19d825eaab327541698b10aaaf191c1c652dda5ba2c72256c4890959555605281af0191554e80386ef2065554653282d114b9553e02e949eaa9b2e04aa5c2d1169154dea8394cd2a6e401c348900309ca15dc5be82d7164155263c38436aa1f084c2f885ef247a543aaa3c4e5247955160188e58a53348fc81592991fe5550e80e90331eaa3fdc01f92998a721a7c08d82e92532109aaa0c3a7015e4ca2a9fc3a7054d548ea918bb2aa7b15dc5ab553b93660b64528553994a20b5c532553786ee0de458c4b1596be0b5c58a55358ec61d8417a82f3074604a40f955338cd22d72a98c577168954be2bb8b7caa5b029c15f552b94ca0b6c4d953a9a75227c2a94d52905a20b5c588552996320b3459f55278ade2e7aa92c2d516fe104ca91cbad0aee29c28e5c4b3106a472aa90c3db018d547e3ac87510d7a1cbc5da551d836e0542a8dc7630ec206dc8d4551982de297a076cb8d16b61a34076551793ba0b6c5a7551593ce0b6c5bb54eda9da544e0f5810caa23485ca87c1152a1b037c347550b8aee2eb2a84c2112415541e5c082d71649541635e9128aa072e04923c2db13e12e369d589f081db0fe41dd89f114e62d9c5c6924702b617141ed83d715c603b45b8550196720b4c4ee5247976e491c4f854ff89c20452a7ecb5317321af45cb4b33836e2ccc0a654fba9f60b4c16889e2a9f72cfc16d89daa9f30b6c4f940ed826e03b2a61c0df02190a5ea618296a9ef05a4a7ac249069953ce5a7837114c9530e30e94c2a9e304ec56c54ef85b22722a76c5f10bde1d8ca69810d120a037434754db8aee2b7aa61c7590ea21cc4a6194daa9d753ac80d8485202d53ae24084972045530e323875129861d443349242a9b71884a6d5243964e491416b92431705536e30f94daa9d3134c5c554db8be2536aa66d4cd13c60b5c4ea54cf8aee27b2a66c2d905b62c62a64cbb714ea15dc5d853bd8cd22c9a922cb2705b227ca386cb7f07f719a45c14297a9d2187414b8621200e40cc18983fb0ea210345a742978c8e0a5a1e3c0dd057d0a5e3ac87510e6253a43109033298653a414b82d7164e0f2c58942978c3e4074a7487510cf20a5c7e883c7249e1044108870d05b23f5e4d989ed0aee27c2386cb27164227543868713248a1374462d3bd11090f1e3a88b19059a0b641368b3f13c6397c3468b7508b640a495e84d116f90a5e3ac875129823f5c14b841103b20edc1e394ce852f53047eb85f10c1a1d6458c8b83059a231459f80350d1a2e0435d842710521f94a649025299a286c14b8474a99b08aca668b68a9d3188480954e7a9ce53a41b58369159553a65ad83771529539e6208bfb06e22aa2a72c2cf168d2dcea7283cb077a2dcaa72cb69078a2e0aa71cb8116b60da45394f1b9e36120478c54e181ba082c08a54df891a125476654dda032126c76854dba016126c240848d1d964034a65900e9e43120c79054d9814e0312a6bc6c10d7e2edaa6ac4e10d1d534e0ec81e50219472e34791cb08e1534602180c4a99f08ac58b94cd871e3fdaa65c4b32421532615582b910fa3f5aa61c2f929862ed2a60c5f10bde5302462c5f10bde1d4472f8065260e0b8c15c88c51fee3f5c17c83c7071e0b5c5b454c784160432a62c2d516fd530e5ac83cb079e2dfc36d8ae085f32ed45b782f907824ab45bf54c18572097400c82a4918b1d641d983b5057202bc15243c788224ab417c82d9042227244f083c713e50be657088c5176908ae2f985ef066a0b8c00d82f8843f087c115544b8632512a9d1c0e527454cfe169933e9bf7183c6fd4cc384e6330a8b8c59d22e1522618a9488a78f136c9e35319840a4c623dec3c50f7923361fb88cca97352e446a54bf8a5a52baa3dc63328f5159654c8564a863081ca1853f58b3e4fd2a5ec039045d4a9601e92a49b470fbc6d1535381ae4d4a992c17d26494c6e103931aa8e70594a3942438082090a99bc1fb266d4e061079380a66b07f499a54bb8efa176243ec21d10f9209e3bd8826a51b14fc94651ad8b9246b2a5cc2cb124152de1138225296b0f7c1f28183077152ce02792d28c9b026c3268294a96314bc21354af8c2a109a9d6c6eb275952b631986350ecd52ae36f8330a953188414554a7814e028c16154a588624ec425754a389fa525a91cc7770cd248e49dc5497830a1652a47c31506323982a40c1e303b606eaa3dc6510c36182aa3cc06903e551ce127834ca8e3082c06d81f2a383046c8e0514fa29e)) (q (ReplayFast.packedGroup 6 0x6bc0f99245204216b482641c584e6099413882d72a522df43468b7509a212bc0e282dd15aa16bc58b42dd81ba17d42f787630ec2082c05e80bf035e0f640f9924505b907162fa8b83038a0f92257c2d72a521a345ba84d10eee099413885f50cf21fc45c181c5095e2b5258bd11902123a421c1c3830c1a1eca44cc7510bb11c7e3ac87510c3a1cba1c1c297005a09c43d9871f11322dfc5d682c904121dec5a3868d17162c541dd83830fab10045708823110e1f542d5c7590ea216ac39786cf17292c563ac87510e621b3c5ca85711765226605b85f10eb20b5ca948b7d0d1a1ddc5ba84d10fe20eec1c18ad503fa48442d784311102486c9f993f502ee165c5bd47f18eb21d4439886cf16ee15c4a83471f852e00b413282710f661c7c5bf8bad176a0b24104877b168e1a345c582f907761004411888707061fbe57084cb26690be61648b470d1a2e2c3bd8209176a17d417c8ae1079a16c42008823110e1f56265843085f30b245a3868d171603743bd8209176a1d843a8820b017a02fc9228b65099616b4218888311162014412815f104e2e7c17c867727c11c7e13282710bea0b5c5be8b83038a2b5433c95290d1a2dd42688777095f4cd4442889b24cd071e75a810922e90716a94868d16ea13443bb80dd0cf21d7410580bd017e491458a86690b5a1a4c44c889f100a221c42a815f08622de40e38677095d00b63d98b230ea200b4a8481c50c1b084c3a891d2838b071459042dda0424ca20e2d5070aee54e20d3c8c5086100b659180b70f660a5c2f885ef0ea21c7c1fc82110822490c5668b171642069c59383d7284206a4075860d0bde0aac1e382dd2ade1fbcaaa87d3005a08ba0d3cb130ea20fe459180eb0be218342f781a7045e1f543f882dd055606a6ab2868e834f16e4108841107760d4401e8b251182069c0e281a891831af43b587bf0f8622bc46092710e7f1cfc3784b178f6602dc38f82971646490c5668751042210441dd877703fa4c0c1eb8b1702f24b749f9921b1102135c21852dd8eb21d442d592dca6072b345898751042210441dd8b23164e16c459286bd2471490e3a8821108220eec36d924b036e2c5c5938b132a1a45fe334876b0dea135c2d693030e3a3efc0e288bb061245fa38fc35116461ecc3a88b192a521de43468b1b0e3e0eec1c183e5159a07ec2008823110e490c95e8b20a487134421894ef0b561b3c58e438381ba17d41c1471faab22c8c58c87792a520d4405b87b3052e17d43ac87512ae62b340fd83c90802208c40e87c3114e1c7c39a92428e3f19a42dc871f064206a2ab9c0dd0707082c05e80bf248a0e0aaacd543164553be2689335281e2c9aa67c2130ea2533626491b8a4cf19a434952458ec61d848d793e103e64ca40bf825300551ece14b87b318fa27864ef93c1175912beab984ae93bf48fc53849dda47e2eb23d9d55918fa533c3d9841329dd1ece16c826513ba533413982710ea254ecabb84070f66277ca7793a90ade27a48dc87b5889e4eb23d9c3bb03ee04dc0ad81750f661ed440088a7065e057c199830b05c227a439f89e107ae491493385a70b6e27ac4f3957989fa5032abbd24f29dd533eaac82d90ea254ec96494ceaaeb15dc5924f0386163c0aab9c42f0ac155be3ac87610ea21d74aab82bcaab35564591521d8b624cd490e81a8aab331f49d4953b0aee54369e08b20a9df0b64a9d94cfa99e4ea2a66d4ef15995316aac8b2313de0b2c5a34c7da99a2c8ca6289ee8f7b1db43de4c1b99062b2c5f7c56d18f928160c3808893732fbc50289b706b226e2502c36506e228125f7ca1116b60d5c4e34a9d953a2d6c5f7836515292a7660d837106b22a7260dcc1b06ae2b2a810c06b04bd393e13b826b1c9d3fc62f885ef249a54340894f4fa0423d3c1868ff0a37b02a4062501da0760d3a637d4df203a123c76a4283850646f2636cc6d159631bc2b98c82985330f42658c28aad32aac61f8573186553ae0c783b8a04b53ac812901d08fe40baaadc06f04b9555e035955aaaa7013c064552d81c254b2730c64b1cc131b66368ac70ae22af2636c5770aea31b2aa0c1e52a820afaa92c18f030a0f8aa8fc3a305ed19364db8a0b08a315dc5ad42978c9a0a5c3238450a47f15dc5d944518ea22c8c228950913de54945d9445196461d445bf82d513de2ecc91f8a70852f0a5c1448450aa1f4e9c5cf550ba75a0e22228c64d08a20a5a91fd2bd2a1511465d9923f14e20e242bb856f175a2e7c2ed8451275948fe5d9845314e20e2c2b793ad173d38061d0834e852f193431082972aae191c2038b2316b22ecc538861d1c0227bc03d951f1cc13806a8884e52a152c7e272950e8c9b18843a88b1f0c9a3804a848647247d54de81583011fe548fe30e845b275254dcaa9869120053806323923e8c9b0a5c3108b1f2ade191c3a8920b03b65424209861f0c3a1d74a9d93a92a6e401c326844f0ac255a416c8e00aadf191c3108b1f247d550e58982d7169d54dea9d93a906f24a661b88b12a47f54dca9c4b1f8c420a5caab861d0c3e191c58f845b08a6176cab7809101160e2419293ad2a861a446e3956d059a55d420385f10c1a17bc06e924d2a363d44ab9923f007e40ac7f9830d2531550e1c483250bb6371c166956d2a8655d6a989562aa87101c2f8860d0bde0374926951b2a86) (q (ReplayFast.packedGroup 6 0x54bc4a08a71175a49aca9494ecaa5f48742578c7d2a620374016875d2a724cac16b892f16fa49ac2b68b792a5353c427f844f08a654a42af55078ada2de290ecc6d2a0e12bca9c82d7243a2df2a94c1db022953ce2b29510895f53cc3a892bd095e53cc3a8821108225424a978a6f005a03741c48a732a525302a9ac423083e24f42ad856d126d54c61128223078d54be3a882110822542401680dd07120b74a94c7630ec205a49d691c303e6107c27f9541044649aa995cb212aea2942257d52529e6084406e868b095d4c0e9818a5f14d204f452144af89ca493499584af02295496a88951faa3629cc2b98baeaa3715d42b88a6eaa2329a4a87cb1f1725543635586d6aa0f29445908573163953ce9e094e4a9db15b45cf54e5a9da539246bc8d711aa182aa76d4ed0aee4ea2a78c4ff0ab553be27f91c2a9db54ec53854e5aae22eb29d4d3a91765209e10483c9104d533e1b48b5aa34715848d1855aa99b02ac152484fa64a213c9a946c18d822d6aa48d4f306ee0dac52f53e1876a2db29dcd52f14c947ce3bd82010b5a47cc9f2521d8ae62dda4eac13724390b56400880f065e0ab41cd42c985aa27544f182c913b527564ea82d5a9220b541658b3ea74b05a41a7521d879e487299ad52d26512c0e99a8b0315d54cd609b813918092c0e09d8b02a6074c0ca788ad0a60704dc09c8b52a5ef2ebc1b28b62a5bb4e94a55481187da2042595cb2b08614ae65d78573172d453e8a7902b1ea20c347f94e6187f6398293ccb570d7a2ec2922c9ed05a62d12921c1d90b29474e1058904a3634da433951a382c6143a8bfc5772a0541360f1834e9fe3056ca554fd58b2e16440c4927c904f16bc4134f798ef6209e8f988269e9f3de47a74eb5a9f627bc5a3d4e516fd07160e2952916fe0b245a3402d8c3600b265eca6514ba0b445384b8daa8207ca598c04b2a352c9e2719296805b17dc0164b1f8ae615dc5cb4b1b806632f258bc43b0d1d2c565be8a578aee2e02462ca571039222e27191b89113468c78a8f0909023c323f8cb7d0fdf0b445a247d58c6210e23dfc4df0bb51ede0b4834c8f670104118471f96621f42350cb7505b62792349cb8d0c9755ac2d5d53114b900b6323802c81f746c407d42978c621a820d4c1db237100b63d9802d052e06a21c1d4c114e50b767ea956c852f084416e8ff0845704b4a8f41a9805a1ecc0d48b7f16460b245a3868d01ba2e2c14b8a7109ca2eb4264822b15c2082c16ec45b29d908ae3bd82090b5e08aa14bc11303ea082c1098a7115c22eb42d7877b099608ae218888b104a49e41dd83cd162a2ed20e3c1fb079a22220d4c02d0f6654a434680dd03520b5c0e38a6508b62dd4266811304262df42b98b77085222da0e3cb1f16fa29942bb950683531ecc01681a9164254a406e821309ca044a0d4d5392a5203740d494ed08b6044a0d4cb19041254a43468b1b099a1de41058acd0b5e10c44458825159a2c641048777038e06a420041c796320da4aa141c5aa522c8a0d4c3c92a8500b63d985f10bde071401681a92aca1a3c2578b1e83531d4410884110be217bc05e81af05ba06a2016c751038a1ecc108841107760a5c016827304e202dc2f885ef0ec61d840e38bad16b208ac1ed83d715c22dbc0fe85ab02f24fcc3df87b707061a3c06f84e12a22010caaa81f302b229c409b817487071d44108841107b62b841dd80b70b560f5c5b7817927e6486c44081fd0d1a2e2c26584310ee62eca115c1c7052e00b40e287510f6654245d68b59042210441dd8271016e17cc2f885ef0ec61d643b08bb50eda08ac570864b0d1e467c06f83e307061324a8880432aaa0ee40f983372a690e0e0fe83828c97071c5d687b3052e00b413881c5176a1db41158ae103fa1d441088411077602dc3468b8b16b2132c1c1d21d026e29c2115c751042210442fa85f10bde1d8c33c86db017a02fc0d78b6f16b20b7437a868f120a46bc33b950f16c9071e3a881c50f66084420883bb052e00b413980b7059a071c1ed83d704562b3c5a28b3d0eee07f426b85af02f24b3a115c5f10ea2084420883d728420f6ca8485ef095e0f1cab7822b2aaa013c02583830c3a0fee114864b1c9a0c24743438385f21b3c2a642f996ae297c2b98b52838f00b416681c5052e09cc3d985ef0cf20be40e38acf16962d143b586692772135c46241c78ea2084420883bb016e17c42f787590cf21a3490883fb095e544426481c717621ddc0fe85af0862220490d93f507062eaa257c75104221044a84804301925554053956f2571071e34687590be248441dd8383038e2e2497b8ba4838f02dc2d881fd1d66487430e95330642071a1fdcadf15ca557c56b877709a216b4349889f110e10c41018a42870754942cb42f98ea2084420883bb0db602f40d781b705ba558459e8b4b22fe2d1216ec2110ea2542406e956f2809071614b802d04e609c43d985f10ea20e0c0e2821305f22dfc1648b470d1a4844a6682130ea20b741fd810923710fee746861f09023a2a17cc71f0f660a5c016827104e60e0c0e282d7299e0fec16ed11b02123a4a0e2c383052e00b413887b3038a2dfc5d682c904121dec5a3868d17160be458a83bb05ba1f5217ccb7f05922d1c3468b8b04ca09c45da82f90776209c41188870fde03742fa85ef0ec61d8410580bd017e) (ReplayFast.packedGroup 6 0x1f2c2a448bb8aee22ea569c159069d2b3e06f809529fd068e37985a702f6068a561c3651771230e32d82a2917715d4617488b8ad62b0a408c1fd0862220c440880524360ccc0e593f28fff0894111822727891fee39686d88fe339ac1398fcc8db707ec1e48400833f088c110828a81db17ec300868e805b067c36d802d01da1d445a392bd13dd1b6e0cf82151131068e0d188c324e1011e9138f2f008e0442349c69315a20efc5a6469387920ef4569460d83d604522d9c4cb16a1067e0168bb3033e00b45d642dd89fe157a0cfc577033d0abe0ec8410833f29c4016c0ed033e55443498751257a00b4349819f0ea25424108841107760d443ac8679055e492c36d82dd10a629bc5308a7314be29d453185bf0eee1b7c37a8811274e29b4a518a6a855f00b4349819f0ea2084420883bb0cf21d7416e885314de29845218a7314be16fc3bb86df055e29d41eb8a63102229b42b58a6b05ab13f407781e323750abe35e85b1247100b60cf802d055e492c96e86d514d229d45398a5f0d7e16cc334917c855f0b54349819f0ea20844208802d0c1a0f5c43982dd10a629845348a4314e6297c0a88a630d7e16d409e82af05c24f247be460d85aa1a4c0cf802d25ba29a45218a7314be054436a86bf027a0aba16ac19f05a90b76076819f2ac50b56537952f14e5067e34980ed0ea2067c2fd86010d1e2c9c07682d50fe203b497682d585ba1d4434980ed0422067c2fd86010d1e1d744458baf0ae60b545cb432f8876156a16ec693042203b40cf85fb0c021a3c3a8888b01da067c2fd86010d1e1d7458f82d590ae0b720cfc69301da067caa685770c1a1fc20cfc19f0ea24af434942af9f861a442728fb8833f1d44349821108220eeca848351159e03b401687590cf24ae40cf924b0db61b4c17982af16922ebc5b38bb716e22d6c3bb820302b61bd417093a705aa2e8443f88bb29462ea42ce93b50d22501a157c7510d261b6c925950906a203b433c87710aee36520cfd2b90ea21a4c1088411077654241a88acf01da00b40cf8b49175e2b8c5b383ef0b7e080c0ad8b5b026e45c41eb8b7102f20b8479086b906461ffc3fd81d710020abc1975171975e080c1dd83e305ba2edc9f784d722e255e45d4419f8ea21a4c1088411077654241a88acf01da15dc5a28adf16c62d5c0fb815b026e49e41eb8b6d02f20b84a5588070f861ee46d1819f02ea2e2405b8073298549e62bb802d0da649e496e8bb115be4fdc2dc917ca5bb19443374d95968a2db45b18b57176249e41f782e10dea056c36f8d9525b94ae695c8b1f963e550a976c5772a992b3e3a88693257a03b4567954d0aee1fc291fc223044e0d228bfd03b23853c86439940e959f1a4c016875110a618ce319864892830b44567493d96820b445bb48d7969e0b4459c48738ca219c2429c3812a111a4e429869290af10eca78485381da1d44a7d82150bb11a4e076869290a31a24a2c44a98d7e3e42076c0ed005a21445388bb3247e2eb449f894124d6549c3a8875d095121460768b9501da29c407688258aea2eca3a5cae1079a2ed2350d13b1e4244ca257c017004a032216fc3cf15a903b607684af05be0e0e272937c85bf0b7ca9582df2a0600b4345868711ae1a3435080ed0aea15bca8a8751099a4b2406395030eba52441c189e9095313fc2af83e983b617621c1c2db16f22b54a7794f101760e1c2278f0e85bf4f04076c38314de0b741c1868d171213341c18baf0eba00b43458687095e24f40768b7d26e621cc5b186df02b60ddc100809501ba1de41f4868d171217143ac86790aea2e4ca7884ff085e157c0f181db021a0454a658599174a1184254885110ae214c40288250e960cc420086f705be0eec9f04873849221ca1c1d17f070645fc3bb80ed095e1a1c345868d005a54ac06e94f728061d6433c875d012a299c5328a73041254bca7884ff085e157c0f181db022a0434a65859914da166c2308431276212a246bc8d705b624b4497860aa43b108c20f855aa2ff0b7407686870d1600b43ae917f01ba54c458f95352a52182a598d493289d21ce0b4834f23861f2e11384230d6e182a2c1c1db25d903b6076858305ba29ba2c1c0ed2ada03b42bb94c0872f0e049c6824910e503b61cb875d095e48743a8802d29da29cc5d78b1f29e213fc2af81db03d6482c208835101da025490b81c308922cc42a243978d1a12bc1cb84c90b062e2426a931d13d9160e26484d109ba4c744f24397805a12bca76875d243a1d44346953b0b0629bc5c48b6325ee0e5c4f6821101ba0254208921703862cc4a8d8b9329e213fc2248544872f1b7c0ad83ed0b8a1dc43ac867901aa07fca11885110ae214c40288af0f961d2ca558177072e0b7c5b683b507ae49e43784583aa7600b425794ed0eba48743a8868d2a72160c10880dd012a104490b81c308922cc4a9784ff0a89160e2df87710cf21d74a9784ff0abe05640f1857714ce29844d983ed0dbe081c06a9423294a215c42987cb0e9647fc2c18a6caa7700b4a76875d085e54eca789543aa362e4aa9dc42f2a7300b4a76875d29e254bea8d8b1f14d153b6343868b127a53b44a254f791d223ac305494592862514305493d927624f430554eda9da49ac2bb88e8a9db15dc475521d870253da257c4af18fa18342578c7d2a620374016875d243a))))) (q (q (q (ReplayFast.packedGroup 6 0x47940f584c481ff4b9c07f553985b6334aa9ac43b27b5021e29d842c810b021c0008084942b137c2ea49f9942a27e2a97c63f0ecd2e1e5c38b7919f227a25f7c5f10c021bec5f75529a83200ac951806505894c9e11182c69573081455c53118a9a4c9c2a24403840a100a15ac68326a24c4415a5517aa2e2d62a8dc6ab0a15545684e90b50a6a3daaa89c9e716ee0b6c5ca550396ee2d4c1de8b6aa9ff18040474ce9969a33a45ae54f18cba11b2a77c5610d4553b6329866ea99745fc8e3501d82d24eb48e1942320394c4642a87ec87ff1de498883fe828f1864291811d286505060a3800302812ffe6028bf9141233e45ff54c38c3617e432454bf84e6513a67ec77703fa33f2a5ec199033a3d9aa58c539047d529601894b0a78f0b4c9e34c318cca30c24e7c1ff139d0b7637182dca71b1dc49c64ff186ca3fc2a49c6e329e1516601a94bea89f184ca5e54258dfa4bf23dbc6eb0f6d508e321955aa79f1964a65536f87b24f3a278c41b09e1480e26d936e9e6b480c79a848d092a11ec7925403a806508c24684951e11508e787849b2205500e88d9109091e3c525dcc49909163c3a4cacbb9132a243a5dccbb9121215bc4c74bb98aee2ee2950c48b08f2426a8a9d1530a5a14bc7b851558cb211b279acf3508fa123c8aa4f359e5611dc79a40058c2a00127decfe3047e4272463c8c7254214bc28b8fbca7fb08b4a1286caa7c31d643ae856326b7078c2ca4f3188fe3cc298ec5a50b5e31aa806c0b10b1e0642765d00d1d953cbe3138f2e8d93124c24c909c800b001436452ef89ca0442932c0dd0219413e34b8c41988230fa34bc77724ca1a5a450c8a119a5069e3bb81a696332c645288377164939be737900725de397a737d04f25de099c737504f9d2609a482752ef84ea09bc7e84ab9a5d222864508ab8a59f146c29591789f7714c429485191f754036805848320194a1695383d2a05b18944394f8b918e4a8428b902c8a433e147c885211f15398e13a8e62a4030474291850ca3c3185c8615187a3c2185c30c90a2a2f745ec29c8523224545ee88585252209458634f86c8a2a7428c2988f688467004c11951398d3a1b22895c68524022bca862d0c522d214648b050c58a2e14b48bd503d80ba016c81e450f8d6e143a6fac03d1c91350e30982309863184491a4af188f6123484d4aa398622bc245dd56911762a8a578d31d15e12c5e00a802301912a6e9ad8b1706ee2a6a669c7790809310661b856f154d2a8e5518aa695731de434b4aa38ae22a8a34ac7790d2a22849744a999a862a6455c8aba821f076c0f5810e987b0efc5314c399872122c23c912a987344e423b913098634c7410081fb14953066098854897fb05342a24b17a6b63062462c4d727a11b6e1e588c50db5232631d8b16902b3a540798f16901316b421843eb87d61b7c1ac82e11192202440a839da956072c1ce4be5840e2f92458cbfd22a622c424e849922a92f9605d85af259d23162dc88c497c33c3c0798e8e97ab017c1234bc98b6e4bba4e6c3c9077a27320d1c3cf034528b618d8fb8942b2f2450a8c30939f08040fb89ce942b0b3c5ea49f9942a28b416889f897b33e0c86283091ff51c5e4538716904f1dec41340fb81f610c25e6c12523ad2f2e1b889b4955332348eb4a1d88764eb250bc56f142d284633491288a1f04c42874a07940e284450e8371137528461b4836b138d281e5ad8a0706ee26da3eac05f0fa9283e5088cd306ee0d945074a11943a271c1ae8a1091bb238c16888dc947b2a0451e85771369285e5e58a1713f528f65548a3c97972f2c16982cf18712aa65e682db15512f2e5e582db17b128f69fe8a3c942f285c1688a34979b30f41678be095032a045e68c41059e2f925e6d18725092a069f08a40942737d404149b59502284c4dd82d113692aa61698bcc95032aa44e282cf15014ff64ff82d114314f868c38a1c90af1d7442b8850a78b113c9d8d3ad070d2f6e5eb8be30ada2f6a5ebc5770ade2f5a9d3c1270a8548e681d8d9f0a89472600a802301850ade06b82b6984f188c3364a0583162812271c21301be138c0894c1d8bfe181434744018eea100260dd0ed060640aa5fad00f21aa0c2c8a14bef8dae1cba445cc1b17de222c5634bef8aee15bc63b4acb983a2b2c5fa888b23912b2e60e923917de2b2a60ecc1d17ea47242b58aa505a229f25fac5770ade2fd260ed239159615b46134bfb8d5a0bd2579c0df09812bae5758bfb183a0f0c579538d8ee61dd461e5385899a2bea9bec6191195477601991de843300cc8ee8218a6e701ac6ca531d841207f41018a48a4f3076ca894acba4f22b2a97bc01d0032003c12791af00e14bb618290cea57343f47c1830d218949e655582d1150547265638aa705a229fa614d21d27f918360ed860c95e32a9c0fb8af0963f1ab458f4c2797b60b4461d4bf5a3922f5a576cc2909ae13346134aeb95da2bac1df8bf495db0f241de8aec9b2b1d8c3ac87610ea23652938c65908e148e66418c3f05a22f8a8e4cc7705a230da5c6c0a5014607ca15cc7630ec20ae415d8b8c91871d8c3b088c3299a47228bec0530a7a10b28b8c12d07460bc2790c127232939ae05781f29b2b18f41304c2f8356032255cc56b15712ee62b58902974307649c24b478a8a153435586d2964f108c20e8542963f) (ReplayFast.packedGroup 6 0x77ca9784c498d317042df85c318e21bf402c84c90e5a312451c8629258e5674ac98e2098933f543559392982f063c38483b497930f345e4406180c207ac28980590c3a4cf48f248b5880a22d4378458d884201642648b3718e9158e0f781eb0b7a13243b3843b0ac6163425f4b37964e18a451ccc171471275e4eb84db166d28e66e7848d1c41141626484c31472274c96e8504979316dc9c88bc8982f122c2488dd4966b1a2422284c480c301642648061166a305c355843b18e5305e3ae85130876468a59ac4c9021d2c9e21086232b2901862648061021f10ec262406180b2187402c84c9021e1aac3ae921d0d0a1a24030860a93a7016431186291472141670184771ba9043e3ae8c730abe12e459a40618a26132400a842d0baa1a2402c85bf0992268426d843b11c2117404a920880b3016426485d500c201640878d190b8a13243a7850513a6175c0ed82130ac22c9c225912a964f312426d8a1e947311ec2468dbc93a7305c077450580c211a6264843f8ea21d3c97340619a32018492095972255018626480590b8a170c03085d70426314c26d8a2080c3018402c810f2482132421f958b164e17549f385d7272e07640ee821308ce515c8ff84c50b8611a426d8993261111a62e18a39146a274c33485b91c4110fe02c84c90b8631a426d8c351451018602c84c90ea2175202ccd1900b244ac02c8dcd0b8616fc030843f0876150c633443f80c237342e185bf099231cc63380590a85018602c8dcd021e49042de85c30b7e1324211843f08ba34d44c78c670a0a140c42884bf098a11a42c781dd03de01842a6443f8846373408792410b8616fc264843b087a263c63387010a0621443058467272901666e6810f2482170c2df84c9083a56b402c8dad087610fc4c78c670a0a140c215802b10a211a407184c29b5b10742e185bf1a6a263c63385050a0610ac428938f098a11a4acc4d358a0e13f44c38c7480b3170c2df84c91b9a043cad68d1908b2112c2e2805910b61f4cab78ca51bca0174219883910d615ec0b78d0b2726385c24884931c36337ca2192d31a6a36b430b91d880b3170c2df84c91b9a490408795ad089631cc633878910d215ec02c86890c6a131463b81eb01be136ca7740598b8616fc4c7844b083a1c04ad3842b0b8616fc4c7844b083a171423384690c1656bc02c80e7086613140168d6cab5f170c2df898f083a00ac0c491feab5b346492095978a2610b402985292b2d5126029842ca6e70624015512b8a5a566a6e6c5bf0b8a2e22600c2e1180135e60088dcc8b3313f4a4993eb0aba1d5c37381e30cee182c235859898eb214425f84c508ce07ac9e1860a966b078c0f594490b31043e2e285c10b8616fc264810f166a31c462c959118e715742ad81eb0eba131259acb351463170c2e08c730992136c5188c358426175a59ac4c9021e2cd42af8c1783b6175a59ac4c91669043e2e085c30992043c60b8c352b1631d261ac4c9021e176c2e185c1182e30d468c8749039231cc9f38b05079a35e438785d70d2a084c16d8a309af3170c60b85c1021e132463985db186a175c1098a3105b635e260bc5c50992043c5ef843b0b82175c1098a2309b6316a5efc5d703b6158459ac74f0ba9043e2df85c11332171462c85c318e2108c92084c92b22043c6358857098a037c51d84db18fd043e2df85c10b8a3164264959127b62f7c2e18c71275a305c9208d190a2631fc26d8a3b15e6037c262875d0cb244ac2b08473021e4dcc0088095085a2cd411e852d1a8956ae25f84c10eba56a60f58562a71f12fc2608759271d4e4e2c885930eb24e4aad3c59903ca1302380c7010e0a182a28ec6170a3a1c4c18e9138ab4b037c26255a38eba12e42b155a1802a009c0a7559f8c6a1b8c305559d89221254216804f19c1566e2948dceab33039c0154c558b8a170c62a55978a62343aacac6550c15564e2498ce48c9f17142e080a10c9e1192ac8c5c50b82170c2df8c7108763162ac7d37b0ce556362fc8670ab171df42ea52418c3e55c26d5d2411b5555c6ab8861b1baa12446e752d380964b4aac4c193018d5606416886b2b0155c6245848d0c363882ab7c5c10b861a74279556d815200aa68ccd192ada376a68cd56f1a325624ab88ceaab131164658861f0b8a170c2df804f085a112c289816f1bde561e2bd805d10ce1e1c21955858b8616fc0b7851b0af655f442c8866ab07028c05484c2ab0305bc2bd557f90d615eaabec5c10b86047427a557b8c3e10b2abbc127005555ce02e8432aadf55ccab78e06aae711e4713556faae255bc67555718926389aab7d56d1bb602a4ab78e27092238ac3128da128be195429e91ad0cd955beab68ddb00a60322969c1b725a555b62458e26aad71a9417455698efe103210dc619043555960178080a63716c41e6931a856b1ddc21840d781ae0ad27bcc2091ef155861088ace87a302cc1e8555f802a008c0625189a31209824c6c98d06420c2c7bb4f019da60c2c78053c38dce15827d8c4230a024a8a4d7c3a9278526367a6830d1fdd25569a782f2929b25344c689af0d7e25524a6c6bb13161af44a646c19f7e3ea423f8fb08d771aec36046af8d661abc3b3555b850a055aaacc6a90d4e1d9a36cc62b0db1554637f83b8aa871c1c33083b6aa7705240a592a281ff081407f52e78876)) (q (ReplayFast.packedGroup 6 0x17dc32446d1844a4c9a14acb6506ba29c2120c2411ba60a54a288ccb07e649cc2448dba852b09046b38d4f0da20a546d483f507ee2cec1f98b3d0e3e36141708b388e3f1d6c1f9875507e2519c39783de852b0fdc1f98b3d07e22cfc3ad875507760f041c78b4b1b0a519c39842419ace0fcc1fb83f1048251343688b3f167a0ef459c42419ace01f43a18c9904da016c6d4944d0da2353c1208dd90e8e3494019871f052a02623a3c3f303be079c1f88bbb1a3e0f723a1cd67289a1b4403e83f507ee0fc4a378d2504ca2c4459f8b3b0512365c1ae8a5c8e3f0fcc1fa83f716724ebca3e46d180fa0ab46a7468b884a22dc247848b1e7d1a261008205138516f6a5e8eb903363ba22b1c5bd1ba2158c69c86891bfe1a2c71194430906338a345c6891bfe16f42408dd08bcb18849a445bd8ac61fd469c458d89ae2e222b1c5bd1ba2158c2c685bd1ba235346ff84551c1a179423d8e228bcb16f46e8858d08aa38346a68dff0b8e17349c4844b1bd6129c2f285511c3214f4688816f1a5917962e385cb0b9a37722dec68b195616f430c80410b1a171c2e685e51c1a139c0758d7b04e6477a2f2c5c90b9a11dc2f2468b88b6383434484771bfd1a266a6858c8bcb48946ff458d99c616346ff84831ba211f422a8e0c8b7b172c2e6805b00ba35222c6ca591c46125424d8e0d08aa37422b1c4591955141630b9231227112e60258de688d3135c15a4295813611a42ef85dd0fce0a52234c22f08821f442f287e50529110638f822e873b0d6417086df0dea1da435e839d115a1bc21cec801101e0e7221ed36f030649d40de804b26fd073e1fb868b0ecd05d67178e3d061638b2030c21127a901660ba80590992073c0308401ab1618a42eb81d908821aac29d86d0839f073c030c5c500c2170426481750bb6309402c86b90e86072439e85d727ce17541098ab115f21df45118c5d18b6317c16d8377079a10f420241cfaae213240ba93e700c217142e181cf0bae076c200929315ed100694984c902ea562c2ed806100b21ae43a185c503921cf42e18c2318ae2abc1e68c5506ee1004629443d887a34820e7c4c902ea01640e786a90971073e26481752b16176c03080590d721d0c2e281cf03921cf42e185d7041e11a428289771302245c47e896d09fa2f244ba4505899201640ba84690846175c0ec810f147111a62eb81d9088316543a685d482eb018402c85c50b8616fc628924102ea110423483e1156511a62e285bf156616fc2e285c318a2170462c84fd2386304435c873d18c24fe445688011fe211a40c78c01183d11a64bd89790e0216521f0c5c50b7e0f820c6c18d26e5074e021956c82eb018492081750b8a16fc2e08c590b8631444bc897b08d210ac2cc417580c217142e085bf18b2132422e80730b8631449d68c1100b21ae40e481d30e7a2acc2828c6127f222cc2ba87b9188e05d427e81350a8914161b28c6088d32acc1f0cc610aea311a087c701164e165a030c06108d249042e185050b7e263c4c883e1021e01843a884c918ee136c51980df2821100621e8d21080114161f080610efa1d3402c84c90a0a4e5c2eb846703b2309c2ca853b14711416030877d189112ee108840a87c301842e085c30b7e13241f0843f18e10f861f08a30887b016435c874703921cf434888b487c311a4030410f821e0f8421e8a30821f16fc1f085c1099201843a7875100b21aac2e1810f18e10f8602c86ab00c21d343a785c30b7e50342ca949703b2078c1f084bb0abe319c58385b51c2e146c28b8d0f097b4b0c6e744bb80c213243a6805909731aac2ca81d90bad0f8626485d700b21b34356874f0b8616fc16e8c7b160e301c61085b9079e363c6d882e107c23054204834a887b018402c86ab0ea21d3c264810f887656a42624061887a10ec21e8059099201843558c7280c313242e093210b7e043c4cd8999087a0184635924110a213140f584b900b231cc9e1853b164e28e225cd3210b7e17040878999133610f402c84c913a612e4ad584bf0d56214225cc43b0879043e21e84c9021e10ec9c7410f887a4c8403080590b7a16fc08781e503de12f425d95590ac61d5c373859509fa261c2c6410f887a132425c8759021d12e6264843d166a1084990806100b216f42df84b9087613149f084fd0b1e261c59b8c7489731aac2ca81e303ce568caac443da642018402c85c10b8616fc2648c711322263c63384b918f61b3437e86cf10a24e54233860b0a0a10f426245058b7e170c9908991131e01846338059097231ec36786cd0b8231c426486fd10a24e54233860b0b7a07bca5644b9a642170c2df8c770e16018463385c118e2016426484db1466037c25c93930a76141225cd32100c216fc2e18c671a3231dc33486890e16263c4c885c118e201642de84670972309c51c8c890c5255643054d198b7e170c63b84db1466037c334870b0b8231c402c84c915e613142338759184e28e4710853b0b72525c58346898b7e170c264868909b628cc21e95a498eb1c0430584670b2d31a6a0a803d02364982030c4c90baa01842898c498daa0162030c061099201642898c690b8216fc2e18c710dfa263c4c885130b7a1cd4624862308ce31d458385b51b623464a068c210786301a68cc5132a1931d637e87350c4606148d686ab2906182c42881bd03ba) (ReplayFast.packedGroup 6 0x56436e82910aee1dcc47a890711e223e41f686f705c252ac40188050ffa223c1918683077a23b227cc41f0846053c2ae81db243a1d3c2ec8159052200a420e8017121626944ac857506ca26242a185450d7204d484c84f9135205344a8936f12ca0b84a5588030ffa0c8c1de924b125d13e6211841d029e107c2ae81db243a1d3c2ec890b134a15d44c485430c0e17d469b414f8c0e17d430185fd11d613e44818991029e4da473589970aea260a0a7c029083a005c2118bfd11d613e448c86030bfa17d430389030052107400b84231306053c09c91811f4e14547d244f9926e107421187b31222159c27c89008f67107421187b309f313e42a2493799324da473587b31202159c48847b38ad21eca475c9370ada23aa47fc97b12fe23fa644cc890a5a145c8914f3f8ae63cfa64ccc99134923b600f88ec9ba3134433f81a6931337444c44f3f8ae224426f3c4832279374e8a28517226932662b7890a97ab3744480458989b616224c5c0bb28611c6e379876f0e3526168748f050906438a4a6c27518411ece2b7898a83d307a43b347438c321eca33ac183076113ee2e185c109f50036006884508c913e60148017029912be13d825e874f1864117427d8c2a527a0c8d1cd084d00963188bd4803f19d46f38191125e08443a18397095e4b8c01280dd07ee09f420583a7003d09f63a180dd095e09f4162401f8052084400f920b0e9e1d4c27c81f2895f10842fa841d25ba12bc45844f9a43a05aa012c211004a180c1f182a7193210420c8c6751bce24bc27c936507ae009430182a725c61d8406e93290efe542410883f7005217f40c881f32aae09f613e84af038519d66f3892f0c0e00a42fa80250c061074211924b1ba6261417a8dcd054e1b4c9718751005a4ab433a894c930b374c92586070bea0094301841d08460e5c3698f3f07aa0a9c9718675005a25362a5894d13093cfe06e8025280a082c00f86030bfa1044205875105c64b8c1538dcd87aa3732795cb3b166d3c060ff807b25f53b6e19e825e9c7b15bc5ad497f8aee25fa3e4c15b07da1f249dd4de7925e38f46f346758bea180c20e8421036e19d2735c6070bea107421186d30a85398e10683db24fd38f69258e3c930b1074210842322a642c486090bd0b02261271ec5f5004a180c20e80170842031433ac675116138b68b991591c4712048b64de7804a005c0618de69c3340c47fa8301200938367808f409bff41e4860830b1fc913e6210842309f137ae17087c69bcf17d430186711bcd0abe3bf83d7055e4a026f3c41d084222c26eec1e303b606f26ecc1d90bb1374e0c2939e9ba315dc4c5473981d21ce26e6d19725591ace359850a9b77135c33486969b63537ca6e4dada23a40ac18791429b53407c88583151f55365e7ce90130642452a5b6cb6d063a2cda5b6cb6d1eae0c1c7a34b6d860a0c7c7fc4b2b96da25d45b14aff83fa167c595498d98ae3cd238ec3c10e3920062cd85af0b522bfa329c98d1001194632886530ecd36166c281c492ef0b1416081dd12ee309a62ecc5d0821363e30c94a09b0b31f46bdc02d183d359e935860b0cae0b0a6a7c6550a9a188c59386cd0ce929365818a4d027a2a526a6d367041607cc08980bd235d3526393854c9a73194432b92e29a6b55d45904a2589ae136c2668a249a5b27bca748bac9a3f4e6c9388d1e9a5317c4a424d25935e10243b34d2197ca04c48e14d1f906a0b0268ec3151a3314bc6104d11815602b43314a0d9812136450647bd89ba1ef250bca81142e26d267bd52714e1338e54089b50aea27e25e2c35717892e065c092471765332e6658f930a5a3e7a665c52f0a6244d2655d39b10692c5658a8a6499331d449714c918a021522644d1050a32442a63dcfab0a523e9a63ac52f0a5a3f0a635c2a50542197c1da4c67892a3b6a613c657184d31760ee82c498af037c06c847098ab529c0644c498d562c9a613c5ed054602ac1624c25a94e54a2611c27118431864a4c4c1f81ba0b1215ac17b0569305616c8cf698234adc0a04be58dd64e925e4d07d06123dc2400c801203d218e21d84e12b4913de02d84f68bd7126c5e4849d21bd02e628d80b889ef09bca2e441baafe20e209fc0ad096a11ba05cc16f023a106c01b805d0aa213dc2f585e7086e20f43d8879f001a04fc05c807e89ef05bc08e803700ba154427b8be510c5301e20d805d0aa2003443184f69803004cabd4be58f621e7c09f80bb00fd2f2624a849d08aa43aa59dc30b063a0c847ba4b37966e0c2418d90d8966f3e7c1818f8090e3092416247c782b61f1c7f8458983f202ec99f42b583fa167c15a88710b112cd693186d296230fcc1f894469563172c9aa4aaf8c4619c251cc1690dd6471c1a78249071928c634e811d2555288e314842c93a7082c0de499b808a55da4ccc999158e13345594999899634a24c7c07d192209b468e428f8ede05ec2d3828e8b1710c4438858a901b1204406498789b22f924c0c30d1fd125de1eb841092eb0f141ce496d854202ac735491784ce09a473948fd9cc640da290d17b0a4122b64568f431e5a123479e48b58926124479548b3823e55aa456c8ad091e126c8bb48ada2d212548ae468b891a1a2a400c229131a438c1848faa8fcf123c24d90288f734fbc5d947478bf217c432447438bfa17d4324471f8bfe))) (q (q (ReplayFast.packedGroup 6 0x89c111822511aa24fc49680d30d020b4c102877925d2417c81c8d6510360e4c1ca8793065622340ac891112510ace27292fe856303040be832d05a2492c4964293a1c217ac77d41d781be130a0bcc0c102fa492c113822502fa2b04495892f125905763bb85f48183245406088d503ae2c5c2718931044e08940be8ac112560cb42fb86050ce224fc15984cd1272169442740c183ae493c0ae8775018224a40ad88e8818324b40bc815d065a0b3c15881f901a603ac1f782270046088c00a80c1125202ec77c8ed919920c9c149415d925a0ac40fc822704462f9436e815d073a170c49a415d926a0574474477582fa089c1128ac112551b760be8227044a2b040bc892a873b0cb416780d307de1e4c40d84030eea250a159c77d240d0ac615882b3077e24b2159c227044a05f456082b112162582158d24f03af1b74113822502fa2b0419682230f9224ac48a893b02f207f41ce86d120720e5415982b10ef624a40eb892d26ca237c44889208ef70b84493439d844e08940be8ac10f8d075e2df832d07de089c111877b25c2208c40d81d7073a22323e4c32d02fa1f2446a9365113324b4168893e8f930cb43ddc2d3127d1b76113822502fa2b0419683ef0046005436e877f26ca104446a80c103ea23a449589151276034c0bc85bf0f7652e446f8929124e37ac4a147bb922a089405d8ee08dbb089c112817d15820884496890b20ca3f4c0138015124e0c240a687c887834d940be429385260ff20bec17d044e08943dd89470dba0f041e683b10306245236ec6090bee249c3698899065a088c11286dc91331b4419682270442088c112919306163f4c1568fc88f930cb411182251ece3d7c1568f588f7705f449646dda12e414c156906a8da30cb41138223044a419483882ad208d0f061e0892c873b1b74569423d89b21eec218417d865a089c0138223044a00541ce87c91242251c11e86d102fa245444f8927079e04dc0a68f588da30cb43e4839d124208f4113822312561b4449382e1208d1f26494822704462f9447489350ade250a1cec39d0422089c11288df08221d341d983eb92520fac4a346f78aee26821f5c927128625d4495439d873a0fac46f8928873b249c2fb86090da6089c0138221044a00541ce8b6d11a605321cec8d90bee182436987c9065a0e741698227044a1bdc0be88990d7a425a44cc227273a25a237bc227004e088400a814d0dee1af459d891f121e04dc7a5439d844e009c1128015113223941ce86bd11b61bdc0be814c8f93254c471832d01a6089c112890d135607fc4ba89670d0e05f41d8899d123a05dc2e085a7079e1f2246fc22704460e041a483470e9e076c20748d9922626b49278577134d0fae927893b065a52e4490894711aa24fc3b680d30d0213741f548d382fa1b4244fc6090bee18142ff94f69133089c11288d9078a0f3c46d817d11a5224600e8221044600547ee9039012e1ffe1348e74865b24941118225078e0cb23e3c92712560f0c48a46d1924e251c1e2892a89a71d449b543eb8d32227c47487a51e010e667aa82ff1fed0cb619689250da22264273432d924a0cb41f5953111be0e6426988e287d7249419694190eba1ffc1f588f30aee25721f5c925065a089ca0c8759044a088c15f81e507720fac22888ee87d7089c3e383eb12d11f1e113857711ee0fae170802d20ed0e66368897c865b226449286d112f2268433f85c5044e088c112953128320afc47088df0eba1d443ac80cd03ca07743ff83b912ae258c1f6832d12de10441dd89091346253c0ff877107d60b8483383990f8d0cb61f682270446089416d8779040a41dc830903f07260cae1ca832b065a2242497c3bd124d2466aa883dc92231b741a748df91322494368891111be2382488c899124a1b4426e84d512f1237e26888de87830f04495490b922a0efc4954907899a136c46f46d181d21a343684903889e158244cc2250446249415f941903ba2262480c5f70c0a19c247fd14920220c2c86b48fd8dfa1cca37bc22704422cdc80a4687831e1bda163c687058d23e617683b88fbf005c3ef80bf26cd23d61ed925491e318e4140928a876b0ed41d8865f233d181e10484d10cfe181a476c0a9262d23ae29a8523223d223e44792a1215a11dc84f488fa15642d423f909c900f4b0c4584803a326425a3fec52d0a32457a3d9c5290a4e14548b145bd8b7a3db238bcf1d227e06647cc46f7844e089438483b881f707f42d784d9017603ea336ceed2136126c85746078ef233b2301c4db099a26f22fec61b0cd917d610384dd267d13e648b88fc88471d643994421a34a3c4a20fd0bf101a42b220ec7570e650db6577913b226611fc8a3433186ee0804a9c43238efe5422148c4d9130e02ec18881a082fb0f5433a414f86da0de45ad402981ba21c200fc7171101005e014841d002e108c27c814f17aa151409a814d0846107427c814f17aa151400f8e6a829f3cfc27c401f829e107c21182910c0e00a420e801702a60bd42a1936f0d72007c1a88e63152d007e27c841f0846053c2ae81db243a1d3c2ec875d084207ac26388ff0eae16440ac86dd052217d4488895f133e2d6c4b5820302fa0b8419888071006368c3fe894906460ef400f45f589f2107c211814f0aba076c90e874f0bb21d7421081eb098e23fc2e287570b22) (ReplayFast.packedGroup 6 0x35d408a82c30ce6031c9258aca921b11fc242848708f207c40f0890d08aa336c027811529b124369a68dd6907f296441f49018b8e17340b7899891f7510c69748f98c4a19c2474c00f195d1a5602e869491ab125c2428dbe918b231424884851be5231670284791c2120fe2e485cd244a20fc4628491093a115466d48c5907e339c24984551c2120fe41f8dd7093a333a41fc4970932339a3ddc0df09c24c12234c59b08d11de600891fc8edf010c9c346f78b9e23121cec36b0d7a19a41ce46e38aea15cc63046958aa205bc08e857b10ce1e1c42c94648c5b18844b543fd850a496a1f5c62d26910f6e18c816d14610b3e29e8da085971b8c0b1855c842f187496f40ff8d021a5200ec01d124d026e24e90a080ef3b2478b830b1ded009e1908f72803b2354111822700ee00744ae8be5004e1c7c1c0841311f1009e00e890f1356026c19680d3107e0b3c4b983690ef224ac1c68263004e136c07f401d813620fc1138223003a0b2c10b832b97ca0e1a10bc32b107e026c16782170ade264a10bc4db042e137c47c432b907e026c00e82cb06a203041dd890d11f61dc410283fd1042226c196868109b61a62165c92b06d60dc447d401d80ee026c41f801d002a24a4474837112560e0404b89210edd026e03b832d06560b4c165895b124626ac1c0890d08261bda03bc32d0f76026c192883f2abe01dc05d8915043f03041ed83d507d5085e113822120ee42e41858fe281370c9441f832b158a0e1c4954077844e088403acec51dca0c2c77a40278182089c0138221042e088c112801500ea3fa47ec830d1e8a05340db8ec51fca12744808fe680eb01dc03a84a5125a41f48318bc9029a054c0db85131dea430407a809b2172363c851853d217a047c10f86a5180e42c425890a8925b01dc18583210c2e40d47b1814d02a606dc2898ee501ea41dc1178d8f0fa241cc3c38d3f089241d23b7c22704421dba490c8e900f62482495c2270442241e8478fdb061641ba41fc32d107e1eec46a483f8bee1824369883f059e241c8e4891511aa02ec7778ef109be16bc49d490781821ca441f92c9127e03041ed88d512761ddc196868101820eec49692d91572127498c48e3840e03f2470c669114120fe26486090bee20fcac586d2907f20fc47184d9134120fe26d84d711c11dbe72893b31ce10b3e41f876f059e133c4be483f91c61dbe48382cf865a24fc16788d50ede0b4c3bb8681107d1dbe46a893f059e0cb416987770d021dbc97947818b5e262a3b7c32d1262081c06982d30f4a03f43bb88870862121c96b468789fa1572201c2d30d02081c4b042cf8d0e100c46a8931128e0b3c496468792761a1c3c092c91229100e34380c108060f6c48a44039262235419680d3127e0b4c34080c1077624b43bc8ab9262a100c411885509124b5a343c8d50d0e24fc19693c7128d1a1e49f8687125a24ec10a94ba8d0f0cb406980c107761a1a38ecf711ec60c2c7a2468781764c52167c32d059e03041dd876f2632100c411881d10aa229c9a993511272122424386870e3a24aa3fdc6230ff5260e036947893031ddc97547198ed61af41b58719265a33ba4bfc0b30cc20a924bdc18307b2274a4bcd015061a3fb2073c0e7005525c626b882692df4fa4086458b82f607f42c5496b850a08da4b4c53f28751b8e2ad93ad0dc60bd2382d2110be24b1c91287050152013ca5980c52446274c29e9496828718948fb4001800200240a14683808209d470a8742856f1a0c15b4967814a30ba4b2c76b0cd24ed24b1c5d903b603ba4b0c5ad1b75257e02981270a7a054a3f1c7e300492566355853b24f9225e0188ca68c7718eca9744398c62017c1568439112e0a5a00bc0171acd255e00b8d4c92a7005c9d04951802e266a087c017021d074e00b81d28e03005c3804599802e16624a7c0172b3d063600b818c9293005ca9d4943802e488249bc01726cd24d600b8a0490af005c42b4933802e4bda428c01710a124be00b947a924b005ca05491f802e47b248ec01724d5233e00b88ce913b005c44e4917802e4862489c017235d19de00b86768113005c044402b802e00aa305c0170c1524465498b5a9217005c0488c25022524264c08fd891f318242fb86050bfe265247bc52f047d07a60f381e8872b17cc1ca43938ed60e4a3fec5290ff91c763b7871c91e70eec5b6428f879a0a3a345c4c90d1523be132891685731bf4397421b8082086a159c2b905652396a5b80c091bf061c47c43a780820e9a344d469131d0826104868891bb0814a9c48db814e26ba46cc0591a0d234e02c8d72918701646e1489f80b2328a448c0591c15223602c8d468f9301646c547c780b236723bdc0591aa91dd602c8d308dbb016466c46db80b2383a368c0591be117d602c8e0889c7016470943ef80b2378a1e0c01705560cb4951439d8ede1b6a1cac5fb163d0e4e16992028567196c46142b183ee2752137c5b5263905f629892ce82f313e47e28fdb04de39420acc6090bee1b4a060c159018224fc1588179072624b4159893b25c2208c443820902fa17dc302867108d216a42cd893312724b941ca42b382b20304159817c872b03040be8609004e46b40c2927d0e6e14fc4e9439387820566060817d24960562195c32d06560b3c169897086572374196415982f21b443ba832d07de)) (q (ReplayFast.packedGroup 6 0x158a780d3ad0a9a53ca77cc29b07422f16374834e95870a2ca54925e94f32b0c53c8371178929e653c8a829dc3198c3054e139c260a2a76dc0af054d3b66280855c9ce309cc1368fce9cd7262c9044be381164c4a5ebca7f17ae2f8a730c913071130c60db8db29457070c1408c1e8e07185430c8c3120650ee61dc87031455394e30e89930da538566ba8fc08ca73d3c329954f1cc1384e31c89909c230e848f389a50cc5383e32886709c17012c4b3414782da051a704c75f03da15826f9c7571be538167879113090e44626fcc4771e65250e05e894294f30d6453c42a38cbe0a8a6f9c6630dd11c2638494ea9be3188ca4343a9932a03220d1c13703450a8e1d482a2957b077c0f7810c949b2c0c5268abc9bd70bb44924de3841606ea6f0c6fd29e222c26ebc757074a0d3a6e5c63d132137164d288b09b8751d417a4dbf821604140f94dbb89ca30d26dcc6e90ecd0c368048feb061a3d224cdc4071335097e05f825e902316c44084d6ba00e35ac7c74db38466475a165d1e705952ac655886e70c15369e87083091f5134fe30082a6987f0c645ad4c0d981a34fc61f4da3840626ea6ced2e30ea25422515c7070c15287e1fb863b2455134650f84d11455362e02694d88a6b362c29a85372215362e8838539224d360e2998f8c9aeb14bc298852b22cd23560b582b28dd31ba4372860a8d471a8c46a4d738cba1d9a6b5c3092199359e0f98ab102d5309e61382c09acb195c3054d5589ae282a6a6c1330781351e392872b0ecd34fe1b28aa69a6f077c0f78114926b030449a83b69a63102c2068d2f83ba4d1a692c62124bd348643982c49a0f180417a4d05906a3cd2150c0a7076a0a82676c6411db5326611d807d13120d0c328860a95db0ddc5764c39987232648964ce784f6055a66dc23b00fa07cc4898990808f189c02380952886044212fc25f126e244c0f94cd983ca07740de48f993a234e447c4cd7905e5292653c10b194d333e13f929c99932fcc7a84ca78096268c4b38066994714e41908c20994343f41908f82993330e464c4b1f963e450a64cd13f08fe44da5e4c7271325282626384e693a3013c06241138422044a4e5c319202926c6092802a92132f24484413b93a204ec4db813d136104ee09c813b139527464df8a09026e2742642c9170e5d235e46b8b5898cb0c5418c8fe898c30c547f14ac396b62b0c53b4c2f8a761572612c2ed053e00aa608d1bf2829301e0c685948b231c042c847a9823a32142a893450f512ff6094816a97e70c5418c902a8e2b1c54389917697ab1d6c2cb4bc986422f225e1c02d058a3ad25cdc617007a2f0a5c6c6130c2e3f0a5b6c6770ab92cee801908704ca412a59bc26b04e23f3258fc3211f312bfe4c482f495e31c042cb4aefa0764bc45f44ad386360c747b8418b8316061c015498f931e4fa2562d20f15e242bc23b90a092f33cac4bc8f4a94b30a640c593330585019e035806703e5270e26889c28d6f04c435b82a894630eac0f94a058c52021a2c6c4cd0b190b9e29c82e724ba52ba4edc1ab03e527562af816302a526d66d9830b1b0526b6022897c93571bfc1eb873293370fc419e833b133626a605781f2934f0c84a5849a588e211bc32e85949347042c48f49a183e624dc4be499f8c362274a76499d8dd605a480e8d21005624940c581f29307260c0b9816f1e91260e72a81711c7d01fe03f89828edf01fc3b7463b80fe18ea4aac07f12a9194603f8650933701fc692495780fe255a4b6c07f12d9073e03f81ce932f01fca2d499580fe2e32357c07f0d5d264e03f9558932301fc8c4498f80fe51c24c5c07f2959262603f934e923f01fc48f498780fe4fc215ec07f057918f603f863c92fb01fc8d4407980fe01e23b3c07f0ecd07ce03f81f292e701fc0d591a892d70194140930092bb0f347bc46f78dee4f8a4adc17b15fd251e22e86370c9124fe2f98648925b00cc1348bf2907f185441f450d8c2a143223ac60108e924ae94e834e925317ec36b4927806620f43ed892384d208ba490ce530b95245601993ff245e2432487c5171b1d2436019805b04d2020a335c27f0cd5240607989da91f726d409d89f891ab270c4e0856b138d158e007939880ff01fc2b148c585360eda459c0451b8120fe18692ae8a0b00cc13a85048d871c2c36142378c4209ec11b4761864e0bf445944af8c7212ba3a9c637088d173601f8c108b9715448f145c996aa2d5c2ce8b5c8b8f185c185916083e3135462341e18c0217cc338407f8b8e173441f81e103e223546df8e05091612646f98cd709ce113c22d80eb1bc2328402e80350a4e1724682816f00fe1e7c41893ff11f5172641f81e103e22354702861b0b92369c30086708b93078441f81f11b7e122c6f9844f1bc2172c2e48df90aa21d4c2cd8b9a8ea7078441f85c703e236fc2458df3089e37846fc85510b962e720f8c1e1107e171c2e585cd089611646f08ca108aa23146f985d1120234141678df90aa231442668c7683c311fc23c81e108b2116c6e241e188fe243c23c8dc5089e36e42428dd70c36172c2e486710c0207849448dcb0b0231920f0c48508fe243c6eb861b0ce218043398761121a07c41618d6b0b8e1d4c2e581e1122a1cb42088aca922b15346d38542921f20fc22a88c5090e11e466d890d0ec207c42e385cb03c2) (q (ReplayFast.packedGroup 6 0x25c9d6861d01ba3e944858751252e54826bdcd7b038926b6081810713591c0638085949be706d40d781f296531d746f943658bde4aca1b1cb5b06c62d6c594836514a5465e17b80ed132d45ee8cb8f44935b01e44d681b7018239b20a2c03f0289404e2658b8a825304a480951639c1e19ca8a5cb190123116c0484f0d80f2054a210c77d0da90de68d2842122f611fc786436386f20d8a228cb5708a2297a337c6230ca21c8433751459ae611b2838d50b29e53f465fd86ad1f9b04b40948fcd05e531961b38d60953f31947ed8f650642423a1aac355153d2cb60a783571659306618d8c189b63078436b409b9b623bac04d909e9b6336c424b84991de536c685f849b1de1306618490708cdb4514336498d9fba363c848409188b202423bccb2525322942048c779012222da3f3d0190fce3b423bccdb1183219548a587791832263422991af07a536c68e4898d08a6458c63e898d81223bbc36490b48123116422991c90fd602448b18747131902468e487eb18320244a3791bf08a631f42ed89d7144a09ac13893db1b6225ac7e851c9a3f230628dfd1f9280546be9ed94c4a35b1cb4ab4499da10214bc7b241139fb63d94184906e812330641c683890bb646b40458091249a08440898c570bf24c1c4ce9520a35b0e341c485db1a5a114c9d651a981da264a6b9c6591ae5468e01692e303892766793848722a1275e4eb84d909ae2762632cc651e8a0c5c7b851a18e5a4d928cbc31f1fd14626183831d1fe531866308f6a857b42747f190b9134e3daa0e7c1cf2aae0af28c0c77d0ce53d567aa8fdc983311648c049c3824a30624cec99d044e2f924dec9c5138626f28c0d01b1e692a1e7b5832121710d8e1b18a868e3b242438e4eeda3123bb48c08ef29ddb125423d8eeca3133bbc8558489216d460623e90ae9a5b1a8c26d888a944b2894696517ba34a3c226dcc3f51b713ed689f8f39032e3ed28b1c02d038a4b8c8b0d3db1a09408e8408fdb204608fa4c6c98d0225305e68f8c16a2bf468ca795145a28a4d5c779514b98ae044a8a2c4812289451e3b88588a28b12247754c1787a2305ca3650b1a12e3d9c29c9090927f548454595248b2317ec49f45038a061642811d2cb211d07c626e81f0a037530c9a5501790a21312769c91d0589383e31187271c1d3b3e1738fd89d9b17bcac64c25a14642c42418ef49347268c612901b090e3b32612c47f09063b4a4d1cecf202e1264811459f844a3092292c1051345141618b850487b714941ed458b8b3e162a00bd13d002d0dd6264837485cf00fc17349658b4625924a9d41912a50e563008394919f44f44674a5981c229624d5c77f135544f6a98801ca277024c0468095003a00aa31ec23b0c79003620c800c852316bc148443d87b210f289bc77124d92ae616d8ab8a25b3d948408fdb134e423a895c4cf09b24f74559856f18a132be18d831d1f212c660218caf012d0d9e1b38b18a0cf1584a904e15aa42524ca924d758a4e385263dcd7518f541068339040a247286c5f44e158a5a385288ad0a31fbe0c847b4511397e6505a477c6ad11dd068e0fb81a2a1fb0c741838ff4a1af125c85a4f41869648fc4894bf19e82088c1a3484d86ea45b479c848322b10dd61ba8bf08fd71fac77992d11ddd1fae3f5909d093642da3f5c495091e428215bc7eb109a0ada85ecc0d210d0ade15b9351051a117c33150a99d1e09cc8015067a0ce122c2489108a0f3151c2165075a006363c881506b86e230ca55fc36b06d22afa833d11b2206125c88c4c0da11a1234840476997721da42498f0895372a6c606506589024452820d125220e123488c5013825a07ca773d0872102123c77347699772441a378c7690d7a1bc273dc6350ecd397633b855e9bf3397473d904104d23f92218c545130e4c4200fc76d003e10c25f8d01317e237e2831d49129c540e61bb94ce95632ac43b35029847601f40328ba100cd3f4ea128ba4879b2d741e68b4e99d32dcc6744909826a242216fd02905be2e0a7e3c97514c5399627c8fdb1caa09b47e347ff9fba1ffc81c48ef8d5604ca27cc4f911de09cc1388e64967702c42374b3796762cdc7e9425d80ce0972738c3e31cdb02f405f802a9cbb39c473682651cb916ce2d98b56a06b40d4532505f82ce250a2d5c5ab1691414e2bb8a5c95a3264ca1c43cd879a2b42823c7590e6940de2d68a74a06b29d41e68a42a0530f2c1e48ae4a03b14e4292912e933b0fd44ce491992320f9231ec07d0c79405691188b0a02745645f88f289fef06342c94bd583ce2f523efc0c10fbe06f2792c0bd017e3c920c3c3b7030e2bfc1d94f2587ea244c01581f3025a0d3a76cc02107a50dd6249847909163c921b3c14f06ea0d9c1b78aaa86eb0dd45ad4a8b82c63b621bac37906ea2a2a5dccbb92232123c7894ff1a102421423f908a9fd73f8c84e8f6b210e34747e9cfe3207e099c8434fcf9fbe428c18590729f9b0fcc0f94e77917e39da7e4d087210a11dc8404fa580f2261c2a443db80620f6a7bcc52d29393db633b89130c693d7e221802a9eb311c479a4f1b9e3612248d046358c6a1bb27aacf670642425a7a7c03f1e893b9630991e09c833b942f5907a999305c40b98e4097e733245f983171f713d06374834a9e7f07ac8da82c49e6702bca9f4f2b889e524a78bc019280a) (ReplayFast.packedGroup 6 0x26f455984d5158d038e07180e69f9b1dbc6cd8bf488471d442114fa5a24640ea12bc0c10382469c8ce814b2812095c4d049799b1e25e220ec74f08393c8e63c88a09db34a1451f4d238a1649f476c8fd4963f2c7c2af49b5936a348a6f3d0e909063c12605cde71e452fd66058bf49c770c6c18e8faa92af0044a1f45b58b6a255c47f4a918ace15d454845b59c7616d27bac9170e653dce80590d1061644d27a1d3af011e1ad49ef43af83e60ebc61d4dd992260d3a359c6fd0d650ece1d983b10e9a37623fed0111b1e44c23d9c7b30ff924ae374892a9d574714a4b49578a4e14a44ab901e84df20041374e3b8a4e14a489a4d838e9e360a71ad1c329e51ff63fe91670a2e45e22dad1490a5a44c22d0c5a10b6a2c226c1c7570eba2ac25fbcbf70a1d319650e84e697ef286c81d48ff97ee23fa097c12f201930ce75e84831f2d061e0c38c1b85e603b44aa4187876e061c0f280ed18c917f6a6185fc982700ec7684c0ba312306a5fbd0fd20620c0c8794b1f8eae1d743af8ab0916f3f3417a463b8c76182a3b7c8b70edd283658f8a0c979f23cc8f388c6916f22dc815831f1ea1197632e9210977b2d6c546837717ed29ee5de8bcf06e229ea1abcd8306ae0dc45b3435f9c763aac24e8e3486b30fc41fb82c91ac10d4e1ac835f06d60d4c609435986be302c1ac8c3297db27b405d8ade86bf2d6c5fc835f17d93cc6798831906023dd2798cf9f05fe436278cce9701e63c62796c03f006a391a794c9170e6126a605589a89d53126c7544d8394c229cc1ac8a5e982f02cc60b45358a6a3e146c18f909cdf39bc794849909364492794cf15092e3c4a78fc6ff07b93c2656a80bb13c53c0e93b8a1b16753bee78f8f19226612748984a3197fa28c275fc307063e3dca52aca551d7e125c832407f829206ac03f802a94ab4424892847f222d0d8e7c28309218d0d5652a835506c53b5636686cf0c153afe8838485220139be8849107093a3c22732ce9506423912731cfef0602407a727d0c71ffa0c2c8854a5594aa0d8a6c2c27104ee396a6bad11b22321274787414fa036053a591c4fd0aaa45120e2d3bd1645053e0a781c508aa176c225925b142236140bc8b2306ce05e48468e73210e3f6c333903d09b647726aace8f02de3e22664d08d2102125c84541c5829e104c1b38d550c4218740e284e518fa44b46648b33241907160a784131aea084c088923d022a071406c912d097233226bacc7d217935560a7841306ce1d1c324929d0c6e361422e908d2102137c906848124224212664d07f231e408a5f5ccc917d5334e8d880c6994311fc857425d8c7a0972632c12905e930566c790f697c332848644a09889e28225dcd18f1772319484b468f8ece262c3474b2d93264f2a27ccfe31cf209d4843417982f2399427c8e4e81ef03dc5f090869423187c94e47ab8ece18ec37646cba8461172362c0792305167636585e10d8905063d5814086df0804669427d80ba09f216cc57713650ad618e90f8829f055ca9295210b3a29c452f8a51029e1d1c15a901b1cca4a741b7861d0c3e140427e8a11165a29d215ad5252a4216745388a5114be29bc0a789b309ba0b646aa929d06de186c30e84e909fa29b45088a750b3622e460a8a650e82398c15a8a42942329cc35e8a109aab1674528814f1cc91676a91859d2a7a2d6a2ced5252a42053c69a87471aaa15dc6ba901b1d7e406c2bb814f176e39bc1b784fd1752167433491249cdf19a47374d75829e27c49d492b09aab5494a90814f1a6a1d1c6aa901b1aea3afe732929d06de187430f850109fa2cb62a690410e6e13848e88b2c9aeb2ebc95a8bb10d7a3afc8944d55829e34d44f6807b05b239ca596c46d1111296e270953494ab2cb452d835914a92cb61b88b2c994344741859002990721443bcc4e103ad0dbe8e191ab0ab615743209020829f1de40a78a7306de297a63dc3011fb131be6508ffa98cb0c5c7ee4c3b82520bda5dcd18f20fd0d560a7836f06a91da63b48bb922052c7e26d8d54945f214425f440599a610149c68c82945b35d463d4a298aa21f8a4ecd0d506123e6245bc31d14591dbe58f900e8d1722dc345876e916b28a44df856f145d213689586a28edf22d48b284951e510dd61ba884d0ede2762616cefb06163cb2580d16906164382555cf431e063b52137c26f160106360c68b3a954b2a9455585670ade29a2555caab0ad230ca552cc3b154a15d46164c0da2ce0c2c86f4b199d7a11f47cb49ad866e0e8c0f9494b929625e618e89578606438a4a5d01f060e3fba485c52d0a3244ba479c8f312f11f9e63787e68edf1264798471f954a15ac555458782f6161a083d1530e3a252a048c0c1036e5682045c0910116041c58c408b98ca242c2c8943901222c64045845b0e8e4d2c632876f12161c7c914845900863e944d689571b0a176ca92495792ae0e2454f8feb06c630324abc957019202a4562476f83ca040c3b74fa58122116c632890b0e3e114c021806511e225ac04b93ad01ba255c62a8751252e53ca632c3f107ee0fd40e28c64921702448a581031216116c38f85910e8e114c22c91a50c3a1924769901724221b4c7d293650efe1c8c4c551a58122452c0458459135a15327d2c1c5071a0d9c7e44c6587163192485c09108b6114c22c804328360194478929d12d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df2137c9ed05b62eb2078c17102e6392a05ad01b01e202d476681e10ce61994137877f08220774157861b002d0abe9e084a884df02d407880c71d9a19cc00e951704de1df4ac588fd09be1afc51f881684df1144078c0f1177602d40638ecd03c219cc00e826f0efa1cccac588fd09be1afc37f8a3f1b362612137c0f1016a2eec0f0867304de1dfc326808f08220abc0ee81e1003a24bc8fc8a0918123f3235fc6251ee919365dd8381072e49fc8c681d91b36370493b801127a509be05a80f104de0e1c0a8864d0a7a470ca90464d816a03c413780c703c2186c8fc827f07ce233c2d0ceb5102d09be5dd81e10ce646346cd808f1166186c1f389cb24ee1d3c0f194f51d6a2ee2078d01b01e2493c13784508b130bd4179812d24ed12a65ad8a0b0ee619342bb8a45152a162453b426f8ce603c413782852ad109be07881e10ce623cc637838105ea0bcc096934d24ed03c613787f50b4232ac2d0826f0c4e19c48d9801307ce02d40f080f1050a189c8d9801307ce07843398a1b09522b1c690933b05ed03c654b838705ea4ae40788b2f2a061a4c35f8bca958f09241a381eb1a4129066a48f509437092475a8ae68b4309bc3fa854c84df1684520826f16b62d4c2ba8a5e939721cc3388ecd003a32647a8828a84df1894520842d002619c41f380b503c219cc33288f318de272c5fb82f505ee466c7a88a1b24ee1df413781e51a42470c75a8f22948318947668673003a43042288ecd003a189433990c1085619c432a887303c223cc2a38131158e290462945a18b421534655d51712f3454c5a948fd8efa23f22d0c0b511e631bc1c385a10ce61df47a8934a8b431534131934d11e607843398bf7118e168417b9503025a374c80845a1aa26286c13785a120211ac6655897e85770aeca6640b58ce602d44bc81b100963424a5d81e129b24d8c6cd91bd0846510c00e86b10c4a2b1c5208a2517ea1142358c0b512f219cc35881b129761142358c0b512f2012c0f0867329b246f4a21924b26c6366c8c681b1009634240a980c501465094474801d070e1ac4288854292f319cc9b480b512f2510c479845092f334240f086731b5a0bda26cc97909ae13644f7497993da136c5d640b5a03619cc7cf81c1016a4da422840b584c619cc9b7841d234e46749258bbb003a463447f8387069e09241278eb5266201d440180b51b42540c7e78533210902d603a85130296052401580b50caa19c4312908512f20c1e1838fd89f3f19cc0e081e11b3636b69a69362930b302c4c289a2953709243db43c1878224741614a0f9536136450744a989522b9a4fcc9f916b531be63789cb9f3e36b44e58f4a9b5b0c4c1888f5698df31bc657ccaf20120c7c7a444a9950212a215ac2b51b5a0c4c18b900e898f113c2634ffba53a05e215acdad056a400a60acc151ff52b9e573907e9f3f0c5418783171f3d448e954912c9e4734b47914f319e624ae21a4c349068e44663a783e897972b247c8425184a20d32573cae71ee20c4484b4ae786260c647b34a8197962a024fcca7b06ee29da47dcae706ee2912254ca8113f223ec254507fa0fe423c18f8f6497af04a417848c99192156a2dcc5b917ad0ffe3a083fea0233e6c8088321229102d60c080b4a09f0bcc7a8c3f506721942791caa3111629f43408f23209d318e25f8a2498a728943b74a4181c621442614a359ed642e47f183211ea1289e51a856f144e136c2678c62944f29042668a26946b28d426d84cf18a528d651a84cd14413d467b590b91cf23f8c81f861702de24b20d4c55b0aba1d3c0d440379ea200dc01e8ed09ea33d4401c8ec0a1831df47ba4717a1821c5a563c01d08922b1c2735117824e2db2697c5d51a5e175a880c289011543f66a38d3a85c70aa42fd82e2a1c31c7450643a586720e943b350df81c6131286ccf93064244d2548ca9116b526861f982f0930b0c7418189848d630fd40b489a08c7f18fc35850d594fa1a8c169888a9ba746ec13741d381c6074c26048bb98da374c45d50d3812a022a864c4090f052efe1688bbea08b44540478fce9d07150c82685109cff363c6164e5b9d5a0c2c7414c8180ba4774ab28bdb8bba55243cb43af875e0e1a4e0cfe9208a09a473f45678ace270203fc1b100fd134e15f84d305812f5e2d28c8081eb394407a8ec494fb2f5c5ed8a7d150509b613682651cb5039e2b8857501cd43060cd819d1d8142f639087271cd541369d3854c9ef709046c78cb69ba708244504c0989862892177c6e905de41349404bc1995651b24ecc9d906360c0c7bd41418282020a34bc7410d2d2ba61e082be94fb15ac2bb8a7c94172d6c5e08ae91812451c505490b9216374a842d0a309324302832c54d0a86049c934503d8a26054466545838b0646e21e8c7c107a21ce2818c035007e38fa815c56304c1408e19a9476860b0c1460c8fd8a04342447b390970a72263280fd1d7155204840918dbe8b4316847f24801a3521b5a2d0c31d1b1e428a137c8010b4209ba775cec51b1e3baa364c6c925aa42d2364c6c91dd6122c777500d9a522f141c34d4d857e07940f58d4c9fdf02b41e943af92ae054c4898125069d07a619b8339075e07a40f94feb860a3d427eacd8f22cd3b2e84c91e70a89302e76591991ee6120c605830b21a52b1e07184c6937b3e8c6c78f5081cf) (ReplayFast.packedGroup 6 0x2b3c7088e2f0c1a2f8c90a8dd711ca00ac6ca88df1b5a4c3c38e85c90b6642d2717c38708aa113c7804e1187ca082c1ef84e50c1a4a5c5f18dd70e9e23941a78d9587be0f941768e6c97fb13945b7c54d2a492dae338865519052da686c900a8193555406445ef814e4e0a064c0c9014e5542159c5ef0be6370a151c2a305661d9a036c06d02d52d2e23d90ac8c833654130864121f92cf619a88b6815f0cdc057494197ca05a4057c0af03e5236e2bb93f690e30b1c5fe47598eb2236c971484b96962e0c1688bb48e971d2c5bf484785a22df23e2c58d0d2616942518847109621bc3e2887126722cf41688b6e8b4b16bc2d243c387860f245b4469392822b520cac69316d606522f5ce2f0bd63a126f0c4e52a49374e0168b77172a307c1688b409b63235c2c6876e9b5b235c6d1c58d229d366e2c8943897af09e491447318ea21d6439847f187422f5a136c26d0fe136163be87309acb2f94a0484468def1bdc9e84d49821a026c7f78816977f2fe45df8c049283250457046bb8d76535c5ae493d927a2e52381c703246901be111806f00552dee5bd82f49a7f441c4758f8c925317bc49440af815e0eac69f8c3a961b4e1458643cd8c22553a16fc2df079934ee7ee90910ffe3082680c04d01912dee07689a096272d3c58982d716b12dae5b483c315a91a8678d86a08cdf1d5c3a6866e96c3185c8ee4b559d0a397c1858eb6969b0cd493d45a58b4a2e9258fc6731d9a3dd22c6c58d20262eb24ecc9d91fe63fac8074a19a05e3efc18490f0841308245a64a09841228240ff8a1885cf4284861907b05ce3dba558d0a118423f9a553c44f2acd23fe5fa88ff091623f2365c96b0d95287e09f88b0941308245a68aa6917f122c850487196d22dd49928b7a8b1f163c23747ab9cee22fc72c82651cd1188e24b84811f5d0b2e01085011cb90b1e9d682ca83e3406c14482c7203600740f886231be21cb4393827f0c8a1eac43886d7279218043558be5163e076c68048719be2188c00e86cd125e2c9c11282c116aa492c3e5c0c706e91eae0f886231b62406c163864503e200746f886cd164e117439387ab0e4209fc4978a1f16a91eae6f887210e4e0fc41c081e1125e1eaa31dc3031ec515563118db083e30b1c0f8958b0ce5144601688711d6913fe124939a83e319cc05a872b0a2213fc00e901b0c8e191448b827f0cca0d441c38a0903e1144627f8673016a41342a1872b2036191c322827f070e1f2c5f2851089ff0074339901b058e191c322891708ba0fc41c0877f2a4a02d400e8543183213fc2aa863a8f973d443e54a09803a00b475a8db90cae0b024d5cb6b13e1252e38e8b6091fb252c7b942c791fa188c6d8867311fa1c9c311801d0d9a282455894bb25920e1c766867107ce077406389ab164e0b1c2d04ab19562348e2738a1d2a412ac61c38a098ce623f436687210e4e1cb4311901b003a0fc41c093c108220774497801d1cf62ac432a8a0899b700b475a83f70ecd26ae1fa833d1c1d23f64d588fd27824f1247ec8fd2a4926ae33980b50e4a1cac47e89ab09be4f0496481e11a46031c3d98ed92a26205a4d5d4f311fb19cc47e89ab09be52ec1c381e103b2083c2a68d7907a64b343da8e82935723f405a83870a86413433984e7143a186c288c72b03c221cc33883e70a221954a128d3b07b923f6289867320360e0492593c11356031c47e854d0a8641949d7952109fe098c7758451208a12646ff4c199d9a078443986ed1a8d23f6339901b016a492c063877f13564f041c083f10a26098c00e802d1a8e25545cb854d1af217b42a186af0c6a191c13f894f119e195447e8cdb1fad2e5e5dd854c96d74eac5d94b2b96562eba5aaceb5111d2d361038da295ff3d9c60c8fdc9343268457f484fa3b62d4459c8b55109e2d325b0cb611fbe3da48e0907296c330846a48fe88c77194431d4a1f943e0b125a9cb61172e2e645a9897516d535266108ecf1e8934ee384833923d131e663c8a488a3f147c8824d21a2160c2c8634c518b7e170c2e28c5089f313e46c290a899b7268c40b8d8f1cfe03cc72d4caba6d20542653c04b02a5326687d90050606432a587cfe321260c6c7b54b0b8a8236822dcc5b916162c3c2d18b0891f723ec5ad4a8f97d62a3a3a9c75308b931b6875913f0606409a05cc0b9223d314e3ce8009010530ce6198f92931f0bf487b48e9931e23a2371c1e70dc51a5628d869498974f6463745b98b5e16e261ec8351e05309e3be8732981344f476942bb8cb60aea4d8c227136108961128d6487470e8c708425f8416097a5fbc20b1e492f2e0728f16965f518465347a383f21e8a563c1af20291f7e10587de94f31c946f04973844a3be245dc22319b51ea628d87a88e33089c64c46e383b225ca268c3cb0e31043e311810e83e353cc50e84d101cf4f7407381f089a331b445d867f14f21b8c55b8571156507c694781f109a12a76322860a94f32ab46238577189529de5c194f9176928fe6378dc1231906765a589f305a62ed20cdc773033a066c75d4a1b858a309c0f29280941734ec8e78016939724dc0df49b98e9e4ab20a4c14b029200aa38bc7171f6926160de817f030a144247ed50116b11dce7c190fb03323c1a35fca79153a0b4c4dc45a58b4a2b7a326cc3d14c912a601682c11d690abe4f68bad05b6)) (q (ReplayFast.packedGroup 6 0x3fe456fc619294923de56a8ff908b223dc87142cf859e2b767438ad78502022a167cad721ea41f416790e315b643b456a8ff920fa09cc87183a70fb21e7430c8033089e439402e942923ba433c07581f095b7122c87942cf95aa3fe4139803308aa0b3c876844b21de03e48728ad98aa201748ee8bdb01012b5e56690e308aa43b424890f295ab2b546928f0495ab1fd4871849921e52b4eab2805d21c92b3624b90f2957f0a1491645cd82de14bc2e64ab188b2438a53dcf5515a645ea521cebf25da3e424fcc9f914f60dac1b48a82942729a45098abf20d5284e5ad837717f1272671a8386898f1584a7944c3898e130a471c0fd11c628224d7cc2905963d7a4a5ce3b16d1237e02d826911bd22de45b880d2136125c85648b79562409431183091432439c23f8da68d83508445b46238d82188c7d384851f4124ce8a9894a91c30e1c499838c916f3ccc0dd4763a0c639ba34cc0c120be469a211c75d0ec6108c7078a12857726bc15d87668cf319fc3408bd0812b025406444698c4a07c20f4c1e9116d10fe234843e866345fc5f2426d84da484a0ffca4303fe2b8a16ac42f0ab507fea6d8ae303fe15bc56d41ff95c62b849e08ad505aa10fc56b833103fd10fe26f843b087e4db426241ff86ee080433f858303fe2b9499189c88b0719fc26688e086634f045708ad50d260b6c16b89c907062b320ffc0d503fe133419842d595c22b8c52182d50b062b5c01687510cf24af44e484cf03fe03549e08ad506630ddc19884ad9142208c3d28855095a03f22c1c4690b050b5656f857305a9160e56d8ae30ade290a234c4df0876160a16acc550406307456c8ae10eee00b433c875d12c22b9416a8add0d32496423445838ea2160a633c08b029d315626b8ae0983b15b456d4aaf8caa2aba60dd30d011604425fec08b02291b8e08286e31b7d1c9695e952084bb1c9412e80450096084408680530e8e315c458472584ba2ff41f880450096534c1089279120a014c00880c902a214fc6e2425d808a0fc412e80c9234237c212ecbfd071219cc0a88011008a012c0e183f129a6084493c890500a6004c9b2877f07ae1cb4392919704ba2f941a786e507a64b347414bfd808a492c0a58bfd18330fc436a80c897fb012c0a5804502220e2422793ad16f71394a79468fa0aa319c82b42959ae61a3a12cc29505a209625a9c6170c32442a53ec35708a129068ad9151090a456250fc4971c45284e3a89046935b434c985496f829606ec027854492c713f44b185d90eae490a4aac7670672255246fc033142511162228560828300c40a0425b867a096a431d279021a03744b6484f81b625ba343c04f18a90ebe6e38a7d059a222a10fc1b7203d0326064826301d60ebc316827f022249e42648455043e186c43991f90ce6078460f84e5089e13845bd838126ca492c1eb8c19011e05442a786870a26213c4d18e7f1b1e436c6408e5a8edf0524a79421f81920ebc088927929a61dbc108838103e6036406d886309ca087c0a4952490c70ebca6992790ede08440f980c9022211540a884e5089e54843438a1e8edf0e1c1d7811125de2a9a329c65f0549107677a83b58936428a1d7c0c90096194c060827f0ede2e8430683b51b6623a433980bd029210749b283ae876b1dbc3068ba104fe032432980c1009636cc474820b017a53844d88e6d0292241439b82a1076a049c4d28647085a218c3d98b5290c72ca41a7476f8192194c060804b020a042c80f86e303e602f44898677070e493ca9046539862032215ec693026e32f2064c2bd0222032432987ef022249e410884110e9e113c8334731904e295a329d2ef057b032413f82850c8e194c15e87310ce64d944d680c123f2078464188de8e63032415e82850ca619cc9b2934b08aa113c1c393ad122253cc52088f2857b194c064827f050a1dbc9b28731070e1fbc4d68bfd057a218c2c647ef954e0e1a3b7c653019209fc14287ef0ede0e044d68bfd057a098c2c68acf04160b7c8104bfd8896559a4d6c02d183e36c4431c8632a411dbe3f7865301920a141c395610b1a1dbc22847ef8ca6191c22a8b472a49194e272958f0192084c2728be30fbe032432386450fde084c272860d249e09fc14283a9009e194c16f90b11ece3f7484b83211a751fbe060877d1e51194e927838309ca0b7c46b876f1b2e12345b445c996fa1fbc5d640c9850a098c064811109ca113c2708455135a2dec1c0840903860f5c60d86530e0617242284b7baace0e1a4d6c2850192044422a844f09ca098c339870308a217244b9c2c72a41172607585c891cb2b2c38e4653a5ea54922e4d51f0ca5159622a854c81930324ab0840907020a1495e8565242e172460d83d504662dea2e4cda308a1159622a8bfc81931914323827f050a098c2e493230aca2e84064820b017e02f41ec94e1159e239481d89a520f2152c4638dd3111d23966d6871d0b6628d2064c5650c1a2e84991838701922dbc58b8ba1009e52cc22582c7085a2bc45f4854691bf163451a40c987ba2c5c06483b9069e013c1f389730eba25fc0eb8dad15891596991838708aa0414085844f09c24eb446f80bf017a0f646f9933512260cdc19f8c1d1a8e159246fc387275a0f744d6856525ea53ca2b2c0eb0e0624442b286528b930e1c13f828507be0f9410580bf017a) (ReplayFast.packedGroup 6 0x116c34445a58e263d74140827f1c9a16947c8471384c61c5c225871308b23eb441e8e4d0b4a017c3cf8f91050a3dc47ab80f90066020238bcfab0e2e3eb402f87190f2e1f443998e4d050e3dc410d8f568e67098c01a808101f23dc238cc63100be098c3c387dd0f160a5c7d982ab12fe3d846598f708e2f345c22986899c9a16947c880c903e116960b985a50d111c4e0a1844b1f661e2c7d646898d123d5c7dc826300e63dc407c89b31636044430c8fab079b0f349c446899f7201cc13d8f711eba00b407c89b30222307c9eb8a5d055a3d822d2c2630c3611542278fab1f5a00d402e94290f2e1e7c3ee88310b4a09ec7b88f5d0c6232cc1f38f608b4b3eac7ab8a2d013d157e38b81fe8a6716940ff438fa38e1c643db4385838207fa1acc04b01890b2e24b8ca083cf0b2c3ab875d0cc6253a0efc1df016e0e14363824103ce157c6928cb700820d646bf8d5f1aee14cca3187d708fe22546b785c725a61c4c6b143599622079c1ac83851b5e02dc3638d8d1c4a1d543ad873328a219cc6ac8e1f0e220e3a1acc3f707e217241c280b71a4a1d540f3875b0e661b1c2d6835916b90e3e03e83f307ee0ab41c78bc68abf098c91b826301161a220efc75503be17621c2d43d08b207b43aa81df0ebe11548dc838523ea53ca1c2c1ed03be11543aa91b907ea1d7c1fb83f10a7a157c5658d611a6e283c6b8435987e60fc45b989b483cf51040f383f507e20e141ac90d303ce053a1acc1e7283e0d620f3c3f52132079c06082630eaa077c3af804b113a17644ab942b1cba53ca0f3d45103ce0fc40db8918913b144c2a08f7a8cf34da47e94641858e0d821d8c0dd17f906e6a108edb03710d8e02791bc857702ac15d427d83063d0c1d8421988aa113c27090d301d609f410c908084fb0d8c289844f21a603ac320827c879b0cf4339427d9b1e39547ff827d20110d8e86984e106c6144c22790d301d619e41e6908d1fb639cc84186132a9d0f3607590d309c2113c22a82190a2619e46c78e551ffe0f348034679a1a61906131814e86c71874a468363086f098c7fd43638a26363c800847f200908667fe8e8b21fe09cc019805d0432477404085dd16a6184c3cb91090f0e523421b854f0aa24414a418aef06c5158e0eb8752888703241c6440f8efe103a1c5ce9506163a0219ec33d0e5603043a6874f03c247e41c58563089641342a68e0b0b2e3a0c2218e6d1b65158e2b1833d0e9e1df4869860d20cd158e332833d0e9e1d343aa877f0e561df40f091f90c36406c0608b6b0716434c064934b08aa0414085854d1a72382c2cb8dbf1d061a642b186930b4a19e22b1d1f917b63fc21c5d0d30222113c22a927929a615842cb8e82867b434c1c5811121a60e2c80d81e123f21904064934b0c360cf43028563163d1906869921f17aa113c22a8e091d050e2e1c583f507e20e1c80d838b0c364d2c3028b1f067a434c69b856385162eec22a92f487170cf480d90d301922b0a19ec1e1113a1ccc11d807d0c72088c30d90d30c160cf469c838b0c82115400c80db25ea12e4a638562871708ec03e8d3902222e8430688e90c810cf630d82230c72182c32a889d047601f449787670e664af486986eb0e324a7413d885304920cf422a811118622394488433da5ea3a0c61894d30b2d096e19e8ced04b60e2c9f481c297b74d9483146799546172465e858d2a4615dc33c81a696d34d941c6440f8422103a572d0d320362626a1e80c883d326240f44ae383ee07ec5324ae1831649da12dc7570e9e18f412d4add932a029c19b8f4286b7360c2ad435987e20fd41ad835895b7184c46f4ad5905e5162566c61f28912ac613991dc828f09d418a814686ff0c941bf48f78c2e00cc18b827504610b3e3968df084d309a447b90e484d30b3c8248ab11d0e016c56a8ff904d200cc56e8acd21da2b6c871861f15c202043cb87990f0e1f4c3c585cb21d243bc29e8da1258e43d4a278f0495c32ac47438acd21da03e483e4ab195622b6e5668adb21d92b7656e8f810a5643ca56ed07d059e412456a8ff904ca2b746c790e295bb112c56a8ff91f0200f456690ed059e4124872863100be41f41328d8f21c62b8430990f508b23a1c07c80810f2e1e1c3ee878b196643a456e906895c32b547fc8acd21da439483e82cf209209946c790e300be2b4c22c8e8695a703e48ee4acda0fa2b3422d8e86959b0b3c8248ad321ea016c5664ad3859e41245698ae105560ab49eb906895c30b3c8248ad51ff21154871821b0fa21f74132829715c12b4e56991f91bcd2b7641a80b327364f4a569c45521c50b3e83e8ad51ff20b3c7828ad71d0e09cc56e90e315a61f64a2790f508aa43b423e91f921d12b4e83e82cf1e0a2b5c74380f315aa3fe4139879d15a62b7422590e295bb41f41678f0515ae3a1c0798ad51ff209cc1d387d90f3a123c8768add15c3113c8724add80ba5592167cadd059e41f447b8ae121c92b3656a8ff904e6184c8ee80f921da115456690e295c3017456a8ff904e600cc57090e308aa43b407c91dd01021774309879721ea1e1c0a18435094e43a2570cad51ff209cc30c83a723ba1f64075882f018e2b840db8f8091ef113c22590ed15b6438a167cad5059e23cc7c0907d15aa3fe447b8e8704e650543ec879d105e2b84871844b21ca017444b4ae195aa))) (q (q (ReplayFast.packedGroup 6 0x4944311400581ba04345eb8233109e1d6435c89890712096c0e782e3064a1d9caaa802d009e1c747b18f690d3e00125b6c6d529fa02525afc30918d12d763318db896a70a2c0a749bb805a0b0c75a49a18e6e3c7c397417d82fa3eec04a430d9b722682013c30d004e02541848268804f0c2c01343db9cf242e47b58fe32166185c1ed448f9376123c24d905a93773b7c2468edc80fb01f44dd4a0980fa28223abc07d0ead2cbe03e8f0c95bb01f456e444380fa110a4d4c07d13511b8e03e86e286b701f41ad429580fa0a5234cc07d0d31087e03e821e854701f4151495580fa2552057c07d015d07a603e81e8928301f44a046c580fa1b12431c07d10c5200603e88008fe301f43f84b2d80fa384a1d2c07d07492c8e03e90bc80ff01f403f425780fa095a0c3c07d030d2b4603e8ad091d301f44744b1f80fa2c8a58cc07d187504a603e812891cb01f4472466f80fa19ba588c07d1be52c3603e8d7295fb01f48a24ad980fa46a255ec07d22c510c603e8430941f01f46a349db80fa359a4e8c07d1ca50ea603e83a884bf01f412f49cf80fa36fa4cbc07d1791019e03e80668ca301f4328496d80fa25b24cac07d132d264e03e8994932301f44c9498b80fa2642482c07d1209261e03e898692fb01f44be407980fa01e23b3c07d0ecd07ce03e81f292bb434c94d40ef81de13f49ad46af88ae053a076d27d00fa03b43574957862a3dda46ec3170129167e2cf9342895b081416d867f01aa12b446e475f9dd2126c848475b923a4b8a3aac07d1cd61c8c95a473385ba0f3202bc42b00ad1c1610984e5076116f62d8895c870b16f41c246c780fa262a2cbc1330b2e546a26bc52d0a5e0252253c93703790fd628b8c2083db255c8b7847f22e503261fa8f9308aa3e640648f9d03da11ec7cb41ed87ea3e4c0f68ebd01923e7425384951f31129e1fa84551f2507b60f6836287eb03247ce84971f350fc613d929c83db3d9c0648f9d005a434c72383f11e960fd47c9849b1d7a556c0f68f830976307c0b98cbc87eb434c72383f10fea3d2a1f8c0c91f3a184c075807307e21ccc2278f9487e301f40648f9d1f3204443068ba108f612347cb8f932966474c38241f980662b62064c3f503f211540648f831f263d9c1f88ccb094d0fc60fc84551f264d2c339865507e107e61fa8f67005a03047cc84d71f2e11dc7c981f9018e27449f395830b19135e0a18f9309163e6a253c3f71846510c7a543f7a88631ba1facebd07ea3e64507848f02863e4a1fad1f908aa30ca1f8cf9708fe135a064c07d03e2434c7c9867323f23e5c23f84d70192129c7b3425980a63702120c421237107b613d922883bf185c19089da8133184c496407d80fa115403e844b013207b43af83f707e2116469b8561142d066e0cd89cf18f10266a178cc480fb09040ef83f707e201f404c80b7157a3ad203ec2410eaa1d6c12081df016e1b1ca37825919ea01f4679425987e20fdc65e825902da01f464a425987e20fdc65e816f192d01f61f883f7197a01f41fa832704b22d7a120c1df048233c401f8afd19821b1c04c8d5f1a361d6c6bf946f1ac2185429c944b28a6324a3adc285283d077e0ef875b19822bf612084991aed1d6e0ef8755957a1d6c3aa875f07e2336a55ed0d3157914360b6850c95df0b1c7d24ae181c61302569c53b2a192a76a0e80131a6528c602693fa943f40749484097a1a6025a507cb191f31129e9a684a70ce51cfe14286211d9a192239dc73b0e7d282630589170ca21cd24edc03d173650cc62987d893970c5413a94329377078c0ed81eb02520cdc93b82f08eaf524c2ad91c316da1574545874f0eae029405381db0782372a28cc51922710aee0608ae083df07bc15d432980a60ca24dac03509ed255e2468a1e8a0717ec281452583be149248fc1df123d1b9e329930e8b1f1df415c44458dce1112104ca090b9e0822058c0b10b1d1c1e0d881df13b50e8e38383a292874b7c806425f8446097a1f9c3f3146110168f784048cb319648e542ef8c120bba0e9c04303a501fe025807e91d318a459648e58416250a44ec105165d0f0689e83c08f1703044e545038be6140a3b9c601209d16960ef901e860b0eec182450d8632143226bc72d1f35132e58684d709962bf21e6c647153907e60f0867303ae4dec2c6419b83ee07e40fd89ba832f066c3b98f13032e3e3210dc0dd1811075e312814310a2075a04ac3cd1f5602547e184971f81025604a821b0b4a053a04ad01b1a2e02541e681f0894f4d948d143cd913a0f343c5821b1c9a112c7d6805d08aa3ee47b880f907fa3d5c0198ad3010217743cb8787086a129c8fc8fb2913b0f343c5844b1f5a11547dc821b1c9a3dc444e83fd1ead227602e8b8d15a50f3610d8e4d1f2205cc22a8fb91ee2227408883cd1f861a44538489d88aa3ee410d8e4d1ee203e47c8817313651e2e10d8e4d1c3a3d5c1398f708e670174558471984c6022a10dc21b28de3d5a10dc08b08b23eac22d8fb904c60a047b88f5d04361f443c387dd0e32114c7d6805f0c621e2c6598fb3106a3d8238cc4591f563dc41408f5d04361f443ee826327361c647e187331d864f5c7b082ad052e114c7d6473388b23eac22d848f1f711c6622c8fab08b612347dc4717808646f2389c2fd04d11a26258948c8b4b345c2d28fb908aa) (ReplayFast.packedGroup 6 0x12601788c311b210e420d8891033200ec2e285c1009215e42008af88af3106c4488199007617042e1843f08022c12024c199007618a42e285c10b8616fc57d891b16122c1c21d8a4b0af201240b7889e8af316642164439912210e4294c459113d10e69f388d90a5600ec2df816f2b0a17d429d8aba805f00ec21c841b089e00ba27dd441007500be01d802f09674b0c6db402f807600bc21cd2c3118500be01d84390c3a020441e87db005e375427d8dbd28ae1c84396872701821b1c6248b271db212cc4cb40818af21e8c6a28ad7193500be21c87bb087200ec017805d0f4620f43cf8d6901e652fc0408d2704c64b1227dc4871b9d10e6961803a883700ec20d8cb508724b0c66644398872334422786dc887310e42938ce0887310e43c3882910721e3420d8cb5007617042e1809f19720144a168cdf09e613d42f08003084d10e620d8cb50af21e8c65d8c8b0502257208fc6a5023e13ea20dcce10a561b7422d844f19160274668403b807611542944279889233fa04ec5c30b7e05bc20d87a2807709e401d959b087200ee34c809d007621a431987c7092e1f5423f8e028fab012c8de47c7807621a434c86330096027471084810e7f46f46fe4633807618cc13c873f013a1d5668784971a2900ee34c803b013a09e42e085bf199a37546e7870f0eaa21d4ac485ba8eab00ec6668279013a37546e784851b7a1c3c34c85c10b7e1f1c2dd819311da1d523e3c279013a37546e784851b7a00ec66686330d3221ec3ed87550bca23b40db88768eab09e43c38529013a37546e784851b7a1c3c31985c50b8216fc3d18db7096215346238c450b1e3132319c699007602743198ccd1baa373c64d84850e2e36f2319c7550c6632a23aac529013a125c22d8cac8d331a643e387550a5202743ea47558076434c645469990ba14a401d809d04f2170c3aa8ccd1baa373c67d810b020a1c3c025807912fa474437187370d322e8a43bcdab1a4d1d563aa852904f2516441487870f46125c2278de88eab027413c8d7d28b21d5441881730fb63694aad8d3d04e60e9a3eac1090fa921a601d809d19ca125c670485d826a14a42e285bf145a153427284e1188d1f56654849719591f1e294803b199a042464d47798152029c3bc47bb88b6326a3d3c4811a051dee01a803f191d1d5629685c30b7e20aca2c473f8a72170c2df958128b118ce22d8529813a1b6c4488529092e230a294c8910a5218cc46c85c50b8616fc22c844b113e0fbc0b795868c6700ec36e88910a52027436d82790e1e17142e085bf28aa14f42fa869d2ade121442e88590da221dc45180a90b7637ec0c986ef262e1f1c30f8459186a2624221863304221eec5c4403b8076027436d849d11211b0e2e285bf18a213f462340b181622bf42ac81f28af317142e187d48a5314a413c403b807602742bc84551ba915e601d8455089e17142e18db708b6326c017805d086620f43cf87db0af2326c6cc814f04c650a22bcd55b1a4e52fc6b4403b84f214b4227803b013a09e4a5788290f0e126c6f6845b0f4632b221cc52d04f109962278de4813b09e421c809d0f4e1b0c132875503e2331c2e185bf0c364d343388cbf0a5a1bbc32a857919aa219c419864e8d8747e404e87a70bbf120c24c8dfc84cb1b7424191f90da1027622a84390dba189413c81430da2027448485df0dde1f1c225901b0e7e0f9c1f7827f0eea1dec446826511a5177e2e285c10b8616fc2bc886710d220cc452864f08ca1dec2ef85e90d86504a484c5130a62368446c47a78b8a170c461861b08b6113c64d8db700ba10cc41b884107ce47e43bccd510c9e36f233cc94f27d510e68fc84390cf21d562e285bf0e7b13942708b888cf319cc21c868f0da219e4461468f867a4e2233cc47f1121189e313948d0f82031c9258eb48c4f031c271c5c10b7e19e20eac0590e9217040e481d50e7a16fc9b4942518fe1e9c51d44398ce6031c9b4890923f2509213cc2791a82138c3aa8ddb0c32116c2278cb11bde10e46c042799b021a3c715862709c617142df802d0ce2195413c877909ca2e2213cc68f1c56189c1f38d5d1b0219c432a8e070c9e21143f4887d055a352c15586730b7e531475a82792496104c0638bed19d524262e085bf17491e8e2e285c32ae51a3e3aa868f1bb51d66139822e8eab1154271468f892e389a21cc0410b8a170c139805d045e494c21942658b8a170c1328438891f123c3474705aa662d62311d2b50e521d521b9c70f0a52171a0fcc36d01ee07e48468e731fb64834309844b23ba017484141f9a806112c1b981f90c0f3a4c74784951c610dce8018ec9092a401a0fcc373222201740fc8b6122422b4c89443738c262ac402e910d092a3c2a1b6c4551cdd06f60c183d503790b5e674836c84b705ec3d14253805614246034005800a094c5a08b1d04b61c14534837305ae2e4c5ca860717090b5e52d94f284b72e5416b8b1c84a72d0453483832a1d00165a08b770422037400281cf965e0114025810c800b2ddc5348005039e1b5406e821121a6043412d8c19071248a41298c1f057e00b4057894112120b8e71e8c0284a7084406e810d18320cec12982551326097c981425b882654420e7d24b2605001606e821121a6043490a84e116da1c2c19193650efe0f5c9259335000a02549bb872d2422)) (q (ReplayFast.packedGroup 6 0x40c06d80dd010202f405f898901de06dc4d882fb11ad03be052924b23460274081898901ba02fc04091b30187444c46b40a5813a03740f280bf010e0244492943726de0f6409289d2813b082c869811481234da43029211284a24e449d86e11261021e10589ac8103082c4d693690b1901a689390050616432a017c0bb03fd00260168b130052235a001c009000600bc227877480771ec43cf800b8002225a004c00300760024227889e80130024005852f02de064201dc4530007000c0348c9d08b60fba017c02f1a3600ea034c0030012002c297803f0b8616fc0b781910af634ac433886b106620b421386111bda4d340778d530c9e377a005c009000600bc01d800b1b6e0fbc02784571446327429d85788017002c22788c280170024017803b0c52013c224844d113e561404385f48013000c004800b11b209e467d400b8012002c01781b100764b0c04e400b801200bc05b803b0b82072403480a9014a029c6bc80bd0016164c96187791b7a354442287e909c627ac5d58ba7072621f2034c069005e012c01d80810186027431484490a824b1c2eb959101223f2c7fb40c38a7e4aea04ec8c30b4a00ba040c069005e012c01d85c50b7e06dc0d580c100fe50b459780811b92230c6e784b70a2a10046234081805e00ec3148449258e09042c9959080d3000c259803a801700ec355853f2506000c01789930aae12ca004c02f00760024005804b0a7e01a404e80c3005e012c01d853f0d564a0c040801d024e51fc01540c3805e00ec29f86ab2506000c05489930aae37a423f8dde813b083c95d4069805e00ec29f812700d202740d8918280d300bc01d853f0d564a0c040801d024e4a3402580030146038c01586c300d2149c6f4409d805e00ec29f86ab25060204025809d014a06ac061409d807614fc3559283000616fc0f985571bd2149c5c94081824e012c95d8091035606c4736892502ce07ca005c0090006236467f800b09ca108427086c32b21002e017800b19a61d52005c00319fe236401795910016345434480c7284a19ca005c00319fe5644004800b08361b0a005c00319fe236425887a6801300240018cff089e2362004c003013a18640cc8081013e20a442c800b01d6047c13280030b82170c27a80091562113c6b6411f800600bc2e085c30bea0fbc27a811f02321f2461a91d71d565642005c09d0102027c4148859106600ec30e802f0096000c2e285c10b8600740ea85f507de13d4279811f0c6e002c08c85e90d361f244b391d108ca182c6cf95430da1075604e8003013e20a4416883310b221e413285c50b82170c27a84f3001604642f4869b08ca00bc025803b0b8216fc8eb92c103261c2c2dd873e8333066400181d508a60fba0eac45b0333000c44f844f193906462e185bf1056027a04ec03b013a51043ba409d800613ec2278d2a8103145c2938e1680070204217802f016e00ec04e80030db611748698aaf0ce64d340ea4003813a116c0018cad0b8a16fc39e80811baa1e8c3c38829106e210401781911c06193c6ad94d91b16012c69e8adf1a290646217802f237a012c21c8d148007000c04e802f016e06649a686730322075631381d5018d06462e285c10b7e13842728c5118b22acc27e83e0800702740018e1b032232943d18837108206646fb864f269a355a0c8c00308b617d204ec09d0102064446184810da200bc86987168323116c04ec081000600ec0c88513082e372464d853f013a33ea20bc611092e144c00184170ef6109c41487870f4632a220bc03b0a7e385a0c8c1910102000c6e4943b007506460c884971951064630884970f461e1c414803b082e52940c844178006385a0c8c9691a1d0616019892281df00ec31591f6810300bc027803b0006020422b8a050be9020601d8629000600bc96191850a2614ec685809d1949000e001803b0102144c28a851b097a0612040c00301de02040c888c319f602743dd419188aa03bc04088d9013a14a2040c85b0f12000c01d92c3010103be00185c10b8655f408f84f5023206440778cfb08aa2362077c03b0a82230c6c3909901de367a0c8c02f194e0616017803b24a233ea001c5c50b82170c28b819109ea13cc0018184832317142e1885b0f1a1e244168417086617749434185801217840c88432805f061401744218a5e106e2938d0e805f00bc2ef841a880310849648150830b47e40c2404992c61d3c02441bb8ab644642ae4199955e00ea0c2c02f0836126c24c8e2081df00ec2e285c10b8616fc29f940d2386100202cc53f0d561fea024c74d01dd00be2cc8059030a0124270801d083600bc0cc803b1b9e52048f284450d4e121c6de8b27093a37520c2c1850092139c01785990b7e06142e28cfb21a62acc0b78c9a830b106c01780490b3201640cc85c50b8210fc9b486731baa061462d866918bd066667d8199087e13940ff85c5017627920ccc5c50b7e06ec57d81991b9d06ee27085bf17d90166024841b0b8616fc02c81bb160e314427080bb146506ee2e285c309ca137c57b80bb144101662cc8049005e373c02c81c109be4da41078673158e06ea0c2c185041e06ea02cc1c10776106c02c87490b82170c2df8c7118a2061424e84e1037631dc519820d157230da2ccc455009115e6ac28de4887337b4710852b0139100663884df189d) (q (ReplayFast.packedGroup 6 0x1f4065808924ee041c81d80df01b207946e241078d5a0794065808924ee0bdc009806703d60ea2044c0df01b207ac03e86ad043a032c033897f12da194c0a292f1011204142c685331c5902260659365070e0bb4113838d0112041c088407d8d5a01f410ec21b01ba2cf203ec0cb26ca0e1c03e821d009e0cdc113896d1bd602ba10ec06704b2032c10e407d819601f4033822b009e0ea2115c06701961ab42c48259043b4d940658ad3070a470ca5d8aca8323089c42880df03d105163be8734820f032c45884e11879032e0a2821d0d5a1cb403380cb05ea3b2c01081912aa6094a065c21d0e521cb406583d7247206444298622819705140838067028a087436786ad04561ca439182271a1a090468d814904421d6c0618851005a0994363828b01960d044e7888f0a76470c392426584420cdc4e78295111e112c61787248483051439682410322094e22a81108483019c1ee87290e5a1d8c12083a484430ce41a1828a828b0874367872d044e434c033814903223b2c91c83a107ae0bb40a282530dd20ce43758b2904ca44ec459822084cb0b241b3920c84a71cb486981490322030c120c02d0135051610e872d21a6064491c83a11d961b3c3568145119e0d0c061422188d64c4210ec6ad2871082689091111d261a547c741e7949e29241b58a4483ab39cc8448f650d2a420a0c8c6ad03220bcc81d91c308aa1ca42ea9520839311648d9828a832306440098a230392030c356822b032204c48dd82ed004218a40a48067044e1154ac581d51516253c21d83a283ab18fc37685f908e612fc512853322e645b42448f3883931ab40c880210c5205241138455005a07220c8c4550321066622b8b5283231ab417a8067074218a40cc86ad119e0f5c1158eb515a646ecac584d90321072642892711dd906660a487290e461ab4113863d0686182c0618b0d005a3bb20c8c5332169052603380c6828f288c0098390828b0aac196891c80cf492c033811f8116041e1c6814e82073f94187908a81df15044dd9063155e3fc206dc6ad0121035e62095070e3d000e001879281871ca4391876680cf492c9b48b1526d2548c925906301ae019c06189ed01b628942568b8881b74da422895212496418c21d8a1d058e0e1c5b1936f2aba41ba061c0c326d2492c83180d700ce5484972952301b615dc98f8ba90b3622e206dc209080a208c44389b3280229b206bc06724964da45c0952301ae0b6c16c826e81af492c0338b8126d24ee2061d3692a4902960528f4f1fbd0296020803d1ed1028654b81f881232bfc182863b1e89021e04390b7117e42fa043c087213a124484f4087891a435a040c9b11e8101e623483e680df0b049cd84e71a09019e0408091020a02f4084820b249601bc0508d1b010e06dc0d58079018239b403f806711c22d4a043c06f01421b3404380810122041405e80bf0416492c4bd8b19014a0e1c1c680c303e62c440bf80c126be39b41278dd88187492c05080a5070e024405e80bf01023774489833f0e521c8c2ff8605227a53543b340a58102024403780a10d9a0424925814f1a36041405e80bf0212082c0cf8455089e086454b8545275a244c588898481430244043808101de1594037408780de0cf4040809103c201bc05e80bf24961cb455e8aaf0182509422a80871eda1b8a043c20b26c22af404386eb2621021ea218387152e0862037c08101220414105924b039e10f403794432712078458c8555269a028401692e3145a24f2037d24b00de020404880bd017e041439b8b110416073c043867726d253ca050c71d12f1021e2fb8221044e021c216810680df01bc2fb86090dad01be105843d0102024408280bd017e042492580a1122607cc588817f126e4d7c6998dd91e8201bc47040a18122020492580bf14464ddc1c38a9714aa1384908409181221154040409d927a17242b98cbc8123492c04e808701224da486994c701ba036c06c85c9197a05240c8409da1a6531c10580df1a9102466f190d329a5021e44c832c8103306c05f80bd010e024404e892503ca07ac06d8103014a4d8c05080d7005a02049618629144614ec3ef88ef0266269439687290e462d741794081814a492c06b91a30142027408180dd01021a3c4c480ef0fea030a077c1b70e6d035e050809d02060374043808101d639e4077868f0e6e06dc85c90b70c1e1fd485a8fe3150e232c59c8b51090a035a077c0a1014a027408180db03ca02fc0438091124a02f49618629144614ec3ef89a50e5a1ca40f387248143020404380bd01de427405090ab07a6435c85b40a1810202f4043809d017e024449281e5014a4d8c0778103023e0664830821d1cf2427408c80dd03d602840a3813120ee051468d8fe2828b3dac84e819306121864a8a8144828f3dac01a8415023242cc099852304723f8c04f81471052421c3c2902300b640fa08fd09d023202f40c9811f1ed6066609389a5111d047e85c86151cf214e42868145210e0c844c492291fc503be052809d0206036c04380912496468c08f864701dd047e05e80bf08de1974129875281df00b404e80dd24964da42e480a523464d8c08180db03d6079405f8081010e024449280bd01de047c47787df0e5a1c8c3228ee0832315cc49e411f836e367c0a49441127a235c2d48c6c81df029492591a3013a) (ReplayFast.packedGroup 6 0xfd484040ef80d6076c0f580ef02520d048da847904f6078c1408b2d1fa20bd48f3826310e2112c644844f0c1a044c54f832d072a444c07c89e6822704a417a86b50be60bc47e8811323a21fc4161802d1dcd044e05a83b7123e07e2077c16308f2076c14081eb022609ec8da8639068a1874086826303f20b3c6f883ef0816019c0ff95251c2a065c11280ee868b187423c81db050207ac086827b04c646d422781f901ee0b3c1f7918b193217444f642bd857a20540798ef706163b2215ec38b1ca9058e23c827b236a241c0168027024246340ed82810226098c0f186390c8e07e44cf816313160d14507867282c701ac0f581db03c6092400b8a0b0e56276a089c47904f646d40898027024211f2089c479050207ac0ed81e30c72044c009802102c622eca9095470189089e09d8ac905b62932089c4790c3a09ec131806b236a07ac0ed822308fe095408982bd005a0924a53816b0056013c24284832416102c3a78226890b1b540339302890707ac8da847904f6044c01682c304aa076c31c8223089a120c76a8067053607fc1ee81370c9a2f62241c78313a111fe653832923a2475c48f8513081619d460a806716e50af60f181db0c72262c0b4847904f601ac8da81eb04460af42099520857b095408985111cda0af223ec02723a2463223cc08b236a053a0d6c1ad036607ca239c041206111be01f803d2a89060e0c18ce8889b113422785d688d3174c59d846f22aa34440f9444da9264b040ddc1bb07de4f04ac58049087e1ed454b8387059339bc9128a54837752ec0ed9293089a0b24ac584490a7606ea226d58b26d2012421f83ef0b4a35e423788072976076cac583ef252a240a164d323003a1df41f782c90a99111658181510191110e0b88e80810700f43d6808280bf017c4908896887b22f45cd4439828640b425f4431892211e4857441b817a244c58843f18422019c1d4431b86360c7404a4347889e19cc1a3872d067a19cc1f8841780ce05421f8c4550ce60d1c396861b0ce219541918a2d000a0aac49e872d145a0c8c5098ff0868f434c22a861b0ce21954339832303c24d3420b806708360fc4a20925f287249e42a28aef068e2a5c17d441b864650e420d8429a0c60de220dd0630431105e20b8673067a434c30d86710c0a19cc19181e1269a1154033875b02a231bc516841a882f19cc22a861b0ce21954302832303c24d34033875b269241945168a13082d108618b871288372efc547441786f23fc41fb8bbe880b05bc196440180ce19ca1f7c61b23024af433983e723f24da406393c10bb217540ee84551376205a1f0d34d09ce1f0430d86710caa19cc03380c710e60f8439584550986077490585a087c34d3430d86710caa19cc03380c72ad2139c3e08eb508aa205a1e9d3c1070d0ec622c814e874b289c1d243ab81ae222c16d86a2874b180c55a84cf13890b36387913e85631f743f98765276d09de227855a84bf3b047d1849b1f6d095612f82551f09097e12f8f8f04ee3aec24191f91f0d09de12f8f8f074a3d241668e451eca09dc15843a584be510c7c74391875a0a9a12ac255074a3e1c1c883ab08ce3e34248934b1f1d0e467c683911d760e947c3945f09223e3a1d5c3911d760e947c3948d1f1e12447c643a588f23e321c8c3911f0a0e940a184951f1d0e9623e8f868723122c7c642cd9eca02bc9ba8f4904c611647c282b19b1e149c7c641bd841a06f212fc4971f19095622a8f8882ef09cc07c8b1a815f0eaca72808b029e022c1c8821107560e94016835107a64d9416692e301ba0ec460f81c307124e8c91480a7015e132429280b70676095412f81f303fe05dc1588b57256a23ca158c2b114e629d452f85b1079e23049f942b18aee2d6c1588bb6859b0b341d243d3874a00b41c883d3059b558c1d58d35074a558c1d582cd168a15dc5a443d3983e4b8c06e899b07110eae9e08390874b27841c843a3a86e218a1c8cc7d0116053c6bd86392412110a1a1c47111610ce61658df8860f0c74183427784e609dc7a4432d865a07b4732432d9caa523c71f43058bb6289217dc19703fd0bde1b88c2a85e74f4c0088f2e85db45cc388917485b3082c9b080c11cda07040a5878a859310a46424295a142203484d4279a8de053a137c3610f6e479a132d34d25c5055602886d900ce0552129c271062a5052127c9890515073e0a8820b039d01f63a8875d00f9090633686590fd5000e001881a845705bc5af422781862cd210ec0331be907b618a88dc83cb07b452041918096093c0b491c7132626c20c7caf1190d022602593ad04c2529c88b802a80fb19449a540098c3a032c00486ad044e1bec9b283cd071900260c780091b22346c0884009a1a6032c9b2819100fa07740ec8067031e04445e6838d04c61ab48cd821b0dae0e1c0448213044e0f3408885130ea2032c9b2806703ca029c4bf85ef2aa6019c562858d00120af44de41e5876e198ca599238832302240658734831f01f410980cb26ca1fba0c3c2850719041e227893e811301f40ec80cb0d5a089c3938721269a0edc497895480fb032c356821d00fa1c9c390934d0322061c7a8867080fb1ab406580891fa22c6419b86ff03e60eac03e8935011501f6033808902523f4419b81f329a6475c08a86ad1632063c03e86d7089e4eb4218408983ca))))) (q (q (q (ReplayFast.packedGroup 6 0x48b4088800f0cd612bc84383250dde0c644db8a9506fa16742be931b0b99016600c83eb02fe42e402c8e7900324274a2c88310f3e18b484389b5046e40fa0bfd44100310166a37801980b242cc00c85152169006685a8fe3003242740c69101047e06140c68fe30032427430c8e79013e20c43ed822521260c0c83b8d9302fd08961128673010d08963968086831b3f8c00c909d031a13e46c7418da10e061430e805921663f8c022818d05fa0c3c83b9093024a1ab484c82eb07820c944b58453207e2cdc51490a4831b00647de41859fc6006402c90b321721a740c29087031a39e4364888f008a434c8de4185a202006485c909d1fc639e4a2c882d112a061483b83730b8e065c85b41859fc642e402c90b30032427473c9459105a225428e90930a8604948ca86c8803301648598fe300322c2c85c84590d3a185c73c818d210e061481f844b214a249c2e541978e1619ca0c6c617062e1bbca1388f6830b09fc8fd401980a6006442f90b880333f8c85b861300b242cc38784591cf2141484380190fb2049c0bfc185207d049e13f8a10803301648598fe3216e1c3c22c8e790a0a421c34e883b10c2112c852805d265e15442e5907709e610cc81f81250cd615fc2c084a50552006423a90aa80b301644af808680b301644b481270ce6019c4af81f121a6044419e918280b3257c84390b51fc64274293817f293a308485c830f00b2424a0bfc263011613e20aac1270d560552099cfe3026a04cc543416390621e7c4da41339fc604d4587830920ee04b60658216800341dc17f811b026a098c73c816d00023f8c096909d0c325454a19412d80023f8c73c803104c604cc09692a4826741dc73c800106a204cc1928fe30c26185c85b90b90ce646b454b41339fc605b401882ff0236098c09982310bc20ba43fc90b50f5e14ac8f5413384c604b63ec879d285246da000c00104f640fa000d07705fe046c1318327000239e4018816d00b60ac464f4001a0ee098c1438fe308b20c9c17f811b026a42743a187d10fb21f743f987af05d2179c123951502e20002078c0f11aa9046613882751ce9044e0b68a5e81df0d442108e1881130c4c1888094803710e45124017803623442578639002e02240968ffd11e2098c111898314d203bc227907509164012077c9831ffa105472a825508de04647ff805d29161e5c3cf87871062109c2f185dd0c221e1421a900708c6353c8004089802e006c46882631b1e12bc478812d01de022430e863904c20954111822b0226431a096c0890026281401e8089089618e400d826108aa4f6c00988f1044604b409981d9174205fc0c685d7191a2894702412d8036234430e863904c2088c089c6ad025a0f3496f9445122e032c46240ef81de395207cc255130605bc077cd8f1d15022600d84af0c7209844688263002e022407c81130706104c07789c32a25044ea908c912a4903e654f81628113006c468864704c623c425784550112044407c40898036234425788f10896098c22a863904c24f6c00b825502320224013811318222a5454684cd2005044e01382550042260c0b78e9508863a4434f843d11f23a4a044c25502620b1c2a38a69080a0b8a00bc0170226022428991848113022429a41138036191c4684017803623443238089002e144c00d88d104c623c4257801303f2448c077813125521482077c027046902262898255007a0224477817f260502262899438802f006c31c8261011203bc089861d0c72006c13080dd11e200f4a69811111de005c1b6411384aa044c69f88eb0a3d044e06e8113130d03be2898c008113006c31c826111e203bc0448113841608ca077c01b11e218e413080dd0a260954a639302811303744c3921508aa1482041d0d50826285a01ec479050246d40cb81eb03b600f408a810d00d708646f0403d88f20a0413191b5032e01ac12a80ef0112020c7ed8beb007a044a041c4550896098c12a81eb005a020a044c47904c646d40cb808900d603bc1124235aa2e104c228422582c62dbc2099516832f09ec13c4089811209ec11a416382c63f6a044c61d236a01ac12a80ef253a098c140808917d63f6c01e811302c726746109080822739cc225845521061834843948b0f2e1e643c387d30462350c2ee908d05ca0fbc2528a248113187494e828104c646d4035825501de07ac0168089089611543068083898a044c7479003221a05bc041411389b22f7c1d240898c3a4a741408263236a01ac12a80ef0112395468c8e8a8113546412a408380ba020a035d1b500d625740a7406ba36a098c13d82810c8e01ac22a860d011203e60fc80f702250226035845504460484029844b0c8e03bc0ed8ca70bae14f43ab891080d703e4140827b04c6048403591b503d6076c11181630096247c01580890c1a329c28990751376104c0169583144902260b180f904f6048403591b503d6076c31c8223089e022410c8e6d0d89022648f8089082626ea044c223005a0224a9041638c8e0a0413d8263236a07ac0ed810d03f20fbc08983e101ed044e1f78fd681f30a0413d80ef00d646d4111864704c604840ed81e301f205a4596811300a6112c015917d06b6180414e83c082273f6c8408c210a4e422a07ccfdb022603e48409483184214b4847411383b6115430690870bae34b207ccfdb2112) (ReplayFast.packedGroup 6 0xf0c1268bbb01f217c407d92c3070e10a207dc0c1231a430403740f9818219c476a8625181503de016801512a6049450d40ef949e0da457a4079920e108463d8fe880d70b1419d81f280c7198479a405186023b1a00ac0af002a01e40778eb50296014402280530096004403182490a220a2c0ee806b03e252ec16f8d1f07ca1a82031c01501de2e0406683870aee018c15740ef80f2052c0ff8015008a012c0888029197a132446b84e50b92418c39840a180d63ad203cc079002a544c5c08575019901e603c80af008a26240a8809d80ce1b5203cc015014201e4014809c80f3028400a8078814302bc02280510516005402592ef1d6a0924031c0af008a014400a826300960fbc32380a0802b03dc00a84170ce50056077804500a202bc016806301ee0a2c31c80f90c36014c00a82cf0ce61dfc507920b071e150c37291f903b2063a07cc4bb2ad237c405a40f780c603bc20980530096559c227868a80c7018c3bf86730096011402880ef001e02bc145863904c200a420984511fae0d5c1b680f680c7003c0228051015e03bc145863904c200a4209802d00960044905840d00c6077416180f907c60e842288fd713a20d5c15e40f9815e3374209826307ae114415383570be207e2077c0ef278201ba077d3c104ba03864d5864b2a45037663a8fa90a6245a205fc42117c100e605f804100723c9a05fcc13203101a6077806880c301842e4406b80522e0401480bf00d629da05fc70b0f0600a405f80d7805202bc01683870a22092451c86eb01c20b043b3865f072102fe15780d70ad627a416d8b9e80df00a403780bf170215dc066d52b14e102fe057806b00de00a413f939b144a549401682c10c8a191c79f913d0702532405f8bb313e22d6c5b38a7304060a34a9082dd128a197c14d8b710f7a1bd41e282e103fe0e6ca5188131752221ca0340bf8aee297c530897514c6548414d873280df00a403580af04fe549401682c11e7e44f45d88b57055e2ebc1c08b2b14de0a6c2b783cd05ba2e72035c02900d601bc03cd513055e15c45c0406f805a05fc160939b00d60d4401480790292139c01482af27362894a8b802d058a07ac0668067227a01bc3fa844b085602fc7d8855c817f07fc4138b7f13c62de4784877701f615b476e8ed115b63cea035c0af04fe1dfc016806b017e317416082c5252a07ba05fc77f005a05fc4bb406b805a02bc3bf806b04fe3172035c02d0efe26440578067005209fc32386451fae0b049cd9541181e289496680c709ce14cc0178f38805302bc0168c1f04fe00b40578029183e434c0308323152e019c1328263253e191c0fc94a72aa600b4057802900c20c8c54b8c1f253e099486982630c8e07e4035904080c302bc0858383042200b460f824b25c60374014913d00c2434c0e1889d294e03e405f8e6d0396114409482a706ae17c469491b31312009a07cc10b005a02bc0148c1f0706434c0e192e301ba018444e816304fe29f407c410b815e00b4014838721a6042c08894e1005a02bc0148163166209943439040821700b4057802902c62cc4971826509c220d409c810b08aa222209cc02d25c602bc0148c1f0312434c0b18b310496037489e9265123e063407cc255015e098c01681ff0d0e28c409c80f8831b2394a904163a1a6058c53986df14e229d43b580af005a307c125823b25c60374014913d031a02dc0d2921714be13241ab897514c6072c0ff83cf0706204453741cb842223941f98dcc834b29d40c680b702c629cc36f802d25c60a340578c1f049608ec06e8029227a2a5c0d288e5070654820d2ca6514ea07fc81a8ae3038e207c411881b100a1f0c407815f06660e7c53581cb14c606942db85a714d255e4536418d81ba00b4057802903860434a638111152e299410981ff099216f45374189870602ba0b1c02d015e00a40b18b6682ff09fc0574163805a02bc0148a610aee0e0c5b1410382064252099c6bb29f9049e63988570a02437a08ec0af000102660e0855e80bf0d6ca79405982c6516202ac0c917b20c5417f8fec8003049c00084591cf1000602a90b9024e0004859862915a5000602f8001210e01646308fe31ed600c40b881270a3604744e585e10f5246da000c0591ed6026402f908700e6000402a90b9024e09ec81f81330f2e1e1c0bf90b30b9646da0bfc53b04dd04ce04c827b207e01647b5805f210e00c427b4099824e11640a7805f824e017c508812708b239e402a90b900be01647b5816f07fa3f8c099903f013242dc095cb230bf9017e02c8f6b024e116473c816f00aa42e41fe8fe30266098c13f903f121a02643cb90b70f0e47e4337844b214a478c02f854f21661aac29d895906c2142c0c4812b0b2d049e09380592a2a3dac0998fbc824f1b240268055047242e202ac0591ed601547f183210c2e049c84e818d02fe08ac73c826d02de0892115c71902fd089641f920120ee1adc859417f824e427402c8f6b00aa328c7f1412788b201547f1861700b23dac19086b91cf205bc093908709f24a943778a530fae0f6c000880b06fe479a093c05900aa1ae40938a3480ab05fc02a8abf031b01647b59087030b1bbc61f417fa8de427473c945910621e7c0bf903f136a556c843417f9cf25164416886b112a20c43ca862100b23dac0b7883f20ee1854298827b244e)) (q (ReplayFast.packedGroup 6 0x1fac49f802d21bd037600e80dd2695023622d90d3144a114c00e808b011a04e207dc2cb0529038e10681bd01c649d206ec5f10c021954517406380c63d6206bc01526fd006600c9316816f015422a80010037112c22a800507de006a02ac00503e10116022946f2065011602291012251011602a8045218609c422c91691b1e144ca1590c480ab07b422c916901ba308c861404783820bea002c005059e0152002c0050c364d3402a8df1008e1c9c033800904c609fc142932315824d941e380b709c2115440081950a26263434985c90b5e1ff205bc0c1000a01546f8804700124d941c3934d15824c8c32280670c36434c3068ba1022206c405b86010caa2dac0878195187219942128239024501565728004808f2da4002c6732646001408a8047067a019c0a883f705f1011e33980050e4e011c2118ad0808f19cc002840f2646019c08a91f901820d1c023861b21a64d343668c8304664fa46d98055032a2e8493b405580aa0aec2158c3880ab032469980550b6643e40898e9c800b0d1c60d867301f60f5c99183d915460d1c396822501ae0eec02390d3269a19948fc868f25e22e84aa8850f118e0014155893d153e301407f8bf881f719cc07d83230ce5056e980946b0d9504561a38c1a81af0d1c60d872d067a5472051c0a302b62e7a051ca712a46035c9df80a281af028c0018b7f040204545d983771722208c40c885526d22ed40248ba70de64f9c26492c90e9e10fc6dd8b8b13de118406a85a30b0a12ac27482d4814707fc0fb80a3176a068c5bf874b022a277c5d680d700064cdc4118819051e169c449848925f1068e9e089dc81af01245d340a396b2548c0dd81510efa07fc09b92bd000627bc063802f1d71000e05789df175a000c051838102b62e7c0d1877d01ae4c8c75a41a396b202bc00180a307022dfc0e3827903fe056c5cf8a7117662ed41f281a3088a4e2c5d341c782b62e7c057800301460e045bf8a7116b22ecc0338bb527ca0f2c35e881d114e15d45ca938b174e168c38d415b838e29c2051c9df175a104c0518dbb1d69028e5d98003015e2a6c67b400393c20e1c5388b6502b6277c5d6841316fe0d740e581ff07da028c4f7811500062e7c0e3c56f1765000e0fd81bb009210fc5da8ba71716071c0bd80d5000504564128b948147277c5d681cb015e00a410990d309ca044408a8ba10146340459641cb96ca2d645d989df175a104c5bf8067176a29c49f2881f115e0d7436f86f0817f2f8405f9536804f009c0e5831703a502260448f30840b2e543348b9883e7081426d84d10e8222820d8c27f0c8e2f120d5c747125504261af82b0817b2aa4036c0e304fe0064025806d237a038c05e8381036e4f0406081b10096019c20886730e9a1d4408480a703562f2c4a9844f05521dba0d5c0a7036e06ac15094ff05490486a9089af2a49042606086632a42549479583cc817b02f400c806d1a460e1a05ec01908aa019c339804b00da0314033804b00da46f40db80a704560ecc16b406d81c600640db80c10356012c05e89cf0212262403381210cee244c03692c1070e4f0470a40e3803206dc06081ab0096038c0f98e61139d07ce1ac80e38362264c8da80190bca02a404580e3164a29442bb8b2127820e32071d01b08aa02bc19c87aa8033440400c82bd27ce13640db81b117c60b6203fcae101c602a448981f280330474000827f003206dc0d882bd26c24f9c1c3807f08ba4eb41948989075501fe00093e7036e030403f80bd2a5a28f200cc1b703620af49b093e70182012c00c827f051210443a7875112a60b0c03f80bd2b060b8651280e100010b0e4a980c121be1174194853d1312156c51290d5000105a603780e08033006415e81b7018205a402581b126c224940718304803306dc060804b03620af49b08169124a2524051807f0bca0b0c9f382e117ea0b1c86a801885c306dc06082bd02d2028c03f93e707122d6c9d68a9282d30b0c0d881ab27ce06dc060804b03e60e240b4891306760cfc0b2833717ee17941708bf512210b862f280a912222134260844b11fd0b0e0d881ab27ce0b0c0f9838902d25482161c2bd0a82022c0db80c1014601fc22e42bd809650ac9f389c927ce53cc0db804b13722752158ce391d523aca154c021222d0a9e048821714f50a765128000851b180431a8b0c8237046c19382b0849700ac125895284f30f240ff426f860e464a066c24d0199018e32b8062811302245214265811232ba0ebc60103ad051e29d814684bb00cc3ac421d81964b7a020c041043909360148cbc848f182428141558a7e055211fcad90c1508e601487c4846b461c499422b83622b72112c72d067906e636081b883df1d7446441e1884234820ebc5f305dd0016463854b0009074e18083191e8d072e04a826905fe009a03bc991164d014603b842100a23b5a0d2c02f13e1063e26f93e6831b137cac541898eda20220b1c6951e15052622a8000827334240e9412987de2894225843882471894338860507ce0784339800121a6075c0888ba10d1e46141f785410e5a1c9c68d89990b6602445f592770ee5042e1ef80fb80ce0f7207ccd8f0a5e095207bc673002a019c0a68067015e3ad407b8249018e078404795170042048c94085ed13761f047f78151015e03dc12481e1011e048c940806703fe) (q (ReplayFast.packedGroup 6 0x2144261809124ee01f41428a9d03560e2203ec02300e2002401593c126ca49240ed844f2a4201f44b4855c8123303c60b8bc1075a1b1a03ed521058e11440b480908057010c0048071004618749b2802b021e251a015c009004601c492481dd26ca017c9e086cd018200ac30e92c30896031c80b807c80e3017c011802b00aa187410b807106ca4b046679209050a026460b80b12586112c22a9493048e222c48885b913b20a9c3488a1881634b0403880b1089e3852058c023042e18746678099182e34a40388055158a3cd4037919e8133002401192c10d4e1aac30e8ccf008601c402f84d32a42524c16e832f089e1834170407d8b1a0262038c0090046493a02fc6d50c3a1b5c004802300aa1aa492a40098046030430e80092792017c038807d016218041c68387036238d40ed937881630024a1c407d8c3a0024a86407180121b5202fc0090daa00249e28aa50c3a017c66784df09ca4f240c3802300560d441c3943902a2075c0388091044e032457582db139901c65488bfe80bf113c00493b129e5015e27295208013015c004861d199e008c060805f070e250c5f293232a41017e02b861d199e0024880860d09ca0caca9040578c3a333c1a88057019a028475a8003170200b49cd856f058a07742268b8680af008c0158055018e026c9618384804700ac02a8023018e017c3948057278217542ec83d30c4611540ee85110135015e02b802309ce289403e405780be1ca40158023018e285402b84550c4609fc9cd805501c2026a02bc05f0e5228540158023018e0074aad861d0c46010c13f939b00e2030c4c88ad1016210ec093845d00a6015a058c635070234b408a40718e52285400e802d10a21a1400086ab0d9a4f340f78a9880bf00ac30e86d307ca1aac353805f065e1efca90405f8c3a1b4c354802b07ca10243538767005a008c02f84e70539017e30e86d30d5200ac1f284090d4e1d9c01683650046031c02a85db0c46115413f8240804700ac30e90d30c4609fc038844f09c2139401186d30daa0f94864899129262b64203838103860f1c427823311a9008e03884e5089e187401186010c121aac366805e80471c8c03884e108aa188c322827f21a6187410e802b00aa50e410d8023070e0f745f280b10466087c58b9311079a0314384846b0dcd02c6a6989190d6222c2011c61d0c4609fc10d943908aa434c0158055080e0e041eb83a30162182c0118b17068502c6394872308aa188c13190d32ab6187410e802b00aa02c493c94d3021a22c406c828d134a13f423440b1909e144c119821f020a151405889cf025e038c33140b18a2605ac27e855901621d9c071c02d116d01c6311864504fe434c30e821d005601545d081110c1a2c5c6d993e901c61ca4991807128720f34073956107e2013c2c6845d0a8a1d4c58f81e481cf04449f48ba1070e0f7448c8be5053e1ac432d95530ac501c630e802b21a6188c3228ba10c1a044458b80e326461ca410e86010d561b344c881b100e20e1a071c21d0da60f8c1f286a70772101c2049217054501c6016800100e2485c34680e680e307bca79402b80e2188c038802b00ce10244e8802d07aa08349e0861d0daa087402a80e30a8201b404d40e384fe019c4e8802d0c3a1b4c3558d290daa0d940ac8545037211542158d4d000208fc56784d88057187403880670da61aac69486d502b208741c3838d0362078c0ed81eb02c225bc01585452902112c22a93e7083601fc094402b80e2019c36a838d02b234a430e821d070e06c40ed86d30d56078c4b7816102ca00ac0f591010d5201542a0806d298e019c08594b50a220a644bf806480e318740608071071a09fc03389430272469a038c0670daa1874071864900ce1b4c355827f0512083409081c11bba33642a2844b00e2048a090c20d08221d3c9e080c1029601b40df81810241038e10686450c7224a41c480e326c234cca048257027301b46ee4129944a0452091c0c1009e129a08ac0a10001044e2378f4c8013002410b410f803a187403b86450d16245c47a80c681ff3abc75840fb9d4e05b47d140f7826e095206ec76d0b5a08f206dc131132902de037800080ab0fbc00280b700aa01f2062d2f125fa0f7202ac055000a04a405bc45500a902ce9538470815b065437f82de814f054409d8254812f0854905408d80ca484404d407d82d2000203bc077000a37c404691ad00ce0b3c0638047a0c6011a03bc097000a37c404691ad00ce1c9c167801d0c8a03dc03e8077018e205a04bc0051be21154ac592c31be2019c06387f5089611540a182cf003a02645068c63125e00b406d408d816e0b3c02a800508aa006c6f8802d0e4e019c47480c70131019607d841e8087434c22c808d08b6024c021808b0512176ca6880a9014e12a48318fc88087010c0328281012d024e045808d08b6176c229809321a6116414080ad1e6a1fac05984a8815b176c3f584a922c2018c21f8a1681270fbc046d0d30126031c2008093011a116c021845921a6031405481e48127116c22c809323f20dd2049c45b011a022c00082890502434c22c8f350126347ca0190d50f6e1afa049cf3521a602b405982bf01c1023622d90d308b2289422993db12d64404046876901ba123c04989d704ce51bc3f34093a1a6116c512845301ba023400e84590126) (ReplayFast.packedGroup 6 0x2454a4e82fd1dba3cf477f814f0492426202cc059006d01f601b805500b31094345403faab6339c03e8ec11e1e188476e80591e7a0004135803f1b1238da01fc0370a5e000401f805b112e1e5c3cf87dd1062109c2ee86111966091479d8ee3055601dc1794059806e3c3c76e8059015501f6787946f1c6e00dc05a8f3d26b205549628edd1e6e01dc4da851700fa3cea05ad46f1c6e00dc02c82371db9027e2ba809e80c7018c79e80b501cb0024787406380c63c3c05ac1730127024c71b40aba8de38da031c06304c6022c71b816f1d8202ac3168ed080c7018c76880b5050638da05ac0631da205bc3168ec080c700dc2968d8e806f3c9c05a8ec1006e05bc22c8e36806f039476880b51d8200dc79e853100c63c9c22c81df1c6d03963fa8f26801705bc29883190dde167445487af0f3a002a01bcf270fea00da041d1e3052e153c1558082806f3c9c05a8ec1006e018c76880091e1e000412987d90f3a116471b9429108502d679392c31e4e3cf43fa80b71e3a059478786ef017e3c9c03180b51e76183c0298ed101ca144cabd4165817e3c9c03180b7016a3cec3078f1d0c5a3b4418e822d0fae225428c895f1e6d00de09a87f5006d058605d80c0829700249628178810300540404129943e0322074d0d300ae044200fc697003d0186056873480af028c094805701d2052c0308cef1042226c27080e909ca13245c49137175d01860a5805700c21394033827916ad052e094805701d2132445c85af02c207fa02bc05709ca2df402b814b14c9058603380608297015c52b40e980ae03a400180cd09ca00a42e4806100ce1a4c52b836912e1050e0368db2821b060c16f406180ae0014086806101d21c14846812980ae418a030c05709ca13240a1812900c2000c06685ad040619a48f984e11ba22dd20a1c05720c60434002908d0146043402b845509ca13249fb814321010436270800508aa434c0ac80af0e8e0232082c4d107960ffa02bc21121a6052c3a3844f00ae49e408681c318ae05841c495090e9e158408241618422434c02b814b03861d1c0868c57089e4eb4082c00508aa13941d7866c80af052c227810502c24eb402b4161a4520e241aa8218820b052c22784e51b3605840829229039e2dec9d682c70712009c17c41618296113c27290d324f241c427295090e9e131a0a5d0d302b2191c0a54159801226220a5c14b089e54243a790d3064612ec22a84e5168e087c93c9066829754243a784e1000a1154272814b02b253cc13b8507059105660a5860106461b54a84874f089e1384002845509ca434c17c94f304ee1584163850724f21084236925f2049052e869819f079a54243a8874f064612ec227864509ca53cc8af8277275a1584284927902ce2b0c1308d9d14560a6c73841438cd2125c45c8b8282734fb446d87b8824f4c8c33940fb87aa09f205ad2c3000a02d205fc013016e065c07d92c3017e0b348a140fba2824b0c05f40e5863a4ff205fc71505d902de0098063016e4b0c07d81430896116411b861f0446014c4af813901ca049c0888c3523aa1d5c05f8a9281cb257c225823707de0394a90413982a605449f38138824f2ccc09386ef22ea3cf424e9176828705fc00040fb81f609fc5924139855253ca07dcacd0896150411b813927ce25cc07d4139846e09642a080fb817e2d6a05bc013016e0ec405b80530c3e0722072c1a9058e02fc22840b7823a00044af844b001211644c480b701c2176c0d48a16816f34bc05b40ab84e60002031c0131c3a098c0098719142209b201dcba1242a2cb200cc0e92a2d004e000803b003202bc009827f22b21a2c031806703fe031c2d7832326f61722031c03b00021a2c0f280a922b602bc05186690032004c13f91030502067442593ed097612e407d403ba2b2018c8368001015e004c13d901904fe440c1408ea700761f443f280a30ce647e4033915103fe1f2c43e85af06464dec4234063a69a00644bf81e48077097447b861322ba01dc8ad401980260004057824904fe02c48814013800202bc131802d20aa04e480c813b02860aac9cd82c1058a07740f580e50156052c02a8009051201bc919915d1d4e173c031805b006600642208fa30c5e18c4190914d088e004c2a7803a82970aac09d801d20324154131800122060a2c229914d052e1f843ee87f70fa2094c7d1801501b2254486e876122ad050e00080af027204ec75a85db01c104ee869824f00120a2a09cc2870c4204ec09c83e722b504ee753862120aa0004016906d05820ab492f80011e4e306c480413984f6199469286b11e6904be2679370825300a442541279aea048e091849509264492091cf1509223c4a090c43703f104561b58ab6807705bc2bd803b10d9043e17b8bbc81df39bc8fc837881d300a446b40e78732401a071c31505fa3dfa06cc125136226a4574401389ae45742988fa280231884673955b24ae46cc9a4840d081634c400880130e9e1d340ec81db069a03646358d07054903661db82f101121142062c06d23ad030e10e956925bd030647d81e706e203ba058ca97082629f204cc6d726ee1aac1ad40918ace271a03ec0350c22526a038c5690aea28da02fcaed0ded00ae07484c280471ffc4c6400980561874667800900e21dfc02f93c10d9a008c06093652492139c0ec81db03ba)))) (q (q (ReplayFast.packedGroup 6 0x2e0218e7d00ba3dbc44b879b10d61e5c846816d0a9e154485d8065218614c43778319001615f40a085b1217d019684680431cfa3dbc29d836120f60bfc08d8130806b428409f8fe70c3201947b794a510621f6c7f38619006a08bc4d38275218600248464065813601940258138827f17947b7813f0136428430a8d1b218504fe85080350a5e109c418879f2ab6423427b813199ce410a059d377016504567f38fdd0e223fa2041c083177a0454550412382c2043a00dc0ef08aa00e400d81228227010c05440b986420952054c0b91d1e02a422a8e8a817302a4745801b1d26132423d8607032e3a32054c0a9008e3a4a054c4971d21029e3328d75093a10b496184490a76095405c910e812348dc0a587ab0a5a2702046d369018d021e0bd92da80ff0ef41e48369148d01b6036918280571a340154045808a3ada038c16b0b3d01ae0b280ae80b3043c053404f875a0642023c3ef006f19cc03380c7008e00dc30d86710caa205a023c67300ce031c01b805501de07fc00180472036098ca928513009e186c030934d0ce21f0432a81270352068c4d191ad0b5e1bbc7ea404fa3f206c201bc67300ce1994212801b08aa031c2258037000210e401780030122039c0ff867f03fa16bc0d340478fea19cc02a804f28820b3c8d69443008d013e5cb9524808311cc0208112809b01c402c4013802602bc0268013024e0134063804f0ea21d3c00981af036a0e1c0358249021607ac7008194809f013400980c725920282026c013278205a2009c055003a031c036800922a615340438065279e02a40268067035e06d40c980130e8e023426f84b52192019c0c9805503d20814173401380aa00242a68087089e019413186470c8a08d43208013134a04fc26f90c903d1007606381af00da06d40278e290012515422a844b0a8e4f9c000801d0b1a04c403f91e6837b1f3c81141bb88aa00042488b4a800b00147eb401380261c0204cc013013105a600281688143001405040a7800a029a0dcc013049501fe009807e836300143e541ab800a31920d4c0052489069600282ae834700144d540e1800a03820cfc005034906760028a76833700146714197800a0d8a0cac00509510646009830c8317004c33c4187800a066a0c2c0130799060e0098a088303004c5e2416b8026062a0b3c00511c50596002851082b7001426c4159800a06720aac005150104ee0028bec80b3001402c4139800a46f2095c0051785049e0028eb4823b004c4a44119800a2e02088c0052a25043e0028a0681ff0014a7d40f78026245a063c005018d03ae00289e681d300144f940e7800a27b2072c0051365038e00289e281bf00144f840bd8026182a05ac00513f902ae0028a02813f00144fa4093800a27fa048c00513c9021600289f6810300144fd407d800a2802031c00513d1018600284e6803b0014870800080270074002c01321a60564002405780c20b7a002c013071a01f46dd858d0009004e02b90d301d2018c042801315e652cc22e4063802610ec03195208027021407482330102018c8eb8012810b082c6338063000a2b3c2c64083977a0da4087408180c600148698057042218345d089050b1901f606f90d300ae47c2031d0d300ae0444692807d0896018a03ec057252e1d44ad2874f042601f4869860d2052158402b821301d2434c9f383a9009e1d4a03ed0d316a501c655280a319f2310c556405fa9e60fbca7985cf0826017c664845708924b0c0a381d480bf2a9402b805905b6028a02cc8b500e202444df403b9ad6038c073403380b2017c01984551d2e00ec72b805700123a944d380bd0191016601984551d2e00ec72b8e890232347402c80c91d4a243c4b48e9e80bf00cc22a8e970076395c719805f1d12046424d80591d463a9403b812a80bf38cc01984551d2e015424d8ea280b33de474b403b8bca055c1428e89019200ec0c28ea48077055c019844f1d3201dc7518285019239d413d8e6704c6015c22a8e971e5a14bc308842710521e1c3ee8082806700cc74b8e9d00761234751403b80663a5c74e847723f23a6a019ce9d00363a8c74e84911d4100a6894830b2199004e00280130996266407b85b28027001402f8998800b015c00290d302b20472002c029002605cc002402980ae000400990d300ae03ac057824d0222183413183f9042212eca848005010a2f8c4c9874f1a4a1e6c01d880b0c8e0c94040834b06f608745f9401380ae434c0888d2500b2015c80180130c26185c88d80772239004e86980571d1e400c019805904c603ac03e904b16364774117805d0fb2443441786430026044410892050076064407840138146015c00080290896553404f801280fb016411d813a80c7104c8318057024e4102002d0d300ae04740ac806300ae3a3c002842501460004014824d089603c454b89f9017e4eb41688b8326f62b2a002c057000a3ac40ac85db064604e2031c0570026434c00280fe80b3015c08e404d809a2afa01fc4d71b1d00e601c807d1e1d00e60498037007e3b4430c84250072018c13180591e7a0c5c1188ad50fb1018e0578eee80b3010c71b80b5015600dc01f8ed10c32018c30e80591b1e237c03b851302b63b7205ac03f1da209d407240ab806e01f402180ab0a4e3ce2055cf0f006e00fc7688e3704ea34747608063129a) (ReplayFast.packedGroup 6 0x19a453a81ff14da1e0452e8a7300be119c25895212a4a4fac0c586cf252900ae2e780e509b6031c017803900c205740ff8a5d0b5e260444088490942117c015404d83fe0394a0088811092486c017859b2862136c3bb817b03424fd40268a5d14e6017c22f8059093d017e2e780e509b6031c017803900c21ce421d94c080b3199c0bd940110fe21bc44188af0b361ddc26d84810b16161c9008291063e1cea026c0e5005e5004440877709b605ec2cd88492862031c2e7803709461284212845f00320a444448a5d00de00c200cc45100324f045a74019808e11441fc802100320132006c41900b2119400688330f2220a43e684ef084d01662788829084e13b4275878e80af00dc018404d8e0a00c2010c047004201fc3be93690e6e1cd49af89290df2060c314924f00ae031c77d4021808e4f0402c802104fe0e32010d3c126d20164ac580c70efa137c03f8cab06a20e1c2ec81db00424a54397940f069e1bfc06d833102fa0132010cbef01962f941a781810eba18a4458846d106a11c405988cd004203b202cd58b08aa023402f807f0efa020c02c80892782284a02cc77d00be01643db80988107017c02c80cb0efa025c1a48a9680bf016403f958b26d2031c0778db5033101663be958b09be016403f808300be025404cc097152d017e03f958b0c5211249e08099152e017a041c77d010501663be83e90efa01641a580cb01071cbc37d86f9030a562c26f877d0e5e4da435780c714f1016694a86e500b2020c03f86290dad020e03f958b09be020c04ad37714aa484407740838efa025c1b34059847601fcac584c926d20924041809500b2061c4fc94e701a6049c34088ab0fda1e9409180fc812b1df404b40838efa025c94a80830c52092403f9369011a0954664893d11ae04f4349408d80fe32aa041d2950dca1b5c03fd58b09924da409f86cf031a52ec9e0804703ea076c0468351152e043c1b38123010601fc5a780950e46032c1a48bf1069608ec124875d13f2055415b87a1025d02569e0813f011a0d9c54b83512976076c02386cf028a4d7c12880f680ff06349e0808d0106043c06a93690246539c023958b09924c541dd935d00fd023609f8009027e011c367958b0992173c03980a9012a1504224842b0a760954104808d014e058c7884095a6d2031c07740898e5e1acc463407f818240e403f83bf151101ce0398112810f019c004805d02a101ae00e809a80d319a40184045a0c6049c906401d803a11540dd8001092a065c2488ef080170c840054035806a07fc1e7804514f600460088150808b01140b4924f033a02b46c24045947e0054132403580ce00d403480af005a0114937919104ca049c6748125002a014e52c81b8808b00d4034806702d2493c107810d037d00d6033803502b20674927806f24dd00d60188a7b0022014c7f480450069014e18e826f1d8a4dfc029849b1fbd01a653d8031022a1c4401a8011008b049477a803102a6014c1da401180224f0403480a300ba011c0ce8669010e046409380cd015e098c01686bd27460e1c022832500d613fc124816f0ade07740f5905d012a1f8c00a80d91aca45aa043c11920c65412034c0a300220174023803100d21c3404487b906d6423c35e808681130174034801106a2011c018870d014619a4043c0e909b633e400084df171d01a6008924f0826004c04384550bb50046008806902d215340a18087808e026a034c15b0022013e0b48148802301a40ad80110fea115415a401182b601a4008918d056a5484030843b058d0046043806900ba00b42f28ce7002218840448549032a1e0c09389c320760a6c027408780d22ee42f28ae680d3056c03480870fea115488940878a9a01a60238c3100d21a2c618806901de2a9c058406982b6109422a80b680bb019c085813f00ba021c00a81690a66370406f87f500d1037e0338015029a00dc06381070d15021e09f806700ba04e41dd810b026a07fc051853301c2067c06f8ba9010e2eba070c1ff014614cc0ad87710002018422783d101c204ec0738ba5168a034c12d40e18146256c67e86811685017602e87f5023601743fa813f006e019c063816902b60384456825f0632500a070c13f00ba0184673939b01c1017609f805d02b605a42b2911280bb04fc02e815b0001017654f8455027e01742a4413f80ce1df402393c113410176085806700ba14ccaad8dfe80bb2fa48f382c7087606ac02e4139808e1cda098c0cd023215dc0d2410b8dfa042c61380370e6d042e023858f021613f4a90410b8dfa50342ca810b03b21dfc90580550571046eaad8d25003a002c332920d06323da4032c49b1d71007602380308017002c851801d14f62a7c02a80310936004c77a401d82ae51bc005828504f62b0c6128621083a47dc018400b8fea29ec54f8fe900aa002c22a8001092a007477a405d8b1a000201ac22904de200c1818268806300c40218e7c806300d422a8001217e124c21881971de5002e7b780431cfa05bc85f8f6f0016002486183211dca010c73e853703be24b41318a112085002e0218e7d006a002c22590a680173dbc0218e7d211a05b4018805d00163f9c18a948904ea1a0c2f085dd1dca225c85087a90f2e42ec3c394350a9e051a005c0431cfa00d470e80431cfa01747b788970f2e1e1c00591e30261)) (q (ReplayFast.packedGroup 6 0x431a008c019001608a4210802700ae363c023851319123c8400840138032098c00582290026007400488fd0b6a363a009c01300aa007411480090e060064131800b0086090c11787d9105e005413f801715562d54079801f28b24df482e401f80162c0200bc009003a00640058229002e125c24d8e0c802f002c606849d001630b200ac00b045201fc0184011801608a402880290936015a007c00d0016010c05483151c85003617e830904a9002e00e800d0012003402a8019001608a40078011002a02bc0a1804a802b010c114831b14f609cc019401180b2003e0058229001a015400c826304fe003c0a18035024a0184289903d121654949c0850e801f08a438180190086010418d807b045e00cc0648cd70fb10036021814f0452002c00c800f00860a2c124800d21322fec0268016801b00345dc8c4b024a00540168052801f002c02182290022006400f80af0046003c0048a7b01220162011c01f015e0064008800b00122d34021822900460c7485189c11b1d008e02182290045007e00c801100aa002c11480450a26002400f812501ae01b4025c031006a1d7a00fc2290012144c00c804f009629ea007c51300321adc19a82b32792007c092937f001e06f2025c381033501161318019002201540058229008a0494004827f009601866c780550452002438180430066263482888cb018a3c62025c0c50069011613180190022002c0048d8f00f5004600c8011001608a4033926f024e085c5dc4011801608a400c8011015e020c5dc40118032002c1148011008a00345dc8015147d011630e80c2802308a40058043008e0a2c31c826300320044356861d1b8602f41109473008a367c038812700c2012c114920d02060c3c24b9090808b013407c8064802308a40058019024e2ee2005c00b008a42649d791e7074201ac3e0808506a2004407d85430f66028c0758b8519f22dda042c00b008a4ebc1d091e72132011c00881b701f6150c3d9811106a64832035c00b008a4ebc1d0806b002203ec1c340118016011484c801080d7002c0229171011e010c1148591165a06cc0058045011e17ec021822920560a2a022c00b008e01140578085036e01aa042c08500160024008c0110031021663380458016011c0218229010a019c0db8045072e09241458009066e06b4689811d032a04cc20e8030808b002c04281b7008e01141c0812700d50116042804508260f54a659520808b002c0db804700890216005808500320e0404383e4810b002c00c804723aa370400a8031241a0c5c323821d0839020e021822900b205e4040c61d253901960218065197a3da418a9080801704b40058013008608a400c832d03da020454f827301f1019691d80a902e2392201fc0430111002e0418085007e098c057801900aa00c40058064810b020c00c822900aa1c0c0429115012605fc04640939196237c0798116811b41641908f5a810b010c72483211d59020e0428047010600fa044c27304e202a2042c0810031020e021810904ea03ba040c22903da02e46d4407f9f9e126c03a407d814a44548a9842680f708a44a5404d861e013202cc047015e0164010932a809316ac9e0804880df05bc0894049967e01f41fc807f00f61724010884b0032028caa593e50ade207445382db00de15d44b28049168101f604081ff0b5601fc81c80a3010601f467c818f17a1020e2d5802100fe40e40518201010602ac2c1818f0109020e2d5807f2072028c00c808327ce13243348104810716ac010807f2072028c67c818f17a5020603f903901460dbc41187a50f8601ec100801907f20f2409b80810126136c05d92bf02cd020605180210106020403e4083804201fc81c80a30ade020c0558bdd087e33e45e9408380320e740514081839a2f9a03fc01901460fe44fc80e5197a2a0c03d8a7f00422a1433481f28093020402480b480f7414c5a4406380f6001a027cbcf0031007600e815b00c600740274063803a056c22c845500c603c4003406388aa000400e8425017e02dc09895692991007600e806308aa176c05781190896028c07f93db00420674066802d08b210940718b7509aa02fc078827f1e7e04ac0ee91b90e9e15842b78b7880c711542ed81190146112c06682db0ade2f7c031406f81560f2c04f4061824e00c202fc01d241901660e2803080af393c0f08e6280531084014404d862a0322013c027003100be01782ff062a3fd2017cf7d05fa3d4a015c1431b6630c4937401f9f160c6c094400d98de0062003c0a3000e039400f82db001a008402b400d803e003407281ff039a29d2003c0070cd229bc0108a74803f001c53293c114dd00360038a6f004219cc53a86690062008453a80e505a60334057924f14ba0e5c1ea8a7300323f1c530400781ca173c003800d003e03cc066806f015e0e5c53e8112803f173c01b802f00d229d2006c0e50056081c52e868105a625840338a74800f039410385cf09b6239c0178a75206e19a40c483931106220452e8865100a212425184a108be01342528739085e10ec535805901ba007c4b081d1019e034430a87450cfa19ec2a98101000e003202cc06f015e4e6c27f823b14c202c40af404d81ca136c103802f14ea0624442889b0eee299c33f9266805f019c015c5cf006e039426d802f018e00e4030804d0056) (q (ReplayFast.packedGroup 4 0x401880cd0c8e418c08c800d00e615d42f28b530222048401e8db3005e1c1a000c01904c600d400e955b001209fc1448029002a461c009801f00b614b4a2c949f1052008c3ee8143001600041c38325089e00940084035808e191c831801724be017a019c00d000d008e0208023003e01f4009883100b605bca4a400b801603d2018c2ab024d00be08e8048805b0e5c024402980163f7a013c00b200d008e0058f44803f002c728401780163f6a00ac00b1fd1004e0058fc48023002c7f0400f801640ca006c06f04a9002e023800d00b20064007800d0016010c114803f02f2020403c400f801a016400c80110016010c1148273001e00240a18b5502ea007424d8e5a8023002c1148011006200640078009028601d400e849b1f9d00460068058801f0024005804304521c7413983fa801b098c00582290032004c00e800d231a01dc00780111b1e144c04e80c680230044181898e8023002c868830f218d003600682630032004c00e801100ee30c4007c01d0016010c00782fd002a17ac1d387d90f3a18640078043003a090c00581732852390466181771dfa113c01c401580160a4a007c61d008608a4090400d8452010c0098263003a004403b80190016003c01d80410c2608bc3ec882f001a529412a8497005d0036006800b12ae) (ReplayFast.packedGroup 3 0x64f040004003800a000c0458059000e018c057955b003d001e6338003800e002c00c800329925494004805c8007028c000800309ba1ddc00580190aee5484a928bb700ce1dfcab481ff24160eec09b81d903b6256c9a08ba88007002c00c8a6f17622ebc03383712a4a07fc02e81370012000435c82550006044a005c0a3006e002c0b480688017000400c8037001600b41ab800d0bca0d5c019400d814619a4013400b8146100c000801914de2ebc35e837102260034001c02b000603cc00d4003a11e510400b4001823e00640008003008e002c050955b001200840ce81190d7a19a4007400b808e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32245 : (runProg 6 (evenMask 217) (s32245,get4 s32245 0) p32245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h86 h88 h90 h100 h102 h108 h110 h116 h120 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7230,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z4811 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1629,(R Z5562 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6622,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3759,(R Z7502 u88 88),(R Z164 u36 36)⟩,⟨(R u116 Z1006 116),(R (R Z4963 u76 76) u120 120),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1930 38),Z5865,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2815 63),Z6806,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z379,(R Z4096 u76 76),Z7644,Z379⟩,⟨Z1292,Z5174,Z1292,Z1292⟩,⟨Z2113,Z6138,Z2113,Z2113⟩,⟨(R u127 Z3162 127),(R Z6967 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4646,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1425,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1425,Z1425⟩,⟨Z2300,(R Z6399 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3300 127),Z7106,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z7264,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4877,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5694,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6695 u110 110),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,(R Z7529 u88 88),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),(R Z5004 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1948 38),Z6000,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2927 49),(R Z6835 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4190 u22 22) u86 86),Z7676,(R u65 Z434 65)⟩,⟨Z1308,(R (R Z5204 u22 22) u86 86),Z1308,Z1308⟩,⟨Z2144,Z6186,Z2144,Z2144⟩,⟨Z3208,Z6990,Z3208,Z3208⟩⟩,⟨⟨Z693,(R Z4710 u120 120),Z693,Z693⟩,⟨Z1478,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1478,Z1478⟩,⟨(R u38 Z2353 38),(R Z6478 u110 110),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3392,Z7129,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R (R Z7316 u88 88) u110 110),(R u1 Z45 1)⟩,⟨Z935,(R (R Z4901 u120 120) u124 124),Z935,Z935⟩,⟨(R u100 Z1799 100),(R (R Z5750 u120 120) u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),(R Z6734 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3878,(R (R Z7563 u88 88) u110 110),(R Z294 u86 86)⟩,⟨(R Z1177 u88 88),(R Z5043 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2025,(R Z6046 u88 88),Z2025,Z2025⟩,⟨Z2984,Z6894,Z2984,Z2984⟩⟩,⟨⟨Z482,(R (R (R Z4304 u22 22) u86 86) u120 120),Z7716,Z482⟩,⟨Z1381,(R (R Z5320 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2182,Z6231,Z2182,Z2182⟩,⟨(R u63 Z3238 63),(R Z7033 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4745 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1504,(R Z5427 u90 90),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6542,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3455,(R Z7169 u110 110),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R Z7404 u88 88),(R u65 Z115 65)⟩,⟨Z969,(R (R (R Z4939 u22 22) u76 76) u86 86),Z969,Z969⟩,⟨(R u38 Z1873 38),(R Z5833 u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2745 113),Z6763,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4034,Z7595,(R u79 Z340 79)⟩,⟨Z1236,(R (R (R Z5085 u22 22) u86 86) u120 120),Z1236,Z1236⟩,⟨(R u100 Z2063 100),(R Z6087 u110 110),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3037 63),(R Z6932 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,Z7757,(R u79 Z550 79)⟩,⟨Z1402,(R (R Z5345 u22 22) u86 86),Z1402,Z1402⟩,⟨(R Z2240 u108 108),(R Z6354 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3260 127),Z7081,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4787 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1549 u90 90),(R Z5503 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2511 49),Z6572,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3503,(R Z7206 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7237,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z4819 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1645,(R (R Z5581 u90 90) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2538 113),Z6631,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z173,Z3763,(R Z7506 u88 88),Z173⟩,⟨(R u116 Z1016 116),(R (R Z4967 u76 76) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z1934 38),Z5947,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),Z6818,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z392,(R Z4106 u76 76),Z7650,Z392⟩,⟨Z1296,Z5183,Z1296,Z1296⟩,⟨Z2122,Z6146,Z2122,Z2122⟩,⟨(R u127 Z3166 127),Z6972,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4660,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5393 u22 22) u86 86),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2318,Z6418,Z2318,Z2318⟩,⟨Z3320,Z7111,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7276,(R u65 Z32 65)⟩,⟨Z864,Z4883,Z864,Z864⟩,⟨(R u100 Z1752 100),(R Z5729 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2575 113),Z6710,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R Z7538 u88 88),(R u65 Z227 65)⟩,⟨Z1075,(R (R Z5009 u76 76) u120 120),Z1075,Z1075⟩,⟨Z1998,(R Z6015 u110 110),Z1998,Z1998⟩,⟨(R u113 Z2943 113),(R Z6844 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4262 u22 22) u86 86),Z7687,(R u65 Z446 65)⟩,⟨Z1345,(R Z5222 u90 90),Z1345,Z1345⟩,⟨(R u44 Z2148 44),Z6198,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3216,(R Z6997 u110 110),Z3216,Z3216⟩⟩,⟨⟨Z697,Z4720,Z697,Z697⟩,⟨Z1482,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1482,Z1482⟩,⟨(R u38 Z2359 38),Z6494,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3412,Z7135,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7331,(R u65 Z65 65)⟩,⟨Z948,(R Z4910 u76 76),Z948,Z948⟩,⟨(R u100 Z1845 100),(R Z5820 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z6738,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3882,Z7571,(R (R Z298 u86 86) u102 102)⟩,⟨Z1187,(R (R Z5052 u76 76) u124 124),Z1187,Z1187⟩,⟨Z2030,Z6059,Z2030,Z2030⟩,⟨Z2990,Z6905,Z2990,Z2990⟩⟩,⟨⟨Z492,(R Z4364 u124 124),(R Z7729 u110 110),Z492⟩,⟨Z1389,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1389,Z1389⟩,⟨(R Z2186 u108 108),(R Z6280 u110 110),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3244 63),Z7041,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4752 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1512,Z5457,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3462,Z7177,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,Z7422,(R u65 Z127 65)⟩,⟨Z973,(R (R (R Z4945 u22 22) u76 76) u86 86),Z973,Z973⟩,⟨Z1912,(R Z5840 u120 120),Z1912,Z1912⟩,⟨(R u38 Z2767 38),Z6769,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7611,(R u79 Z346 79)⟩,⟨Z1259,(R Z5111 u90 90),Z1259,Z1259⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z6948 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4506 u124 124),Z7768,(R u79 Z557 79)⟩,⟨Z1406,(R (R Z5352 u22 22) u86 86),Z1406,Z1406⟩,⟨(R u44 Z2246 44),(R Z6363 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3265 63),(R Z7085 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4793 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5509 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6587 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3525,(R Z7214 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7244 u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R Z4836 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1656 u88 88),Z5628,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2547 49),Z6648,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3774,(R Z7512 u88 88),(R u100 Z180 100)⟩,⟨Z1038,(R (R Z4973 u76 76) u90 90),Z1038,Z1038⟩,⟨(R u38 Z1938 38),Z5962,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2875,(R Z6825 u110 110),Z2875,Z2875⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4116 u76 76) u124 124),Z7658,(R Z402 u88 88)⟩,⟨Z1300,(R (R Z5193 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2135,(R Z6156 u110 110),Z2135,Z2135⟩,⟨Z3195,Z6976,Z3195,Z3195⟩⟩,⟨⟨Z669,Z4680,Z669,Z669⟩,⟨Z1454,(R (R Z5398 u22 22) u86 86),Z1454,Z1454⟩,⟨(R Z2342 u110 110),Z6442,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3326,Z7117,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7289 u110 110),(R u1 Z37 1)⟩,⟨Z888,Z4889,Z888,Z888⟩,⟨(R Z1786 u36 36),(R Z5735 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),Z6719,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R Z7545 u88 88),(R u65 Z238 65)⟩,⟨Z1141,(R Z5031 u76 76),Z1141,Z1141⟩,⟨Z2004,Z6027,Z2004,Z2004⟩,⟨(R u113 Z2953 113),Z6867,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4282 u22 22) u86 86),(R Z7693 u110 110),(R u65 Z452 65)⟩,⟨Z1364,Z5292,Z1364,Z1364⟩,⟨(R u44 Z2152 44),Z6207,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3225,Z7009,Z3225,Z3225⟩⟩,⟨⟨Z708,(R Z4733 u76 76),Z708,Z708⟩,⟨Z1494,(R (R Z5414 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2364,(R Z6519 u110 110),Z2364,Z2364⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,Z7343,(R u65 Z69 65)⟩,⟨Z952,(R (R (R Z4921 u22 22) u76 76) u86 86),Z952,Z952⟩,⟨(R u100 Z1851 100),Z5824,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2727 113),(R Z6750 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,Z7578,(R u15 Z305 15)⟩,⟨Z1191,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1191,Z1191⟩,⟨Z2038,Z6067,Z2038,Z2038⟩,⟨(R Z3012 u124 124),Z6910,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4408 u90 90),Z7741,(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1394,Z1394⟩,⟨(R u44 Z2191 44),Z6311,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3250 127),Z7046,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4761,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1522 u22 22),(R Z5486 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u44 Z2465 44),(R Z6556 u110 110),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3488,Z7186,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R Z7490 u88 88),Z139⟩,⟨Z981,(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),Z981,Z981⟩,⟨(R Z1920 u102 102),Z5853,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6793 u88 88),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z360,(R (R Z4068 u76 76) u90 90),(R Z7628 u110 110),Z360⟩,⟨(R Z1282 u90 90),Z5144,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2102,(R Z6114 u88 88),Z2102,Z2102⟩,⟨(R Z3093 u52 52),(R (R Z6955 u88 88) u110 110),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4542 u120 120),(R Z7813 u110 110),(R u44 Z581 44)⟩,⟨Z1410,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1410,Z1410⟩,⟨(R u44 Z2254 44),(R Z6374 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3269 63),(R Z7094 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5519 u90 90) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6603,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3547,Z7218,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7250,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4855,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5648 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6660 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z194,Z3828,(R Z7522 u88 88),Z194⟩,⟨Z1063,(R Z4980 u76 76),Z1063,Z1063⟩,⟨(R u38 Z1942 38),Z5990,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2884 u52 52),Z6830,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z406,Z4168,(R Z7669 u110 110),Z406⟩,⟨Z1304,(R (R Z5197 u22 22) u86 86),Z1304,Z1304⟩,⟨(R u44 Z2139 44),Z6167,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3199,Z6982,Z3199,Z3199⟩⟩,⟨⟨Z689,Z4694,Z689,Z689⟩,⟨Z1467,(R (R Z5402 u22 22) u86 86),Z1467,Z1467⟩,⟨Z2347,Z6455,Z2347,Z2347⟩,⟨Z3352,Z7121,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7309 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4893,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1791,(R Z5740 u120 120),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6727 u110 110),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z249,Z3868,(R Z7551 u88 88),Z249⟩,⟨Z1168,(R Z5036 u76 76),Z1168,Z1168⟩,⟨Z2015,Z6035,Z2015,Z2015⟩,⟨Z2965,(R Z6887 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R Z4294 u22 22) u86 86),(R Z7708 u110 110),Z472⟩,⟨Z1371,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1371,Z1371⟩,⟨Z2156,(R Z6220 u110 110),Z2156,Z2156⟩,⟨(R Z3229 u110 110),(R Z7018 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z718,(R Z4738 u76 76),Z718,Z718⟩,⟨Z1499,(R Z5418 u90 90),Z1499,Z1499⟩,⟨(R u38 Z2368 38),Z6536,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3437,Z7157,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7361,Z88⟩,⟨Z964,(R Z4930 u76 76),Z964,Z964⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5828,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2738 113),Z6754,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3994 u90 90),Z7587,(R u79 Z328 79)⟩,⟨Z1201,(R (R Z5081 u22 22) u86 86),Z1201,Z1201⟩,⟨(R u38 Z2045 38),Z6075,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3016 u90 90),Z6921,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z512,Z4456,(R Z7750 u110 110),Z512⟩,⟨Z1398,(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),Z1398,Z1398⟩,⟨Z2231,(R Z6334 u110 110),Z2231,Z2231⟩,⟨(R u127 Z3254 127),Z7057,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4781 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1536,(R Z5496 u120 120),Z1536,Z1536⟩,⟨(R (R Z2503 u108 108) u110 110),Z6566,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3495,(R Z7202 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z153,Z3746,(R (R Z7497 u88 88) u110 110),Z153⟩,⟨Z998,(R Z4953 u76 76),Z998,Z998⟩,⟨(R u38 Z1926 38),(R Z5858 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2806,(R Z6799 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z372,(R Z4076 u76 76),Z7636,Z372⟩,⟨Z1287,Z5167,Z1287,Z1287⟩,⟨Z2108,Z6130,Z2108,Z2108⟩,⟨(R u127 Z3151 127),Z6960,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4634,(R Z7839 u110 110),(R u15 Z621 15)⟩,⟨Z1414,(R (R Z5367 u22 22) u86 86),Z1414,Z1414⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z6387 u88 88) u110 110),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3273 63),Z7098,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4806,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,(R Z5535 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3560,Z7226,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7231,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4812,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1630,(R Z5566 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2535 113),Z6623,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3760,(R Z7503 u88 88),(R Z165 u36 36)⟩,⟨Z1010,(R (R Z4964 u76 76) u124 124),Z1010,Z1010⟩,⟨(R u38 Z1931 38),(R (R Z5869 u120 120) u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2826 63),Z6808,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z380,(R Z4098 u76 76),Z7645,Z380⟩,⟨Z1293,(R Z5175 u120 120),Z1293,Z1293⟩,⟨Z2115,Z6139,Z2115,Z2115⟩,⟨(R u127 Z3163 127),Z6969,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4652,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5372 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2305,Z6406,Z2305,Z2305⟩,⟨(R (R Z3316 u120 120) u124 124),Z7107,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7268 u110 110),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4878,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5726,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6696 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R Z7530 u88 88),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),(R Z5005 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1950 38),Z6003,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2930 49),Z6837,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4242 u120 120),Z7677,(R u65 Z437 65)⟩,⟨Z1311,(R (R (R Z5205 u22 22) u86 86) u120 120),Z1311,Z1311⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨Z3210,Z6991,Z3210,Z3210⟩⟩,⟨⟨Z694,(R Z4714 u124 124),Z694,Z694⟩,⟨Z1479,(R (R Z5407 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u38 Z2356 38),Z6486,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3395,Z7130,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R Z7318 u88 88),(R u65 Z62 65)⟩,⟨Z939,(R (R (R Z4905 u22 22) u76 76) u86 86),Z939,Z939⟩,⟨(R u100 Z1800 100),Z5817,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),Z6735,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3879,(R Z7566 u88 88),(R Z295 u102 102)⟩,⟨(R Z1179 u88 88),(R (R Z5044 u76 76) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2027,Z6050,Z2027,Z2027⟩,⟨Z2986,Z6900,Z2986,Z2986⟩⟩,⟨⟨Z483,(R (R (R Z4306 u22 22) u86 86) u124 124),Z7717,Z483⟩,⟨Z1382,(R (R Z5322 u22 22) u86 86),Z1382,Z1382⟩,⟨(R (R Z2183 u108 108) u110 110),Z6246,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u63 Z3239 63),Z7036,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4747 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1506,(R Z5430 u90 90),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6543,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,Z7172,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R Z7410 u88 88),(R u65 Z116 65)⟩,⟨Z970,(R (R (R Z4940 u22 22) u76 76) u86 86),Z970,Z970⟩,⟨(R u38 Z1875 38),(R (R Z5835 u120 120) u124 124),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2750,(R Z6765 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),(R Z4038 u120 120),Z7596,(R u79 Z341 79)⟩,⟨Z1247,(R (R (R Z5086 u22 22) u86 86) u124 124),Z1247,Z1247⟩,⟨Z2065,(R Z6088 u110 110),Z2065,Z2065⟩,⟨(R u127 Z3056 127),Z6939,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4498,Z7758,(R u79 Z551 79)⟩,⟨Z1403,(R (R Z5348 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2241,(R Z6358 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3261 127),(R Z7082 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4788 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5504 u124 124),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2513 49),Z6575,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3505,(R Z7208 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7238,(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z4822 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),Z5601,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2540 113),(R Z6639 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3764,(R (R Z7508 u88 88) u110 110),(R u100 Z174 100)⟩,⟨(R Z1017 u88 88),(R (R Z4968 u76 76) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1935 38),Z5955,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2850 127),Z6819,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z394,(R Z4108 u76 76),Z7651,Z394⟩,⟨Z1297,Z5186,Z1297,Z1297⟩,⟨Z2130,Z6147,Z2130,Z2130⟩,⟨Z3177,Z6973,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R Z4668 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R Z5394 u22 22) u86 86) u120 120),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2319,Z6423,Z2319,Z2319⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7277,(R u65 Z34 65)⟩,⟨(R Z885 u22 22),Z4885,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u100 Z1753 100),(R Z5730 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2576 113),Z6711,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7539 u88 88),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5010 u76 76) u124 124),Z1129,Z1129⟩,⟨Z1999,(R Z6016 u110 110),Z1999,Z1999⟩,⟨(R u113 Z2946 113),Z6846,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4266 u22 22) u86 86),Z7689,(R u65 Z447 65)⟩,⟨Z1355,Z5236,Z1355,Z1355⟩,⟨(R u44 Z2149 44),Z6199,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3218,Z6999,Z3218,Z3218⟩⟩,⟨⟨Z702,(R (R Z4722 u120 120) u124 124),Z702,Z702⟩,⟨Z1490,(R (R Z5411 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2361,Z6495,Z2361,Z2361⟩,⟨Z3413,Z7136,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,Z7336,(R u65 Z66 65)⟩,⟨Z949,(R Z4917 u76 76),Z949,Z949⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5821 u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2700,Z6741,Z2700,Z2700⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3883,(R Z7574 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨Z1188,(R (R (R Z5054 u76 76) u120 120) u124 124),Z1188,Z1188⟩,⟨(R u38 Z2032 38),Z6062,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2991,Z6906,Z2991,Z2991⟩⟩,⟨⟨Z503,(R Z4394 u90 90),Z7732,Z503⟩,⟨Z1390,(R (R Z5326 u22 22) u86 86),Z1390,Z1390⟩,⟨(R Z2187 u110 110),Z6291,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3247 63),Z7042,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4754 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1513,Z5458,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,Z7178,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7443,(R u65 Z128 65)⟩,⟨Z975,(R (R (R Z4946 u22 22) u76 76) u86 86),Z975,Z975⟩,⟨Z1917,Z5843,Z1917,Z1917⟩,⟨(R Z2775 u22 22),Z6772,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z353,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7614 u110 110),Z353⟩,⟨Z1260,(R (R Z5112 u90 90) u120 120),Z1260,Z1260⟩,⟨Z2089,Z6099,Z2089,Z2089⟩,⟨(R u127 Z3063 127),(R Z6949 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4508 u124 124),Z7796,(R Z562 u76 76)⟩,⟨Z1407,(R (R Z5356 u22 22) u86 86),Z1407,Z1407⟩,⟨(R u44 Z2248 44),(R Z6364 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3266 63),(R Z7088 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4794 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6588 u110 110),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3536,Z7215,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7246,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4838,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1657 u88 88),(R Z5636 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2548 49),Z6651,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3813,(R Z7515 u88 88),(R u100 Z183 100)⟩,⟨(R Z1045 u22 22),(R (R Z4975 u76 76) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z1939 38),(R Z5974 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2880 u52 52),Z6827,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4118 u76 76),Z7660,(R Z403 u88 88)⟩,⟨Z1301,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1301,Z1301⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨Z3196,(R Z6978 u110 110),Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4682 u120 120),Z671,Z671⟩,⟨Z1464,(R (R Z5399 u22 22) u86 86),Z1464,Z1464⟩,⟨(R Z2343 u110 110),Z6446,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3327,Z7118,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7292,(R u1 Z38 1)⟩,⟨(R Z889 u22 22),Z4890,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1787 u36 36),(R Z5736 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6720,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z7546 u88 88),(R u65 Z239 65)⟩,⟨Z1142,(R Z5032 u76 76),Z1142,Z1142⟩,⟨Z2006,Z6030,Z2006,Z2006⟩,⟨(R u113 Z2955 113),(R Z6879 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,(R (R Z4286 u22 22) u86 86),Z7695,Z455⟩,⟨Z1366,Z5294,Z1366,Z1366⟩,⟨Z2153,Z6210,Z2153,Z2153⟩,⟨(R Z3226 u110 110),(R Z7012 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z709,(R (R (R Z4735 u22 22) u76 76) u86 86),Z709,Z709⟩,⟨Z1495,(R (R (R (R Z5415 u22 22) u86 86) u120 120) u124 124),Z1495,Z1495⟩,⟨(R u38 Z2365 38),Z6530,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3432,Z7151,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,Z7352,(R u65 Z70 65)⟩,⟨Z960,(R (R Z4923 u76 76) u90 90),Z960,Z960⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5825 u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2731 113),Z6751,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3978,Z7580,(R u15 Z308 15)⟩,⟨Z1192,(R (R Z5076 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2039,Z6070,Z2039,Z2039⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6913 u110 110),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4410 u90 90) u120 120),(R Z7744 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨Z1395,(R (R (R Z5333 u22 22) u86 86) u90 90),Z1395,Z1395⟩,⟨Z2215,Z6315,Z2215,Z2215⟩,⟨(R u127 Z3251 127),(R Z7049 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4762,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1525 u22 22),Z5487,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2478,Z6562,Z2478,Z2478⟩,⟨Z3489,Z7191,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7491 u88 88),Z141⟩,⟨Z982,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),Z982,Z982⟩,⟨(R Z1922 u102 102),(R Z5854 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z6794 u88 88),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z365,(R Z4070 u76 76),(R Z7629 u110 110),Z365⟩,⟨(R Z1283 u90 90),(R Z5145 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2104,Z6118,Z2104,Z2104⟩,⟨(R u63 Z3127 63),(R Z6957 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4546 u124 124),(R Z7828 u110 110),(R u44 Z585 44)⟩,⟨Z1411,(R (R Z5362 u22 22) u86 86),Z1411,Z1411⟩,⟨(R u44 Z2255 44),(R Z6375 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3270 63),Z7095,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4798 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5525 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6604,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3553,Z7220,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7253 u110 110),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4856 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5650 u120 120) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6667,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R Z7523 u88 88),(R u1 Z200 1)⟩,⟨Z1064,(R Z4987 u76 76),Z1064,Z1064⟩,⟨(R u38 Z1943 38),Z5991,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2912,Z6831,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z4174,Z7671,(R u1 Z414 1)⟩,⟨Z1305,(R (R Z5200 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u44 Z2140 44),Z6174,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3200,Z6984,Z3200,Z3200⟩⟩,⟨⟨Z690,Z4696,Z690,Z690⟩,⟨Z1469,(R (R Z5403 u22 22) u86 86),Z1469,Z1469⟩,⟨(R u38 Z2350 38),Z6466,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3355,(R Z7124 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7310 u88 88),(R u1 Z42 1)⟩,⟨Z917,Z4894,Z917,Z917⟩,⟨(R u100 Z1796 100),(R Z5741 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),Z6729,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3873,(R Z7555 u88 88),(R u38 Z262 38)⟩,⟨Z1171,(R Z5038 u76 76),Z1171,Z1171⟩,⟨Z2016,Z6039,Z2016,Z2016⟩,⟨Z2977,Z6889,Z2977,Z2977⟩⟩,⟨⟨Z475,(R (R Z4298 u22 22) u86 86),Z7710,Z475⟩,⟨Z1375,(R (R Z5314 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2170,Z6226,Z2170,Z2170⟩,⟨(R u63 Z3232 63),Z7020,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4740 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1500,(R Z5419 u90 90),Z1500,Z1500⟩,⟨Z2371,Z6538,Z2371,Z2371⟩,⟨Z3451,(R Z7159 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,Z7381,(R u1 Z91 1)⟩,⟨Z965,(R (R Z4935 u76 76) u124 124),Z965,Z965⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5829 u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2739 113),Z6757,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,Z7588,(R u79 Z331 79)⟩,⟨Z1202,(R (R Z5082 u22 22) u86 86),Z1202,Z1202⟩,⟨(R u38 Z2046 38),Z6076,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3017 u90 90) u124 124),Z6922,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4458 u120 120),Z7752,(R u15 Z518 15)⟩,⟨Z1399,(R (R (R (R Z5338 u22 22) u86 86) u90 90) u124 124),Z1399,Z1399⟩,⟨(R Z2236 u108 108),Z6343,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3256 127),Z7058,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4784 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1542,(R Z5497 u124 124),Z1542,Z1542⟩,⟨(R Z2505 u108 108),Z6567,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3496,(R Z7203 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z158,Z3749,(R Z7499 u88 88),Z158⟩,⟨(R u116 Z1000 116),(R Z4955 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1927 38),Z5859,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2808 63),(R (R Z6802 u88 88) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z375,(R Z4078 u76 76),(R Z7639 u110 110),Z375⟩,⟨Z1289,Z5168,Z1289,Z1289⟩,⟨Z2109,Z6131,Z2109,Z2109⟩,⟨(R u127 Z3152 127),Z6961,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4636,Z7842,(R u15 Z622 15)⟩,⟨Z1415,(R (R Z5368 u22 22) u86 86),Z1415,Z1415⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z6388 u88 88) u110 110),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3274 63),Z7100,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4807,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1617,(R (R Z5539 u90 90) u120 120),Z1617,Z1617⟩,⟨(R u113 Z2531 113),(R Z6614 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3563,Z7227,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7234 u110 110),(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4813 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1631,(R (R Z5569 u90 90) u120 120),Z1631,Z1631⟩,⟨(R u113 Z2536 113),Z6624,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3761,(R Z7504 u88 88),(R Z166 u36 36)⟩,⟨(R u116 Z1011 116),(R Z4965 u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1932 38),Z5887,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),Z6816,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z383,(R Z4100 u76 76),Z7646,Z383⟩,⟨Z1294,Z5178,Z1294,Z1294⟩,⟨Z2116,Z6140,Z2116,Z2116⟩,⟨(R u127 Z3164 127),Z6970,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4656,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5390 u22 22) u86 86),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2316,Z6410,Z2316,Z2316⟩,⟨Z3317,Z7108,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7270,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4879,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,Z5727,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z6698 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3843,(R Z7532 u88 88),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),(R Z5006 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,Z6007,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6838,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4254 u22 22) u86 86),(R Z7683 u110 110),(R u65 Z440 65)⟩,⟨Z1341,(R (R (R Z5206 u22 22) u86 86) u124 124),Z1341,Z1341⟩,⟨Z2146,Z6194,Z2146,Z2146⟩,⟨Z3212,Z6993,Z3212,Z3212⟩⟩,⟨⟨Z695,(R Z4716 u124 124),Z695,Z695⟩,⟨Z1480,(R (R Z5408 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u38 Z2357 38),Z6487,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3397,Z7131,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7319 u88 88),(R u65 Z63 65)⟩,⟨Z940,(R (R Z4907 u76 76) u90 90),Z940,Z940⟩,⟨Z1808,Z5818,Z1808,Z1808⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6736,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3880,Z7567,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5045 u76 76) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2028,Z6054,Z2028,Z2028⟩,⟨Z2988,(R Z6903 u88 88),Z2988,Z2988⟩⟩,⟨⟨Z484,(R (R (R Z4308 u22 22) u86 86) u124 124),Z7722,Z484⟩,⟨Z1387,(R (R Z5323 u22 22) u86 86),Z1387,Z1387⟩,⟨(R (R Z2184 u108 108) u110 110),Z6255,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R u63 Z3241 63),(R Z7039 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4748 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1507,(R Z5441 u124 124),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6544,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,(R Z7174 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7412,(R u65 Z117 65)⟩,⟨Z971,(R (R (R Z4941 u22 22) u76 76) u86 86),Z971,Z971⟩,⟨Z1897,Z5838,Z1897,Z1897⟩,⟨Z2753,Z6767,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),(R Z4042 u124 124),Z7604,(R u79 Z343 79)⟩,⟨Z1248,(R (R Z5087 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u100 Z2074 100),Z6095,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3057 127),(R Z6946 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4500,(R Z7764 u110 110),(R u79 Z555 79)⟩,⟨Z1404,(R (R (R Z5349 u22 22) u86 86) u120 120),Z1404,Z1404⟩,⟨(R u44 Z2243 44),(R Z6359 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3262 127),(R Z7083 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4791 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5506 u120 120) u124 124),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6579,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,(R (R Z7211 u88 88) u110 110),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,Z7240,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R (R Z4823 u90 90) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),Z5604,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,(R Z6640 u110 110),Z2541,Z2541⟩⟩,⟨⟨(R u100 Z177 100),Z3765,(R Z7510 u88 88),(R u100 Z177 100)⟩,⟨Z1023,(R (R Z4971 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u38 Z1936 38),Z5958,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2852 127),Z6821,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4110 u76 76) u120 120),Z7653,(R Z400 u88 88)⟩,⟨Z1298,(R Z5187 u120 120),Z1298,Z1298⟩,⟨Z2133,(R Z6154 u110 110),Z2133,Z2133⟩,⟨Z3190,Z6974,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z659 79),Z4672,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z5395 u22 22) u86 86) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2338,(R Z6434 u110 110),Z2338,Z2338⟩,⟨Z3324,(R Z7114 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7282,Z35⟩,⟨(R Z886 u22 22),(R Z4886 u120 120),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1763 u102 102),Z5732,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),Z6714,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R (R Z7542 u88 88) u110 110),(R u65 Z233 65)⟩,⟨Z1130,(R Z5029 u76 76),Z1130,Z1130⟩,⟨Z2001,Z6023,Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6847,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4270 u22 22) u86 86),Z7690,(R u65 Z449 65)⟩,⟨Z1356,(R Z5245 u124 124),Z1356,Z1356⟩,⟨(R u44 Z2150 44),Z6202,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3221,Z7000,Z3221,Z3221⟩⟩,⟨⟨Z703,(R Z4730 u124 124),Z703,Z703⟩,⟨Z1491,(R (R (R Z5412 u22 22) u86 86) u120 120),Z1491,Z1491⟩,⟨(R u38 Z2362 38),Z6511,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3417,Z7144,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R Z7339 u110 110),(R u65 Z67 65)⟩,⟨Z950,(R (R Z4918 u76 76) u120 120),Z950,Z950⟩,⟨(R u100 Z1848 100),Z5822,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),Z6747,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3884,Z7576,Z300⟩,⟨Z1189,(R (R Z5057 u22 22) u86 86),Z1189,Z1189⟩,⟨(R u38 Z2033 38),Z6063,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2997,Z6907,Z2997,Z2997⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4396 u90 90),Z7734,(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1392,Z1392⟩,⟨(R (R Z2188 u108 108) u110 110),Z6298,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u127 Z3248 127),Z7043,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4756,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1516,Z5460,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6554 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7181,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,Z7446,(R u65 Z129 65)⟩,⟨Z976,(R (R (R Z4947 u22 22) u76 76) u86 86),Z976,Z976⟩,⟨(R Z1918 u102 102),(R Z5847 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6775 u110 110),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z356,(R Z4064 u76 76),Z7617,Z356⟩,⟨Z1273,(R Z5135 u120 120),Z1273,Z1273⟩,⟨Z2090,Z6102,Z2090,Z2090⟩,⟨(R Z3068 u124 124),(R Z6951 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z579,Z4522,(R Z7799 u110 110),Z579⟩,⟨Z1408,(R (R Z5359 u22 22) u86 86),Z1408,Z1408⟩,⟨(R u44 Z2249 44),(R Z6367 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3267 63),(R (R Z7091 u88 88) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4795 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5514 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6595,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,Z7216,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7247,(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4852,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6658 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3823,(R (R Z7518 u88 88) u110 110),(R u100 Z186 100)⟩,⟨(R Z1046 u22 22),(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z1940 38),Z5978,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2881 u52 52),Z6828,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4126 u22 22) u86 86),(R Z7663 u110 110),(R Z404 u88 88)⟩,⟨Z1302,(R (R Z5195 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u44 Z2137 44),Z6163,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3197,Z6980,Z3197,Z3197⟩⟩,⟨⟨Z683,(R Z4686 u124 124),Z683,Z683⟩,⟨Z1465,(R (R (R Z5400 u22 22) u86 86) u120 120),Z1465,Z1465⟩,⟨(R Z2344 u110 110),Z6447,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3328,Z7119,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7307 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4891 u120 120),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1788 u36 36),Z5738,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6721,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z244,Z3864,(R (R Z7548 u88 88) u110 110),Z244⟩,⟨Z1154,(R (R Z5033 u76 76) u120 120),Z1154,Z1154⟩,⟨Z2007,Z6031,Z2007,Z2007⟩,⟨(R u113 Z2956 113),(R Z6880 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R (R Z4290 u22 22) u86 86),Z7696,Z459⟩,⟨Z1369,Z5303,Z1369,Z1369⟩,⟨Z2154,Z6211,Z2154,Z2154⟩,⟨(R Z3227 u110 110),Z7014,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z711,(R Z4736 u76 76),Z711,Z711⟩,⟨Z1496,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1496,Z1496⟩,⟨(R u38 Z2366 38),Z6534,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3433,(R Z7154 u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,Z7355,(R u65 Z71 65)⟩,⟨Z961,(R Z4924 u76 76),Z961,Z961⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5826 u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u113 Z2732 113),Z6752,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3986 u22 22) u86 86),Z7581,(R u15 Z309 15)⟩,⟨Z1199,(R (R Z5077 u22 22) u86 86),Z1199,Z1199⟩,⟨Z2040,Z6071,Z2040,Z2040⟩,⟨(R (R Z3014 u90 90) u124 124),Z6915,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4420 u90 90),Z7746,(R Z510 u90 90)⟩,⟨Z1396,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1396,Z1396⟩,⟨Z2229,Z6323,Z2229,Z2229⟩,⟨(R u127 Z3252 127),Z7051,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4768 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1529,(R Z5491 u120 120),Z1529,Z1529⟩,⟨(R (R Z2501 u108 108) u110 110),Z6563,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3491,Z7195,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z146,Z3742,(R Z7492 u88 88),Z146⟩,⟨Z984,(R (R (R Z4951 u22 22) u76 76) u86 86),Z984,Z984⟩,⟨Z1923,Z5856,Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6795 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z366,(R Z4072 u76 76),Z7632,Z366⟩,⟨(R Z1285 u90 90),(R Z5146 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2105,Z6122,Z2105,Z2105⟩,⟨(R u63 Z3128 63),(R Z6958 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,Z4622,(R Z7829 u110 110),Z586⟩,⟨Z1412,(R (R Z5365 u22 22) u86 86),Z1412,Z1412⟩,⟨(R u44 Z2258 44),(R Z6376 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3271 63),Z7096,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,Z4802,Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5529 u90 90) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6606,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3555,(R Z7223 u110 110),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z7255,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4857 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5660 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6670,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R Z7524 u88 88),(R u1 Z201 1)⟩,⟨Z1065,(R (R Z4988 u76 76) u120 120),Z1065,Z1065⟩,⟨(R u38 Z1944 38),Z5995,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2920 49),Z6832,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4178 u120 120),Z7672,(R u1 Z415 1)⟩,⟨Z1306,(R (R Z5201 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2142,(R Z6178 u88 88),Z2142,Z2142⟩,⟨Z3201,Z6985,Z3201,Z3201⟩⟩,⟨⟨Z691,(R Z4698 u120 120),Z691,Z691⟩,⟨Z1470,(R (R Z5404 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2351,Z6467,Z2351,Z2351⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7311 u88 88),(R u1 Z43 1)⟩,⟨Z922,(R Z4898 u120 120),Z922,Z922⟩,⟨(R u100 Z1797 100),(R Z5747 u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),Z6730,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3874,(R Z7556 u88 88),Z275⟩,⟨Z1174,(R (R Z5039 u76 76) u120 120),Z1174,Z1174⟩,⟨Z2019,Z6042,Z2019,Z2019⟩,⟨Z2978,Z6890,Z2978,Z2978⟩⟩,⟨⟨Z478,(R (R Z4300 u22 22) u86 86),Z7711,Z478⟩,⟨Z1376,(R (R Z5315 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2171,Z6227,Z2171,Z2171⟩,⟨(R u63 Z3235 63),Z7021,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4743 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1501,(R Z5420 u90 90),Z1501,Z1501⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨Z3452,Z7162,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,Z7397,(R u1 Z92 1)⟩,⟨Z966,(R (R (R Z4937 u22 22) u76 76) u86 86),Z966,Z966⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5830 u124 124),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2743 113),(R Z6760 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4006,Z7590,(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),(R (R Z5083 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2050,Z6078,Z2050,Z2050⟩,⟨Z3018,Z6925,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R Z4462 u124 124),Z7753,(R u15 Z519 15)⟩,⟨Z1400,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z6347,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3257 127),Z7067,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5498,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2509 49),Z6570,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,(R Z7204 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3756,(R Z7500 u88 88),Z162⟩,⟨Z1004,(R Z4960 u76 76),Z1004,Z1004⟩,⟨(R u38 Z1928 38),(R (R Z5860 u120 120) u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2811 63),(R Z6804 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z377,(R Z4090 u76 76),Z7642,Z377⟩,⟨Z1290,(R Z5169 u120 120),Z1290,Z1290⟩,⟨Z2110,Z6134,Z2110,Z2110⟩,⟨(R u127 Z3153 127),Z6962,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4638 u120 120),(R Z7851 u110 110),(R u15 Z634 15)⟩,⟨Z1417,(R (R Z5369 u22 22) u86 86),Z1417,Z1417⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6395 u88 88),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3293 127),(R Z7103 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4808,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1627,(R (R Z5540 u90 90) u124 124),Z1627,Z1627⟩,⟨(R u113 Z2532 113),(R Z6615 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3564,Z7228,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,Z7236,(R u1 Z7 1)⟩,⟨(R u15 Z767 15),(R Z4815 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1644,(R Z5573 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2537 113),Z6627,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3762,(R Z7505 u88 88),(R Z167 u36 36)⟩,⟨(R u116 Z1012 116),(R (R Z4966 u76 76) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u38 Z1933 38),Z5915,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),Z6817,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,(R Z4104 u76 76),(R Z7648 u110 110),Z390⟩,⟨Z1295,Z5179,Z1295,Z1295⟩,⟨Z2121,Z6143,Z2121,Z2121⟩,⟨(R u127 Z3165 127),Z6971,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4658,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5391 u22 22) u86 86),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2317,Z6411,Z2317,Z2317⟩,⟨Z3318,Z7110,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7274 u110 110),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4881 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1736 u36 36),Z5728,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2574 113),(R Z6699 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R Z7537 u88 88),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R Z5008 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1978,(R Z6014 u110 110),Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z6841,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z7684 u110 110),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5207 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u44 Z2147 44),Z6195,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3214,Z6994,Z3214,Z3214⟩⟩,⟨⟨Z696,Z4718,Z696,Z696⟩,⟨Z1481,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1481,Z1481⟩,⟨Z2358,Z6490,Z2358,Z2358⟩,⟨Z3399,(R Z7133 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,Z7321,(R u65 Z64 65)⟩,⟨Z941,(R Z4909 u76 76),Z941,Z941⟩,⟨Z1817,Z5819,Z1817,Z1817⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6737,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3881,Z7568,(R (R Z297 u86 86) u102 102)⟩,⟨Z1181,(R (R Z5051 u76 76) u120 120),Z1181,Z1181⟩,⟨Z2029,Z6055,Z2029,Z2029⟩,⟨Z2989,Z6904,Z2989,Z2989⟩⟩,⟨⟨Z485,(R (R Z4310 u22 22) u86 86),(R Z7728 u110 110),Z485⟩,⟨Z1388,(R (R (R Z5324 u22 22) u86 86) u120 120),Z1388,Z1388⟩,⟨(R (R Z2185 u108 108) u110 110),Z6267,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u63 Z3242 63),Z7040,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4749 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,Z5453,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6546,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3460,Z7176,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,Z7416,(R u65 Z126 65)⟩,⟨Z972,(R (R (R Z4944 u22 22) u76 76) u86 86),Z972,Z972⟩,⟨Z1911,Z5839,Z1911,Z1911⟩,⟨(R u38 Z2765 38),Z6768,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4057 u22 22) u76 76) u86 86),Z7610,(R u79 Z344 79)⟩,⟨Z1256,(R Z5104 u90 90),Z1256,Z1256⟩,⟨(R (R Z2080 u102 102) u120 120),Z6096,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3061 127),(R Z6947 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4502 u120 120),(R Z7765 u110 110),(R u79 Z556 79)⟩,⟨Z1405,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1405,Z1405⟩,⟨(R u44 Z2245 44),(R Z6362 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3263 127),(R Z7084 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4792 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1553,(R Z5508 u124 124),Z1553,Z1553⟩,⟨(R u49 Z2515 49),(R Z6586 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3519,(R Z7213 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7241,(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4827,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1655,(R Z5606 u124 124),Z1655,Z1655⟩,⟨(R u49 Z2546 49),Z6647,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z179,Z3773,(R Z7511 u88 88),Z179⟩,⟨Z1037,(R (R Z4972 u76 76) u90 90),Z1037,Z1037⟩,⟨(R u38 Z1937 38),Z5959,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2855 u120 120),Z6822,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z401,(R (R Z4114 u76 76) u124 124),(R Z7656 u110 110),Z401⟩,⟨Z1299,Z5189,Z1299,Z1299⟩,⟨Z2134,(R Z6155 u110 110),Z2134,Z2134⟩,⟨Z3194,Z6975,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4678,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R (R Z5396 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2339,(R Z6435 u110 110),Z2339,Z2339⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7288 u110 110),(R u1 Z36 1)⟩,⟨(R Z887 u22 22),(R Z4887 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,Z5734,Z1765,Z1765⟩,⟨Z2594,Z6718,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R Z7544 u88 88),(R u65 Z237 65)⟩,⟨Z1135,(R Z5030 u76 76),Z1135,Z1135⟩,⟨Z2002,Z6026,Z2002,Z2002⟩,⟨(R u113 Z2952 113),(R Z6865 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4272 u22 22) u86 86),Z7691,(R u65 Z450 65)⟩,⟨Z1362,(R Z5266 u124 124),Z1362,Z1362⟩,⟨(R u44 Z2151 44),Z6204,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3224 u110 110),Z7002,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z705,(R Z4732 u124 124),Z705,Z705⟩,⟨Z1492,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1492,Z1492⟩,⟨(R u38 Z2363 38),(R Z6518 u110 110),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3418,(R Z7148 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,Z7341,(R u65 Z68 65)⟩,⟨Z951,(R (R Z4919 u76 76) u124 124),Z951,Z951⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5823,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u49 Z2719 49),Z6748,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3885,Z7577,(R u15 Z302 15)⟩,⟨Z1190,(R (R Z5073 u22 22) u86 86),Z1190,Z1190⟩,⟨(R u38 Z2034 38),Z6064,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3008,Z6909,Z3008,Z3008⟩⟩,⟨⟨(R Z507 u76 76),(R Z4406 u90 90),Z7740,(R Z507 u76 76)⟩,⟨Z1393,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1393,Z1393⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨(R u127 Z3249 127),Z7044,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4757,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1519,(R Z5462 u124 124),Z1519,Z1519⟩,⟨Z2454,(R Z6555 u110 110),Z2454,Z2454⟩,⟨Z3467,(R Z7184 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7489 u88 88),(R u65 Z130 65)⟩,⟨Z978,(R (R (R Z4948 u22 22) u76 76) u86 86),Z978,Z978⟩,⟨(R Z1919 u102 102),(R (R Z5850 u120 120) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6777,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z359,(R (R Z4066 u76 76) u90 90),Z7622,Z359⟩,⟨Z1274,Z5141,Z1274,Z1274⟩,⟨Z2093,Z6110,Z2093,Z2093⟩,⟨(R u44 Z3087 44),(R Z6952 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4538,Z7801,(R u44 Z580 44)⟩,⟨Z1409,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1409,Z1409⟩,⟨(R u44 Z2252 44),(R Z6370 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3268 63),(R Z7093 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5518 u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6599,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3546,Z7217,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,Z7249,(R u65 Z23 65)⟩,⟨Z811,Z4853,Z811,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5643,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6659 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3826,(R Z7521 u88 88),(R Z188 u76 76)⟩,⟨(R Z1048 u22 22),(R (R (R Z4977 u76 76) u90 90) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z1941 38),Z5982,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2883,Z6829,Z2883,Z2883⟩⟩,⟨⟨(R Z405 u88 88),Z4158,Z7665,(R Z405 u88 88)⟩,⟨Z1303,(R (R Z5196 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u44 Z2138 44),Z6166,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3198,Z6981,Z3198,Z3198⟩⟩,⟨⟨Z688,(R Z4688 u124 124),Z688,Z688⟩,⟨Z1466,(R (R (R Z5401 u22 22) u86 86) u124 124),Z1466,Z1466⟩,⟨(R Z2345 u110 110),Z6454,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7308 u88 88),(R u1 Z40 1)⟩,⟨(R Z914 u90 90),(R Z4892 u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1789 u36 36),Z5739,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6724,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z247,Z3866,(R Z7550 u88 88),Z247⟩,⟨Z1155,(R (R Z5034 u76 76) u124 124),Z1155,Z1155⟩,⟨Z2010,Z6034,Z2010,Z2010⟩,⟨(R u113 Z2958 113),Z6883,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,(R (R Z4292 u22 22) u86 86),Z7705,Z471⟩,⟨Z1370,(R Z5307 u120 120),Z1370,Z1370⟩,⟨Z2155,(R Z6218 u110 110),Z2155,Z2155⟩,⟨(R Z3228 u110 110),Z7016,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z714,(R (R Z4737 u76 76) u90 90),Z714,Z714⟩,⟨Z1497,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1497,Z1497⟩,⟨Z2367,Z6535,Z2367,Z2367⟩,⟨Z3434,Z7156,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3688,Z7360,Z87⟩,⟨Z963,(R Z4926 u76 76),Z963,Z963⟩,⟨(R u100 Z1857 100),Z5827,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2733 113),Z6753,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3988 u22 22) u86 86),(R Z7584 u110 110),(R u15 Z320 15)⟩,⟨Z1200,(R (R Z5080 u22 22) u86 86),Z1200,Z1200⟩,⟨(R u38 Z2044 38),Z6072,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z3015 u90 90) u124 124),Z6916,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4454,Z7748,(R (R Z511 u76 76) u90 90)⟩,⟨Z1397,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1397,Z1397⟩,⟨Z2230,Z6327,Z2230,Z2230⟩,⟨(R u127 Z3253 127),Z7052,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4780,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1530,Z5495,Z1530,Z1530⟩,⟨(R (R Z2502 u108 108) u110 110),Z6564,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3493,Z7200,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z152,Z3745,(R Z7494 u88 88),Z152⟩,⟨Z987,(R (R Z4952 u76 76) u90 90),Z987,Z987⟩,⟨(R u38 Z1925 38),(R Z5857 u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6796 u88 88),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z369,(R Z4074 u76 76),Z7633,Z369⟩,⟨(R Z1286 u90 90),Z5166,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2107,Z6126,Z2107,Z2107⟩,⟨(R u63 Z3140 63),Z6959,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4626,Z7832,Z618⟩,⟨Z1413,(R (R Z5366 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u44 Z2261 44),(R (R Z6386 u88 88) u110 110),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3272 63),Z7097,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4805,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5534 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6607,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3559,Z7225,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7256,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4876,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5683,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6694 u110 110),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3831,(R (R Z7527 u88 88) u110 110),(R u1 Z211 1)⟩,⟨Z1069,(R (R Z4989 u76 76) u124 124),Z1069,Z1069⟩,⟨(R u38 Z1946 38),Z5998,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2921 49),Z6833,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4182 u124 124),(R Z7674 u110 110),(R u1 Z426 1)⟩,⟨Z1307,(R (R Z5202 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2143,Z6182,Z2143,Z2143⟩,⟨Z3203,(R Z6988 u110 110),Z3203,Z3203⟩⟩,⟨⟨Z692,(R Z4704 u124 124),Z692,Z692⟩,⟨Z1471,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1471,Z1471⟩,⟨Z2352,Z6470,Z2352,Z2352⟩,⟨Z3359,Z7127,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7313 u88 88),(R u1 Z44 1)⟩,⟨Z934,(R Z4899 u124 124),Z934,Z934⟩,⟨(R u100 Z1798 100),(R Z5748 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),Z6731,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z284,Z3875,(R (R Z7562 u88 88) u110 110),Z284⟩,⟨(R Z1176 u88 88),(R (R Z5040 u76 76) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2024,Z6043,Z2024,Z2024⟩,⟨Z2981,Z6891,Z2981,Z2981⟩⟩,⟨⟨Z481,(R (R (R Z4302 u22 22) u86 86) u120 120),(R Z7714 u110 110),Z481⟩,⟨Z1377,(R (R Z5316 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2172,Z6230,Z2172,Z2172⟩,⟨(R u63 Z3237 63),(R Z7032 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4744 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1503,(R Z5424 u90 90),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6540,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3454,(R Z7168 u110 110),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7400 u88 88),(R u1 Z104 1)⟩,⟨Z967,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z967,Z967⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6762,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,(R Z7593 u110 110),(R u79 Z335 79)⟩,⟨Z1235,(R (R Z5084 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u100 Z2061 100),Z6079,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z3025 63),Z6930,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4464 u124 124),(R Z7755 u110 110),(R u15 Z531 15)⟩,⟨Z1401,(R (R Z5341 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z6350 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3259 127),Z7071,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4786 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5499,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),Z6571,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3500,(R Z7205 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3758,(R Z7501 u88 88),(R Z163 u36 36)⟩,⟨(R u116 Z1005 116),(R Z4962 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1929 38),(R Z5863 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2814 63),(R Z6805 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z378,(R Z4092 u76 76),Z7643,Z378⟩,⟨Z1291,Z5173,Z1291,Z1291⟩,⟨Z2112,Z6135,Z2112,Z2112⟩,⟨(R u127 Z3154 127),Z6964,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4644 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1418,(R (R (R Z5370 u22 22) u86 86) u120 120),Z1418,Z1418⟩,⟨Z2295,(R Z6398 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3294 127),Z7105,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4809,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1628,(R Z5559 u90 90),Z1628,Z1628⟩,⟨(R u113 Z2533 113),(R Z6616 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3569,Z7229,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32245 ok32245)
