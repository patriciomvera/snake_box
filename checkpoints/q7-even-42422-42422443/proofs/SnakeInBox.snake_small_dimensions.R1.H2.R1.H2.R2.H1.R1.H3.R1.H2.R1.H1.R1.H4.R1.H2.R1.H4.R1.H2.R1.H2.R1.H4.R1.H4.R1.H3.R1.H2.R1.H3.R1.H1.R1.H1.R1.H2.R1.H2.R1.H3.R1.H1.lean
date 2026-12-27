import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s35022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 1098999269853921372) (lf 57349)) (node (lf 8117288054694580748428) (lf 9297969740255699828752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758963845) (lf 918833285667848244) (lf 13758963845) (lf 13758963845)) (node (lf 16846250155) (lf 9396092940) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174032212100) (lf 3522881) (lf 79174032212100) (lf 79174032212100)) (node (lf 1035927981531652258) (lf 136347495596056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980237) (lf 1004392885984198664) (lf 13758980237) (lf 13758980237)) (node (lf 8255348851) (lf 7305658340891777351716) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745239183) (lf 3506545) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 13825065004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564376776) (lf 15838576703) (lf 14564376776) (lf 14564376776)) (node (lf 66528440393833) (lf 8707755006783841157158) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 14362632278) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 136353133035596) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 7748542312855034740744) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 972886383511781432) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 1826971) (lf 85764859985944) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 864791189650931766) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016382146554406048989228) (lf 6272631656766815633428) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476770955) (lf 3162451) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 131951865233436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 122610043224084) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867123) (lf 97867541135396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956873) (lf 3416479) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 100067638165556) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 8117197971152999383048) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284696) (lf 972878685990748202) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 18143619751945) (lf 1080962877555081268) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957843482) (lf 138554572243056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 1098953083654569992) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 990893080071340088) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1155205) (lf 3260711) (lf 1155205) (lf 1155205)) (node (lf 532513) (lf 14630469656) (lf 532513) (lf 532513)) (node (lf 13490512009) (lf 7896134310629814681664) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399366860) (lf 6789203541226405904404) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 42334217707533) (lf 3244381) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 7084369465202851627036) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 14966636582) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 8707755005684329529380) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 864780748316999696) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 12214501430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398229021) (lf 6789140484234552836104) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 134151828045866) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 131952334995540) (lf 12550643867) (lf 12550643867)) (node (lf 12953493661) (lf 927847081589604396) (lf 12953493661) (lf 12953493661)) (node (lf 7047274535) (lf 972867688861040652) (lf 7047274535) (lf 7047274535)) (node (lf 1056833) (lf 120959835799626) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927599370608674) (lf 98961684070424) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 120410282221707) (lf 9298276015816687157320) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 9932963860) (lf 16040714415) (lf 16040714415))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92484965266054652776169490) (lf 963856087936303132) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1540295949585891398) (lf 1098983324787834936) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8121147479) (lf 1062968270321975332) (lf 8121147479) (lf 8121147479))) (node (node (lf 46730922074117) (lf 1080953531236483100) (lf 46730922074117) (lf 46730922074117)) (node (lf 135801968320663) (lf 117660629778496) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944732) (lf 9002776794681489833992) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227553884) (lf 9002902918560800620594) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10478164982626875817996) (lf 109960827043856) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564855) (lf 864786791604420654) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004680) (lf 6789203536828359393292) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3318163) (lf 15839461484) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3195157) (lf 1098999263142936668) (lf 90119)) (node (lf 221199) (lf 9297996761853464100880) (lf 221199) (lf 221199)) (node (lf 13691846788) (lf 9298077846437966217268) (lf 13691846788) (lf 13691846788)) (node (lf 68727060930667) (lf 945832894541742092) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 109960827576454) (lf 3293511) (lf 109960827576454) (lf 109960827576454)) (node (lf 1400875) (lf 10469343260) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 990866690986729480) (lf 14832738445) (lf 14832738445)) (node (lf 7718199347) (lf 6789167521225479897124) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 16107044908) (lf 31339638579237) (lf 31339638579237)) (node (lf 16644776136) (lf 122610043732050) (lf 16644776136) (lf 16644776136)) (node (lf 70926621122617) (lf 115459861659686) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838675991) (lf 16643981379) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297269) (lf 136353267253326) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 14496628744) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 111063023042616) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3440927) (lf 872488965) (lf 872488965)) (node (lf 1826959) (lf 1116978477548142616) (lf 1826959) (lf 1826959)) (node (lf 127007083520135) (lf 981884780365381686) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091627) (lf 90169885884436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3342675) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 864776894657429532) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1004400584444756004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 8707664933691781955620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 3383707) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443154611) (lf 112162266251316) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 6124985639985762959368) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315055288) (lf 7453376411968333201450) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10330320810210796666888) (lf 102265520816186) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550758555) (lf 900818886352863276) (lf 12550758555) (lf 12550758555)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 111063962566726) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 105563922071696) (lf 98959536521240) (lf 105563922071696) (lf 105563922071696)) (node (lf 1663051) (lf 981890277923520576) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 801722104512135188) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817455) (lf 837755298235498524) (lf 16174817455) (lf 16174817455)) (node (lf 133055538421906) (lf 1004403883919212594) (lf 133055538421906) (lf 133055538421906)) (node (lf 139104933028021) (lf 8707773020082839044132) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 138550679928886) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 972867688592605192) (lf 6241820701) (lf 6241820701)) (node (lf 16846250171) (lf 1062968270724628522) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 9663873040) (lf 12550627467) (lf 12550627467)) (node (lf 105565599989916) (lf 109956800512044) (lf 105565599989916) (lf 105565599989916)) (node (lf 16040911047) (lf 9002749775282748817420) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 945866979402203210) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 98967120789636) (lf 1080963973643681816) (lf 98967120789636) (lf 98967120789636)) (node (lf 981897982156300426) (lf 981897974504915022) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 70926084186217) (lf 945837292588253204) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 918820095555379332) (lf 3342697) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 92487031319406406267060242) (lf 1134992876326518812) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804250415315) (lf 1004418179181199434) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 1062939679261524004) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 548908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 138551351017536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 9002812823478508863496) (lf 1827031) (lf 1827031)) (node (lf 139105067180253) (lf 9002920932959310135346) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 131951059927056) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705568800) (lf 7084369478396991160372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 972878683977482252) (lf 8255283307) (lf 8255283307)) (node (lf 3211529) (lf 134155183489116) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 1106053) (lf 1106053)) (node (lf 1319067) (lf 8043699229632225706000) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 9298086853637220974644) (lf 1630279) (lf 1630279)) (node (lf 62129722662957) (lf 1062968268711362572) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1812045835) (lf 3244363) (lf 1812045835) (lf 1812045835)) (node (lf 90068884532266470469812234) (lf 102265050841116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 14966423564) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 972870989006585892) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 100067235512366) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398212635) (lf 5460866824533992112136) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259417144) (lf 129753513033766) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 105564055535660) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780468) (lf 16912449620) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 120958627840056) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 2483134469) (lf 2483134469)) (node (lf 2214830097) (lf 12214255640) (lf 2214830097) (lf 2214830097)) (node (lf 963883583378350214) (lf 927843783457488954) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132507057823949) (lf 738671709728833556) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 7084333436405832597532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 11006369828) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329300533) (lf 828752498369429540) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 12416622741) (lf 119858847760436) (lf 12416622741) (lf 12416622741)) (node (lf 1810525) (lf 7453151213295266594824) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 9002902914162754109482) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378259) (lf 981890282822516800) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109979) (lf 981883680853491756) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676901) (lf 666609717644263436) (lf 15906676901) (lf 15906676901)) (node (lf 8658067569) (lf 13288407110) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 4764852231) (lf 4764852231)) (node (lf 352291) (lf 136347495268376) (lf 352291) (lf 352291)) (node (lf 99740291233317385855918146) (lf 9298122889031309770816) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 8117396136133673811988) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 16107700398) (lf 9150449837458353291292) (lf 16107700398) (lf 16107700398)) (node (lf 64327135158293) (lf 1099000916571226162) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 11006705700) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46730922074131) (lf 10940022812) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 117660227125306) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556749) (lf 91268592222216) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084845) (lf 1062942977796407338) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 900799095143333904) (lf 1286173) (lf 1286173)) (node (lf 138550948823196) (lf 1135019264605519916) (lf 138550948823196) (lf 138550948823196)) (node (lf 15503777959) (lf 91268860657676) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 1098989367538286666) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3506491) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682161262724) (lf 963875879145439256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 981902372551442516) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723052) (lf 1062968269248233492) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 3260781) (lf 3154255887) (lf 3154255887)) (node (lf 102816485367955) (lf 9298275991627431346204) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 14966997074) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 7305676356389798494246) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371656237060) (lf 12483584058) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 119860189937736) (lf 31339772813337) (lf 31339772813337)) (node (lf 193522637176864) (lf 8707691939896383438856) (lf 193522637176864) (lf 193522637176864)) (node (lf 17249050869) (lf 11946229810) (lf 17249050869) (lf 17249050869))) (node (node (lf 14832345243) (lf 6715425569931664982032) (lf 14832345243) (lf 14832345243)) (node (lf 2105537) (lf 837768492375031860) (lf 2105537) (lf 2105537)) (node (lf 7181262891) (lf 108861046964236) (lf 7181262891) (lf 7181262891)) (node (lf 3326217) (lf 990910679370924114) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1138823) (lf 1138823)) (node (lf 1826977) (lf 9298140877041540218896) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 8855419039062914973748) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792429613) (lf 9003001976861882023948) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5033385995) (lf 3359055) (lf 5033385995) (lf 5033385995)) (node (lf 1053944579064422562) (lf 113260167282716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1504262753983447054) (lf 1004403881905946644) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315699) (lf 9002776810074652622884) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 3187075) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 113261375242286) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 7305541231908302716936) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283609) (lf 1098969576328986662) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 963870385950048390) (lf 138549404860460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 1098997065461956616) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 8117513249515194957880) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 4362346521) (lf 13690830872) (lf 4362346521) (lf 4362346521)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 6789167512429386874900) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143932939) (lf 3359067) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745419407) (lf 810733700471226396) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020455122562727954) (lf 1062972118612672548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 108862657576996) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659219) (lf 10939924496) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 102266795671606) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241869853) (lf 8707529810309797806088) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 14496907306) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 112155823800355) (lf 3959644171) (lf 3959644171)) (node (lf 16980123835) (lf 1116992771199516716) (lf 16980123835) (lf 16980123835)) (node (lf 1892455) (lf 6567779557548658819084) (lf 1892455) (lf 1892455)) (node (lf 1056889) (lf 1098987168515031110) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 11208302727) (lf 11208302727)) (node (lf 1400995) (lf 1116988373152940056) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 918844280784126024) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 909808495569223700) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787525) (lf 3228003) (lf 112709673787525) (lf 112709673787525)) (node (lf 16107700368) (lf 918820091528314908) (lf 16107700368) (lf 16107700368)) (node (lf 1531287651155091476) (lf 118760075100216) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 1135043461982748852) (lf 8707809048879858073636) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15944596496389) (lf 864780749122306076) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669463) (lf 109964048269376) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733389981) (lf 93467615510536) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727329366109) (lf 7453376416366379712562) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 9664036880) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 1135026961187029036) (lf 516151) (lf 516151)) (node (lf 62129454227529) (lf 972870987395973132) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227907) (lf 129756465823826) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205143287027277830) (lf 3408193) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 100617059360903) (lf 1135012667535654936) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468941) (lf 1135043453861691476) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952557) (lf 1098959680724336660) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723143) (lf 3408241) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 12482723884) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 14967079004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 101166210285606) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 13423108168) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 113263388508236) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 8117459179931387346952) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 1062968271261499442) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312397) (lf 7600869285471334072336) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 864790090139303988) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 111060070252556) (lf 15906726059) (lf 15906726059)) (node (lf 3326221) (lf 9003002015344788996178) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 129756868477032) (lf 90117)) (node (lf 270363) (lf 9150404794865009737744) (lf 270363) (lf 270363)) (node (lf 15369576581) (lf 7896125296833490157620) (lf 15369576581) (lf 15369576581)) (node (lf 15772246187) (lf 129751768203276) (lf 15772246187) (lf 15772246187))) (node (node (lf 900799099506311300) (lf 3547567) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 138546787287064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 860288693024784392) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679251) (lf 91270471270436) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 3539313) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 688172) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16644776150) (lf 15839518828) (lf 16644776150) (lf 16644776150)) (node (lf 66528440393785) (lf 9002902911963730853926) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910035) (lf 14631067738) (lf 1677910035) (lf 1677910035)) (node (lf 11511308769138242404404) (lf 138552156323916) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 942183) (lf 8117477194329896861704) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 891813888269008952) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 1237135) (lf 819740897712504856) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 9150449851752004452406) (lf 113812943986823) (lf 113812943986823)) (node (lf 110016824881924623630434348) (lf 6567779561946705330196) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624254603) (lf 3227987) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 136349911810076) (lf 59926403964965) (lf 59926403964965)) (node (lf 999912930287337614) (lf 1004423673115541524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306159701) (lf 972875387053162532) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 102266661453876) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 8707493781512778776584) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 828755796904312874) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31338296188949) (lf 1135006073083625524) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824107) (lf 138555109113976) (lf 12550824107) (lf 12550824107)) (node (lf 7852597349) (lf 6051198665889813790732) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 9003002001051137835064) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 10805813393) (lf 16107044888) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125705) (lf 8043708263219759530048) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 7305712375291212873748) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 3293533) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 819740899725983772) (lf 131403384938639) (lf 131403384938639)) (node (lf 133055538446547) (lf 122610043371558) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641320629) (lf 9002902910864219226148) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 927831143100301328) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 7305649318299359805448) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 972892979642122282) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 14698127515) (lf 14698127515)) (node (lf 16980123829) (lf 105558753935404) (lf 16980123829) (lf 16980123829)) (node (lf 7986798663) (lf 8117306059743079727116) (lf 7986798663) (lf 7986798663)) (node (lf 17249050873) (lf 13556842570) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 1080962874132037656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 981896874993287244) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 129752305074196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918813498284261508) (lf 3211625) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319406406334308386) (lf 981870486714220572) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1540295949585891350) (lf 14966898758) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121147447) (lf 1098997067341004836) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 1134996726765027356) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 119859653066816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763637916) (lf 7453286321284087955464) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14020102025498824900700) (lf 111062620389426) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10478164980977407000588) (lf 112159850332176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564847) (lf 9298023799943902789678) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044872) (lf 7305712370893166362636) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326211) (lf 16376332404) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 9003074078436385194076) (lf 155655)) (node (lf 188431) (lf 8043645186436697161744) (lf 188431) (lf 188431)) (node (lf 125358017413252) (lf 927840484922605620) (lf 125358017413252) (lf 125358017413252)) (node (lf 62129722712141) (lf 9002956940865608237068) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 109960827576452) (lf 3342663) (lf 109960827576452) (lf 109960827576452)) (node (lf 32438747504683) (lf 95667980976156) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480269) (lf 1062972116733624328) (lf 15906480269) (lf 15906480269)) (node (lf 16577896691) (lf 7305676355290286866468) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 3309941) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 16643981356) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1062972121699680338) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 14496874534) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659591) (lf 16912769148) (lf 5838659591) (lf 5838659591)) (node (lf 136902151184567) (lf 14630469716) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 120955406614536) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 9002920936257845018680) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 360472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 1135007169977679926) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057873101) (lf 7748371182666264117268) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624369291) (lf 3391829) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 85767544471580) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 860288694903832612) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 7305739405685070168100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 113261777895476) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956933029675162) (lf 6272559592575707807752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410180837560) (lf 108863060230186) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10330428900450345598996) (lf 1080966176089964602) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16845856939) (lf 918833285130780716) (lf 16845856939) (lf 16845856939)) (node (lf 7852564517) (lf 7748299120674179547148) (lf 7852564517) (lf 7852564517)) (node (lf 9445859000902036996286) (lf 115462009143366) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 2617319431) (lf 2617319431)) (node (lf 1335331) (lf 100059182366744) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1116998268757901376) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 7453313349478921994260) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098442) (lf 3440993) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174669969) (lf 864776895999770652) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113170) (lf 14966734898) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905641205941) (lf 115459727441956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 1134996725959720976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 105565599039546) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 8117306057544056471560) (lf 8389369933) (lf 8389369933)) (node (lf 16846119099) (lf 1098997067743658026) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 810727101253746704) (lf 14698111115) (lf 14698111115)) (node (lf 138551351525556) (lf 1117002666804314156) (lf 138551351525556) (lf 138551351525556)) (node (lf 16040911015) (lf 6272640659568023879692) (lf 16040911015) (lf 16040911015)) (node (lf 17249018049) (lf 990910678834053194) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13745036271623) (lf 3178809) (lf 13745036271623) (lf 13745036271623)) (node (lf 125356406513826) (lf 1116992771199516696) (lf 125356406513826) (lf 125356406513826)) (node (lf 1053955576194228362) (lf 1135020364117213262) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13577380161132323242088) (lf 8707809040083765051412) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 9150566931048665137180) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748119) (lf 122610043666506) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130803) (lf 1098968476817358884) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371656237074) (lf 11678277678) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 7305739390291907379208) (lf 1827023) (lf 1827023)) (node (lf 16980599021) (lf 115460666966066) (lf 16980599021) (lf 16980599021))) (node (node (lf 121506572230805) (lf 136349106503696) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441222253865320480) (lf 819754093865517108) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742795) (lf 8117396131735627300876) (lf 7315742795) (lf 7315742795)) (node (lf 3227913) (lf 15838576744) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 1138821) (lf 1138821)) (node (lf 1319063) (lf 9298077826646756917264) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 981883680853753908) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 1098997065730392076) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3293515) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 105563585773596) (lf 102816082649227) (lf 102816082649227)) (node (lf 43435743043599) (lf 122610043158540) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 8117333094534983532580) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 105564793733166) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696388745191374874) (lf 6051162634893771505672) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775554777) (lf 134151559610406) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159239) (lf 113260637044780) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475188) (lf 131955757547606) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 990910674404868104) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 12348883000) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 4362346525) (lf 12482723864) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177416278150) (lf 1135009369000935482) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104396091597) (lf 8707601874500905631764) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 15944059559947) (lf 3424599) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452199) (lf 6715425576528734748700) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222141603906) (lf 14966620196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 8707691955289546227748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 89619861889040) (lf 5570207763) (lf 5570207763)) (node (lf 16443187381) (lf 131953475846196) (lf 16443187381) (lf 16443187381)) (node (lf 6241869909) (lf 81372987424776) (lf 6241869909) (lf 6241869909)) (node (lf 8389615707) (lf 111062083518506) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 1080969474624847936) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 1080962874132037676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2007269) (lf 8707529812508821061644) (lf 2007269) (lf 2007269)) (node (lf 1056893) (lf 129755660517446) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 810743593928343576) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 9298140903429819285568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 108861583835156) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 16107552912) (lf 9298023790048298139676) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045589) (lf 1004413779926663224) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863540) (lf 129753378816036) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 29139004465171) (lf 89620667007004) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 131953878499386) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 6789167505832317108232) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084829) (lf 1098971775352242218) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15944730714125) (lf 1116971880478343184) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551351476380) (lf 138546787287084) (lf 138551351476380) (lf 138551351476380)) (node (lf 1108016365720617126) (lf 6789167508031340363788) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3187075) (lf 14497235026) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3522875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 981890277923356696) (lf 1368103) (lf 1368103)) (node (lf 59929625469003) (lf 1080983764853276756) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 1098997066267262996) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 3342701) (lf 5301739535) (lf 5301739535)) (node (lf 133603213615283) (lf 11677319212) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 1769663) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 972870989140803622) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 12885426211) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 131954818023496) (lf 66524279136309) (lf 66524279136309)) (node (lf 193522637176864) (lf 9002839845076273135624) (lf 193522637176864) (lf 193522637176864)) (node (lf 141304224653533) (lf 129754318340146) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805813397) (lf 6862999522521609830416) (lf 10805813397) (lf 10805813397)) (node (lf 12953526433) (lf 8855274923874838855732) (lf 12953526433) (lf 12953526433)) (node (lf 16040960235) (lf 891789699013197836) (lf 16040960235) (lf 16040960235)) (node (lf 3178765) (lf 1098997070428012626) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1204359) (lf 1204359)) (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 9298140896832749518900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792233005) (lf 1062926485121990668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033517067) (lf 3457359) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981793255562) (lf 10469670940) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 9932627988) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 6789203550022498926628) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 3219847) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987297813) (lf 11677630510) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439131) (lf 7453115184498247565320) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 6789203553321033809962) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 837768497676632116) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834533905444192282) (lf 136354072559706) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990819) (lf 990866691792273416) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 118759604682808) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122437) (lf 3326245) (lf 1122437) (lf 1122437)) (node (lf 270361) (lf 13825064984) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 8043699256020504772672) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218402152652) (lf 93468420816916) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 15944059559941) (lf 3391835) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452263) (lf 8043591149838238384156) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222074355730) (lf 1099000915631702052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 972886382169604132) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 89619861700624) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 105565330604086) (lf 12148056213) (lf 12148056213)) (node (lf 68725718605909) (lf 9002677715489687502856) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 120957688315946) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1080976071694614604) (lf 6107389979) (lf 6107389979)) (node (lf 12550840477) (lf 864793387331960876) (lf 12550840477) (lf 12550840477)) (node (lf 7449944167) (lf 6789140486433576091660) (lf 7449944167) (lf 7449944167)) (node (lf 8658034753) (lf 9003074066341757288518) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 819754091852234776) (lf 1466531) (lf 1466531)) (node (lf 129206509478091) (lf 9298077857433082495048) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 115458653700116) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 3260771) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 8043699236229295472668) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 122610043519032) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9002956954059747770404) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 918823944650850332) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 112163071557696) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 972870987127537672) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 108863597101106) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10477894764999764770828) (lf 98965710602256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516143) (lf 6715425586424339398702) (lf 516143) (lf 516143)) (node (lf 66528037642313) (lf 8117333081340843999244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260675) (lf 134154512400466) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205143287027277828) (lf 3440961) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 127005875364007) (lf 927851479636181016) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254456089550860) (lf 9298140915524447191126) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 140753663541484) (lf 6272640672762163413028) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 3441009) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 12885426220) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061472918) (lf 852031) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 972878685722312742) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966516703378) (lf 13691543628) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953542169) (lf 13690896460) (lf 35737953542169) (lf 35737953542169)) (node (lf 942181) (lf 891787499989942280) (lf 942181) (lf 942181)) (node (lf 16980549869) (lf 1098997068280528946) (lf 16980549869) (lf 16980549869))) (node (node (lf 121506572181645) (lf 810727103401459728) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 7896071253637961613364) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 115458116829196) (lf 16040943819) (lf 16040943819)) (node (lf 3375377) (lf 9003074072938827055186) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 134154915053672) (lf 155653)) (node (lf 270351) (lf 7600896307069098344464) (lf 270351) (lf 270351)) (node (lf 15369609349) (lf 8043699249423435006004) (lf 15369609349) (lf 15369609349)) (node (lf 9224444023324234301610) (lf 134149814779916) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900799099506311300) (lf 3162439) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 1135026961187029016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 14966390792) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 8707610890496253411364) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 14362001452) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354006221000) (lf 16376127604) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440295481) (lf 111061815083046) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677910023) (lf 16107462768) (lf 1677910023) (lf 1677910023)) (node (lf 11511308765289750364184) (lf 13825114190) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 942187) (lf 8707773004689676255240) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 8707755016679445807160) (lf 1056879) (lf 1056879)))) (node (node (node (lf 729663413244969092) (lf 3359007) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1826967) (lf 864776894657298456) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 9298023804341949300790) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824868412175078228012) (lf 6789140490831622602772) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476787339) (lf 3277139) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 138548935098396) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998050958) (lf 1062972117538930708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329415253) (lf 8117369123332002562084) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 12148170917) (lf 105565196386356) (lf 12148170917) (lf 12148170917)) (node (lf 138003407855771) (lf 9002641686692668473352) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812229816) (lf 8707691958588081111082) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31337759285257) (lf 864793393975787578) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824091) (lf 864786790262095916) (lf 12550824091) (lf 12550824091)) (node (lf 7047258149) (lf 6272559594774731063308) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 1062950674377801784) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1220741) (lf 3326247) (lf 1220741) (lf 1220741)) (node (lf 12953329821) (lf 16643981336) (lf 12953329821) (lf 12953329821)) (node (lf 14564270217) (lf 9298086860234290741312) (lf 14564270217) (lf 14564270217)) (node (lf 7584211051) (lf 97866467393556) (lf 7584211051) (lf 7584211051))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 9150404801462079504412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119861130453138) (lf 14966669354) (lf 119861130453138) (lf 119861130453138)) (node (lf 139104664576181) (lf 111061680865316) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013756563) (lf 89619862028304) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 7453223270889304653832) (lf 6241820749) (lf 6241820749)) (node (lf 16846315707) (lf 990910676686569514) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 1135039058432458864) (lf 12550627475) (lf 12550627475)) (node (lf 16980123805) (lf 1116998268757737516) (lf 16980123805) (lf 16980123805)) (node (lf 7986798631) (lf 738667311682322444) (lf 7986798631) (lf 7986798631)) (node (lf 17249050865) (lf 129755928952906) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 1116991671687872536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 9298140910026889052236) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 134150351650836) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 3228009) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 92487031301390908245950482) (lf 1080949679992766492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1540295949585793046) (lf 122610043633734) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 7986896983) (lf 8707854084876131860516) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004465157) (lf 360483) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 131954281152576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297830044) (lf 97865662087176) (lf 138553297830044) (lf 138553297830044)) (node (lf 139105067245805) (lf 972888582132416562) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164982626875768844) (lf 9664364560) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581121) (lf 963865983540953134) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028488) (lf 97865930522636) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3350935) (lf 14764802140) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 1099008059235991656) (lf 155659)) (node (lf 516111) (lf 9298023783451228373008) (lf 516111) (lf 516111)) (node (lf 15302459524) (lf 8043708256622689763380) (lf 15302459524) (lf 15302459524)) (node (lf 62129722712109) (lf 990910674673303564) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1138699) (lf 3539273) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 98966515908636) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 1004384090159480844) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846332147) (lf 7453250307880231714852) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 3342709) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864371) (lf 16912449580) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 134155385634932) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 120957419880486) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838921751) (lf 98966985670700) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 16107044948) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 9127657480) (lf 1990885) (lf 1990885)) (node (lf 14093889000144529899582) (lf 115461069619256) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 11677319192) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 9298140897932261146678) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127639757) (lf 972867689397911572) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3424597) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 981870486713892892) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618231379) (lf 1004403882979688484) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306044981) (lf 101166076067876) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 12080283700) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 6567707497755597504520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 891806191687614506) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 1135009371618508858) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16845856923) (lf 927840484519739436) (lf 16845856923) (lf 16845856923)) (node (lf 16443613413) (lf 972858892767887372) (lf 16443613413) (lf 16443613413)) (node (lf 2105473) (lf 14497136710) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 105557411594264) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 1135012667535818816) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 101165002326036) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136196747268) (lf 3473761) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174817425) (lf 7896071240443822080028) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045651) (lf 1004418177570586674) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461493) (lf 14496858148) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 1335320) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 109963645616186) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241755165) (lf 8707601867903835865096) (lf 6241755165) (lf 6241755165)) (node (lf 9298289549712696230074) (lf 990885383489945642) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 819734300642705424) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671697354908) (lf 1135017065582231596) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16577781959) (lf 6789149493632830849036) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 1098997069891141706) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40133315338247) (lf 3359035) (lf 40133315338247) (lf 40133315338247)) (node (lf 125355399856260) (lf 918839882200645656) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173263995018) (lf 9298140911126400680014) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13577380161132323242088) (lf 990910675210174484) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3195245) (lf 1140973579) (lf 1140973579)) (node (lf 100617462112403) (lf 9298140883638609985564) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415303) (lf 1099000918181838922) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 9003074047650059616292) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840614172431630340) (lf 12080930868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 113263120072776) (lf 1515577) (lf 1515577)) (node (lf 23623368796) (lf 101164197019656) (lf 23623368796) (lf 23623368796)) (node (lf 16980599005) (lf 14496972850) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361549) (lf 138548129792016) (lf 10537361549) (lf 10537361549)) (node (lf 1581241) (lf 8855256909476329340980) (lf 1581241) (lf 1581241)) (node (lf 7315742763) (lf 8707691942095406694412) (lf 7315742763) (lf 7315742763)) (node (lf 3260681) (lf 16375513192) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 1319055) (lf 981863889644453904) (lf 1319055) (lf 1319055)) (node (lf 47833655336967) (lf 1080962874132299828) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930605) (lf 990868890815528972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3342667) (lf 5033271307) (lf 5033271307)) (node (lf 129204361715851) (lf 109961632350236) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028197556239) (lf 1004392886789505044) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880243) (lf 765702103586127908) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143082815497) (lf 3449251) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638464533) (lf 109962840309806) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191309338) (lf 6272523563778688778248) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775554745) (lf 990910676418134054) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 119857706909740) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261814) (lf 136353804124246) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892515) (lf 118756383457288) (lf 1892515) (lf 1892515)) (node (lf 2105567) (lf 129754720993336) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 270365) (lf 12885426200) (lf 270365) (lf 270365)) (node (lf 1035945575462789254) (lf 8855419042361449857082) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127590605) (lf 9002749779680795328532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 24740152582155) (lf 3473751) (lf 24740152582155) (lf 24740152582155)) (node (lf 11745452175) (lf 7379508363183486566428) (lf 11745452175) (lf 11745452175)) (node (lf 102157552558725185994768402) (lf 1004418176631062564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 9002839860469435924516) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 10939293740) (lf 5570256915) (lf 5570256915)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869901) (lf 972858892499451912) (lf 6241869901) (lf 6241869901)) (node (lf 8389615675) (lf 9002920928561263624234) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 12953542837) (lf 1135006070465789996) (lf 12953542837) (lf 12953542837)) (node (lf 16443547813) (lf 6125057699778824273932) (lf 16443547813) (lf 16443547813)) (node (lf 8658067521) (lf 134153707094086) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 9597689991) (lf 9597689991)) (node (lf 1351843) (lf 819750793317302296) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 9298239982621621616704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 9002902902068126203924) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093899) (lf 3162467) (lf 112710479093899) (lf 112710479093899)) (node (lf 131954281660560) (lf 8043681221830785957916) (lf 131954281660560) (lf 131954281660560)) (node (lf 1531287651155091538) (lf 12348547128) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1117027414004498612) (lf 134151425392676) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46731190509587) (lf 810737553593761820) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (node (lf 105181121517887267174711324) (lf 7305676339897124077576) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70926889558125) (lf 9003074050948594499626) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143888187405) (lf 85771570872336) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 1117010363385823276) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 7305676342096147333132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 120960372670546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 1080969471201902616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688525) (lf 1117012562409111636) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 990873288862040084) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301723147) (lf 3285391) (lf 5301723147) (lf 5301723147)) (node (lf 133602810945683) (lf 12080021548) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798002144061571270) (lf 1827032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 97867675353126) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 136352864600136) (lf 35737953558553) (lf 35737953558553)) (node (lf 23623368736) (lf 7453376393276635529224) (lf 23623368736) (lf 23623368736)) (node (lf 17249050861) (lf 134152364916786) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805813389) (lf 7379508356586416799760) (lf 10805813389) (lf 10805813389)) (node (lf 17248559289) (lf 9297996781644673400884) (lf 17248559289) (lf 17248559289)) (node (lf 16846266603) (lf 8707754992490189996044) (lf 16846266603) (lf 16846266603)) (node (lf 3244301) (lf 990907373722501202) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1335431) (lf 1335431)) (node (lf 1269903) (lf 9298275985030361579536) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 9298239976024551850036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630630988) (lf 1098955282677825548) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 117658213859356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 12819005460) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 7305712384087305895972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971768328) (lf 3375485) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11363716797751741415444) (lf 131953073193006) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138003542139083) (lf 76974940848136) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641107641) (lf 97867943788586) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759301653) (lf 927840490224205876) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751532957909034) (lf 138553095848026) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1089999768121016482) (lf 8707854069482969071624) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2056415) (lf 1062968271664152632) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 4362346513) (lf 688152) (lf 4362346513) (lf 4362346513)) (node (lf 180324806475784) (lf 9298077853035035983936) (lf 180324806475784) (lf 180324806475784)) (node (lf 1135039063399416012) (lf 972870987932844052) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 24740957921293) (lf 3490139) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 8855247889082935050268) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 11140587558) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676543674628493180980) (lf 8117459195324550135844) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 810737552788455440) (lf 12013707411) (lf 12013707411)) (node (lf 16443154597) (lf 109963377180726) (lf 16443154597) (lf 16443154597)) (node (lf 51133398294557) (lf 6272631650169745866760) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 11409358890) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1080977171206242382) (lf 10537361555) (lf 10537361555)) (node (lf 16980074677) (lf 900825483422728236) (lf 16980074677) (lf 16980074677)) (node (lf 7986815079) (lf 7305649320498383061004) (lf 7986815079) (lf 7986815079)) (node (lf 1056881) (lf 115462277578826) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 11208351879) (lf 11208351879)) (node (lf 1351717) (lf 864790088797028376) (lf 1351717) (lf 1351717)) (node (lf 113813212455051) (lf 9150512912042392404040) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 14496727060) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093893) (lf 3309923) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439284441139) (lf 9298077833243826683932) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 105015709335608) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147507) (lf 990910676283916324) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190542357) (lf 927831143905607708) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 113262583201856) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944780) (lf 8117333079141820743688) (lf 138553297944780) (lf 138553297944780)) (node (lf 14020102025499227619436) (lf 8117459203021131530290) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 85837127537679366701088780) (lf 100065222246416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 819750795330633774) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 765688909446594572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 14765719644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005338427527) (lf 1135017065582231576) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832738507) (lf 9298276025712291807322) (lf 14832738507) (lf 14832738507)) (node (lf 1990771) (lf 6567788577942053109796) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3457393) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 13422362668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 1564776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 8707691956389057855526) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966046916740) (lf 13825761358) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023605) (lf 119860458373196) (lf 66524816023605) (lf 66524816023605)) (node (lf 827459) (lf 8707754990291166740488) (lf 827459) (lf 827459)) (node (lf 16980549853) (lf 1098976173398753330) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832345237) (lf 8043591143241168617488) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 9150449850652492824628) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 14496661516) (lf 16040943787) (lf 16040943787)) (node (lf 3408145) (lf 120960775422044) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 1099008065946943596) (lf 286725)) (node (lf 221207) (lf 837748701165731856) (lf 221207) (lf 221207)) (node (lf 15302492360) (lf 8855355988668131672116) (lf 15302492360) (lf 15302492360)) (node (lf 1941613) (lf 8117513225325939146764) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 3260743) (lf 109960357789828) (lf 109960357789828)) (node (lf 8486322024707295297670) (lf 1117024657037197336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611405) (lf 122610043125768) (lf 15906611405) (lf 15906611405)) (node (lf 7986896947) (lf 6567806592340562624548) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 3195253) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 14630469676) (lf 1482805) (lf 1482805)) (node (lf 136354006221000) (lf 16376389748) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926621122665) (lf 9002920926362240368678) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691192343) (lf 16644333688) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719541) (lf 119860592590926) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 115457848393736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 9002902921859335503928) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3408159) (lf 1089541) (lf 1089541)) (node (lf 1564815) (lf 900805692213133336) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 927841584434233398) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623227781164) (lf 7305649324896429572116) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 810733698323677212) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998018190) (lf 1099000914557960212) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329415221) (lf 801730900605157412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10805715081) (lf 3359103) (lf 10805715081) (lf 10805715081)) (node (lf 12148170901) (lf 109963242962996) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 6051198663690790535176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521802424) (lf 9002839863767970807850) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31338296188937) (lf 927843788759089210) (lf 31338296188937) (lf 31338296188937)) (node (lf 16845856947) (lf 864790088797028396) (lf 16845856947) (lf 16845856947)) (node (lf 7852630117) (lf 6789068428839538032652) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 1098979471933636664) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 12953329809) (lf 16912449560) (lf 12953329809) (lf 12953329809)) (node (lf 118760746303624) (lf 963875879145603136) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211047) (lf 972875385979420692) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 7600896313666168111132) (lf 12953444497) (lf 12953444497)) (node (lf 133055269986450) (lf 1062972119015325738) (lf 133055269986450) (lf 133055269986450)) (node (lf 139104933028069) (lf 972888581192892452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 981874338628845584) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 136351656640566) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 90169080578056) (lf 8389369941) (lf 8389369941)) (node (lf 16846250203) (lf 118758665158698) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 702640708586242064) (lf 14698111123) (lf 14698111123)) (node (lf 16980025501) (lf 1135012667535654956) (lf 16980025501) (lf 16980025501)) (node (lf 6912794663) (lf 8707601870102859120652) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 134153975529546) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 864791188308672536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173398221003) (lf 963883575726997582) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856946281) (lf 972892978165727252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918820095354028164) (lf 3309929) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 92487031319405306755432466) (lf 1116978477548601372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 14966931530) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 9003001990056021557284) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 1335340) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 136352327729216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 8117369107938839773192) (lf 1827035) (lf 1827035)) (node (lf 16980599029) (lf 909824988243640370) (lf 16980599029) (lf 16980599029))) (node (node (lf 86322065875085) (lf 119856431841296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047669792) (lf 9298140893534214635566) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925227) (lf 101164465455116) (lf 1925227) (lf 1925227)) (node (lf 3178761) (lf 129757136912476) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551816850932691550222) (lf 9150485859658302554128) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15302492292) (lf 8855364995867386429492) (lf 15302492292) (lf 15302492292)) (node (lf 68726792478765) (lf 118756651892748) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1006739467) (lf 3162443) (lf 1006739467) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 100066027552796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9395757068) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 93469494558756) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 98967723868206) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978123) (lf 1099008066416705644) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515448) (lf 11140923430) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 102265520603180) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897460) (lf 16643981396) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 14497022008) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 1409392645) (lf 1409392645)) (node (lf 2214830105) (lf 12080021528) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865450695) (lf 9150666024534118629430) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104396091621) (lf 8117306064141126238228) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 1134992876326191132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757764691) (lf 1004413778584485924) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528305913909) (lf 972878685588095012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 12416622757) (lf 117659824472116) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956382669815962) (lf 6789068426640514777096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615731) (lf 8707755008982864412714) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 927847087293972544) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 98961684070444) (lf 102816351084699) (lf 102816351084699)) (node (lf 1941733) (lf 8117234002149041668108) (lf 1941733) (lf 1941733)) (node (lf 8658067577) (lf 120959567364166) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 5637505048) (lf 319523) (lf 319523)) (node (lf 58829174300683) (lf 8043744292016778559552) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 7748461254658811691028) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098436) (lf 3490145) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12886327440) (lf 8043645193033766928412) (lf 12886327440) (lf 12886327440)) (node (lf 51132995624981) (lf 122610043469874) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 120957285662756) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496403) (lf 98966985670680) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 12482936890) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 9002749773083725561864) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8707854088174666743850) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 864770297587499024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551351525532) (lf 112155823800364) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577781927) (lf 7305658327697637818380) (lf 16577781927) (lf 16577781927)) (node (lf 1157563659344281792) (lf 1062960569982451786) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 40133852209159) (lf 3391803) (lf 40133852209159) (lf 40133852209159)) (node (lf 1026919682161262724) (lf 927847081589604376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053962173398212746) (lf 9298276019115222040654) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792662171752) (lf 118757188763668) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 3244397) (lf 1140973575) (lf 1140973575)) (node (lf 133602945179827) (lf 9298239962830412316700) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 14093533247) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 6789167522324991524902) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371454885892) (lf 12215148598) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 13422461000) (lf 35737953558581) (lf 35737953558581)) (node (lf 23623073824) (lf 972878683709046792) (lf 23623073824) (lf 23623073824)) (node (lf 141304224719085) (lf 120958225186866) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 6641611572038928285712) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581217) (lf 9150404814656219037748) (lf 1581217) (lf 1581217)) (node (lf 8255266891) (lf 9002839847275296391180) (lf 8255266891) (lf 8255266891)) (node (lf 3293449) (lf 134156257230956) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 1564833) (lf 1134986279256752144) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 1135006070466052148) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722466349) (lf 8707854071681992327180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5033287691) (lf 3391821) (lf 5033287691) (lf 5033287691)) (node (lf 837765199679471754) (lf 112160655638556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1504262753983479822) (lf 1004400583371014164) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315731) (lf 8707628904894762926116) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 3506553) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 112161863598126) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696388194831515674) (lf 6789032397843495747592) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775325369) (lf 1062968270456193062) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429905047) (lf 131952334995500) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261812) (lf 138552827412566) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990891) (lf 1062968268442927112) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 134152767569976) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 10000343173) (lf 10000343173)) (node (lf 2214797329) (lf 13422362648) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442438) (lf 9298239979323086733370) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9298240007368016167116) (lf 91269397528596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42332338626571) (lf 3490135) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040452267) (lf 7527082315773431414812) (lf 16040452267) (lf 16040452267)) (node (lf 102158438002440724053245970) (lf 122610043355172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389300) (lf 7453376408669798318116) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025317) (lf 138550545711156) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369947) (lf 8117233999950018412552) (lf 8389369947) (lf 8389369947)) (node (lf 8255266875) (lf 115460130095146) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107144219) (lf 109956800512035) (lf 6107144219) (lf 6107144219)) (node (lf 12953542813) (lf 864791188308672556) (lf 12953542813) (lf 12953542813)) (node (lf 1876133) (lf 6272631652368769122316) (lf 1876133) (lf 1876133)) (node (lf 8658034801) (lf 1062958370959196230) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 10134560903) (lf 10134560903)) (node (lf 1368227) (lf 864786790262095896) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 9298276011418640646208) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 111060607123476) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3195235) (lf 86321394720901) (lf 86321394720901)) (node (lf 131954281660560) (lf 9150485866255372320796) (lf 131954281660560) (lf 131954281660560)) (node (lf 1531274456545771540) (lf 14966784056) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1135041812513980596) (lf 8117513238520078680100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801122323) (lf 837759151358033948) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 138550948364346) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766861) (lf 7453250292487068925960) (lf 139103053766861) (lf 139103053766861)) (node (lf 70926889558109) (lf 101167015591986) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129505521677) (lf 6641530507245635469328) (lf 51129505521677) (lf 51129505521677)) (node (lf 516155) (lf 1117012562409111596) (lf 516155) (lf 516155)) (node (lf 62129454243913) (lf 93467883945996) (lf 62129454243913) (lf 62129454243913)) (node (lf 3219847) (lf 14093713490) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 1116998268757737496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710733) (lf 1135026961187029076) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 8707854076080038838292) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154239495) (lf 3375473) (lf 3154239495) (lf 3154239495)) (node (lf 102816619585683) (lf 12214255660) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 14764703807) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 7305739406784581795878) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 12885450816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023607) (lf 138551887888456) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 108860778528776) (lf 843877) (lf 843877)) (node (lf 17249050845) (lf 990910677223440434) (lf 17249050845) (lf 17249050845))) (node (node (lf 14832378013) (lf 7527082309176361648144) (lf 14832378013) (lf 14832378013)) (node (lf 17248559265) (lf 7527136372163099492404) (lf 17248559265) (lf 17248559265)) (node (lf 15906726091) (lf 9002902897670079692812) (lf 15906726091) (lf 15906726091)) (node (lf 3293453) (lf 8707854110164899299410) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 1564827) (lf 10469212184) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 7527136373262611120182) (lf 118211393167559) (lf 118211393167559)) (node (lf 110016824881924623630630956) (lf 9003074034455920082956) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 119857237147676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 14966489108) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 7453286336677250744356) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 12416622771) (lf 136351119769646) (lf 12416622771) (lf 12416622771)) (node (lf 121510733373595) (lf 972854494452875272) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956054201) (lf 101166478721066) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31337759301641) (lf 98961684070435) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104751532957909018) (lf 136355548954736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 1062924286098735112) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 1098997068683182136) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 270353) (lf 14362001432) (lf 270353) (lf 270353)) (node (lf 14564270279) (lf 927847081992372288) (lf 14564270279) (lf 14564270279)) (node (lf 1135037413930598604) (lf 8707628896098669903892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42333143965709) (lf 3539291) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 9297969746852769595420) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 12819152934) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187076642734132) (lf 891802893152731172) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 837759150552727568) (lf 14161191059) (lf 14161191059)) (node (lf 16443154581) (lf 112162400469046) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605901) (lf 6567779555349635563528) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 129753781469226) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 119852807913507) (lf 10537361547) (lf 10537361547)) (node (lf 16980074653) (lf 918839882200645676) (lf 16980074653) (lf 16980074653)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567)) (node (lf 8657969217) (lf 14497169482) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 13355835527) (lf 13355835527)) (node (lf 10773132750418740527108) (lf 918833285130780696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314784459) (lf 981894675970031688) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 120956211920916) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3342691) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 30240126951443) (lf 927827290783072284) (lf 30240126951443) (lf 30240126951443)) (node (lf 47834326425623) (lf 1062972119954849848) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 118758262505508) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029701) (lf 981874339434151964) (lf 29138736029701) (lf 29138736029701)) (node (lf 135801968418967) (lf 12885590080) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510666272924) (lf 8707628889501600137224) (lf 121510666272924) (lf 121510666272924)) (node (lf 14020102025499227619420) (lf 8707755013380910923826) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164982626875818004) (lf 105562780467216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564859) (lf 9150404811357684154414) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040712) (lf 9002776796880513089548) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293443) (lf 1769576) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110510650499205) (lf 3506497) (lf 110510650499205) (lf 110510650499205)) (node (lf 819750800901554310) (lf 119852807913496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906480331) (lf 1826879) (lf 15906480331) (lf 15906480331)) (node (lf 7986913395) (lf 6789149506826970382372) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 3482023) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 13690830892) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136903762043081) (lf 1826920) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 108862791794726) (lf 2039929) (lf 2039929))) (node (node (lf 98966516703364) (lf 1335380) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279119897) (lf 131955086458956) (lf 66524279119897) (lf 66524279119897)) (node (lf 827427) (lf 111059801817096) (lf 827427) (lf 827427)) (node (lf 16980484317) (lf 108863999754296) (lf 16980484317) (lf 16980484317))) (node (node (lf 14832345229) (lf 8855247882485865283600) (lf 14832345229) (lf 14832345229)) (node (lf 15369609417) (lf 900818887158333492) (lf 15369609417) (lf 15369609417)) (node (lf 16846250187) (lf 120955675049996) (lf 16846250187) (lf 16846250187)) (node (lf 3440913) (lf 1062970472834891868) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p35022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c180427f84ae09fa27ec56909f913ee2b484fa89f315a427c436387c20d8a1b3c3e106cd0c1612d830485ff096c17f430384b60c0a14fc259053d13d62b484f489ef15a427b452f8ace14ba295c5670a5514a62b385288a5b159c29651518b6242825fec25917f909be12a826ea0b715a482d509784b6425a834c3e120d1453e0229028a18704c417290c302dd4536243863ea29707f40bd51498356451e4658815922a20528a2c5d10505209e413820ea287151c88248b791a222da432c91510c9450615a80a5053544fe406890aa06f16bc81b513d8c5218bc2ce513b839605fa161c7ab058608aa89cc0650ba210da89bc109020a009289ad0af222944ce3e08570a2571f042a4815d222a42bc8955131a23619ea897cb59146e0dd459e512d8a924412895c233225306d40ef5127839603f411551258f72152488a9123846a448646981df1047220c41151058482441288fc1bb0e72144e2568512a23b00ec206511b8ca619442ce5119837a009288bc8cb122724544895115846a15242b85113a22628d41bb8a30a2270e041bc8b3aa22308cc882510f806e0202886c2b30531434e2db90d2a2171e443cc8780a2131a6c88450ffa1fe2912884c149098d426e3e2909b220f2f5c2ce51058f8215c485186d8a207180c2ce5101807a022a830c04120c1212e43a884aa1ff2d9c1ba8b46a1fb011c20750fb827e132287ccbd721e543de00d8080a1eb15a428150f380b20a12878c5670ad2130a5ebc5cf0b961eaa172c25305c92f565ea84ad17ad43be09f84c6a1371f1484d50ed8b6209b2875c5bf009a1784874c07721cf239c3f7c8c50fdd439601b8086a1c70da40c980868d0f03c415845c58b8a1a1c1a490e18b0e09dc3f288de97fb180c056829c97df197c32d859c97d30944049829094cb37a40d28dac94b729ac52d8a6517d20e045f74a6586ea0de45fe4a5b94d6299452d837714b9437e3cc878f0e514376128809b052109be2db804704dd436e09980330636134482e90d9a0aa05b2406c8c5101909a601f8268a1af1df4369480f90ea203a86ac79b0f1e16c433d50d3808e09b2868c5910b261d3280dc5d12035433e0b381de84fb1e7c3cd827d0589433632583db01e20aba47cc91f124223e21f5c7b307aa09041f550cb8c96185433850c98f7a15ca863c5a90bda09440499077051e431681e8830a187215c40350c18e7a1f0c3d550bf8ad615a421b50bd81360a3a42bc91910ad42ee0818128a1730524265434b87b20d2a807c3d5201d42de02f810d086d0bee012902105f60d9a85ac0a308d142ce2b48195004a06f411550b190ee2136494884c842f085c113812883bb15cc0ee90af919242b6490881ca08b411444c473d8e7a42ae39d859c81d317ec33140e581ca004c074428384ae0a0a854c0a308d5406e12b901aa14f06dc28a44a58ad6043425250a5814611b2851c87f119f234446750a1807e09b284fc73903760e7a84ec3df0e92426e32887aaa133159c1ef874b0f55425e34d814906014256345859d0dda1b5283dc58720f61892849c5a504c942462e380530839423e131908d80ea246e41987e992361fa2395c13d0e55422e0e8850b21131d3c2b1472b807a07e40bb47278e561e44393508783fe039a842c7c50f01420e1318579210323bc41a507f8e7e1e0283ec75908f2189283dc8eb1232235283cc75909a61af283bc24d00620a9c13350758bd61882839c1d102dd41c62f682a50c4123be48788eea0df0aa4088906d8cca0b4a835c83904c51f763ee89090d7941a637d819706cd419e28c84c8a0cb00640098084911f223c48c8830a0c71634830c489081d417e268813302dd41762d5831b04cd416e37d819709f1416611a820f0ae2209449488c6a0af05bc82ac837101723d440550538082102a313c1d908f2033a311c81711a2245a0bfc73f0a5505ee0bf801502f5022e05080de8113022c00880888af3189c2bc8622a0a3412c0bb504f8bd611cc312502d8c0602b42354007800e0014816504d82ee007c825812501bd412e09d8139045541062f0883da08220f2252c661094941260318024a033096c1969018a05b1a1417248458ad612923f2c7e5108922264628888908f40b442350478f1a19cc4939045925223da442c919111d1f4e3e98884a0872214820c91911c140fe2458ed29d1b17b42f58e8ca07b2464423503b87da0e5a818c255206140d64708905206922963ee88a4a07316fc20d5037890e103a471c5e10faf1f5c47150358bc2160c35a503384aa009c818c33b04d1216e3ee885a866b095419a8268907f20fc48d88588fc31f84424502f8c4a223c816c91911d540ae48d883ea05316cc2075027805a00a46df489384aa09a23f0c7e1112509b612a826ca04b246441e427184aa09c2811c5c10bc12006466864191fe20020cac191032a009231ec6410b1618f2810c193031e009280fc73f038614aa80ec0f10235406e0328284841b0834104873507421d84611c86d1252247236cc3d507d51b4e36c858d0da529ae5358c2306fe0dcc5334c2394d6308c1b88a7694d70df41b7837b14d5406609e86910601405e0df81c308d9098e1268262a02b0174030822aa02301048085013a0264054014802d1b4540568098d2700623442809c02b005e00cc68950118902103a807c24107d1) (ReplayFast.packedGroup 6 0xdc0be520d8b16165c36a520b8b6a09aa904c8b31195481e21184a6a40b22ec464487590ea1452901c6d903c2208443f520181e604620c2c64901e620120c1c18503060b9442d87da837b06f40df8024a3ff1a3c87751fd8c8220aa8fdc8f70ce147e62d986d4a3df192c07888c7119a213432088fd219a47bc08c47f98ff223ca8fbc7b5230147d637987aaa3e7193c24b46958d2a1eaa8f8c64f055d47be1528670a3db010c13851eb8bc247a63eb8832a3cf1a1446a51e590fe478e4678574a3c31f4441882668c9b08c432690c6a3bf03c408c51dd8f420b128edc7b30ae547660da87350741475e2fc8298a3ab16cc20651d38f6a474636c8761239f242443c51cd847a03048c051cb85160e828e4c071023545b68b68670a38f15d48a381aca38b1f5c47651c3808210228e0c071023a46fe4008574a37b21343fd516b87d245ac0d651bba0420da28dcc0fb093146de2a791b4836306c40ef51b5846a02f4864917d119a08248d9c641023141f620986e78dd20634272464d8e6a06d41eb854f0f6608d446388c910da42b448483a1073e077c0f087610ebe41f404985ed0d0a04c405f862111d640f442b88d5051e0b94373864d11b545ee324917aa3031b648c08118a3631d84411c823124946be05882a7054212345fe8f3ea35b0a9c6eb51ab83761ce41d04dd99bb20a9c7a451a983c2207c08c51a780b20a0a8d2c5af080d468e3da86d8a34316c4135519f838614b28cec5d10869466e10e8128a33321d449151978b524656153907723274204312517d846a45f28c8c45d015d463e22c84a4a30b1ec48c290c8a31b1cd4495864b051645a647b884d10da45a4157420d8e6a1d84106891d109a0aba45fc459103307343a5852c8f0b05740ef46758352206445f466f8cea1e14337518b846a15ca8c4c233230d461646488cd121223f48c251878f7e1b628c2c7610f1219c28c1c6570cf54606401887ea2ff1f0436c517da19242bc0f0517b81e6125a8bcd16d0ce545de0da81e0a2eb028c073517383c245c68578572a2df1cfc29649039102240a409d0ad102545b68b18574a2d7205c43f516984120e828b3c1b70e66144a8b2c57322c7233c480516191321fea8afc64f0561207e320881e91f323e43b0515d8ae21d848adc90911914566400811aa2af036c1005155909620ba8a9c1890355449e46d88c6a21b0294056884480ab015402b822a905b1f7c41650ff841e237a402c1190ce2201448150f98caa129a875c03501be438e00c8080a1b7195433d50cb8072224a863c7b3217b153c2b8509b83661f42439c87311a5424e14483a0a11f052434d8302a0fb1d7c2d38760a0f3095c84d504d807a4132161c3e305850bee1f082faa0bb0f8487145c5849e171281cc43b21d540d612b90f883bb08d40ee4931805a423a497c5a3206924b63dc857092571ec48654627805e189a494c5a720f124862d3907c923f159c893491984ae4432343c3db0d0d245688990fe921f093486d48ff854e431a468c5f1217923161fc9038917b00cc82e4883849a424a170c25305c1097e126825e855f0f6c157429184a20a42147c251051d10761fc841c869b0f641a64277849e09da13ac24f04e90ac61ed82b088ab0fec22a439d87ae0e72156c3db05590996126826484c309341304267849a099a174c25305d10b9e12982e685c7094c17143e987aa0fa21f3c3d507cd12de1fe84b688370fe420d44b387fa12ca25dc3fd097512d61fe84b49053220c414488191062202439c88310e5215644188549033220c40c480591062012107c8d1041d22be46888ae90432344410489d91a2227243ac8d11179200e4688802902f234440b400f90ea003a41dc87510751fe643a87f88fe321d43f8485f90ea217a3efc8c50fbd230e46288c28fef23143fb48a7918a229a47ec8ff11f9226e47f889a90a323fc42848ad922a22b2430c91510c122ce48a88b29213248448f48bb924222ea455c9211155225e490889690df248443748db9252236a3f1c9290fc522e649488b8913324a444c486d925221b247ac8f51211230648788c09123243c44847f5921e1fd246ac91911a91f4648c87d091432464450478d92621e32493c92b0f19237e497878c91bb24b43c648db924e1e322c3c8db0b0d236646c858691af235c2c348d591aa161a417c8df0b0d20b646e8586841f20b4107482b9056083a414c82f041d2096414820e8fc72094107400f8fc6003a3efc7df001d1f6e3ed800e8fb31f6400747d58faa003a3e8c7d1001d207611a85731192248440e81b503be247c39a875f118e24a44368313073d4506022840e87370f5c1cd439f87ae0e7a1d0c3d70741114e1fd845288af0fec22b445187f6114225cc3fd097144ee12c9140a267159c89d5103848244ca0bfc56702fd43ce12b90f2a1bb0964881426984aa09a2864c23f2191403e3e0900e84fb17c486e4109821209f285cc69b217141de2d49076a13f0f5c84f509187f24242831c04120c5407e2ad901e866b010c19a42c587c60b12135c25504d512a62b584a8852f096414b429b84b20a6a14cc2590531149e2b38526894715ac25144a18ad61282253c56b094d0d961f0836486d30f841b4436b87c20daa1d9c3df07650a1612b82848503095c140428784ae0a1a14ec25905390bf612d82fc8603)) (q (ReplayFast.packedGroup 6 0x23d482f86bd125207443a785631ff93f3e2c5859f0b12009c9e18ee91b3e386c18d93130d0604cc0138013002212dc25c84db0a1610d42368fb71f9e013404a93c4a787167c9e18e00a78f0c6c989d31311514f1618d824d0d0604cc1fe87d1001e241445493bea7873b449e0c68302660934153831b117a20c441b88a111ea4efe25b86bb09b64ef637f8504a1b3436483b53bb860e0c3c1808f7ca4e71bec939502f812a17ac23b902f08a94ee600f80e6a76f40ac41953b58a3243ea959c3df07ba0ccc95953b38b561a1413282e52763215c41853af86661b4a9d6c33325b1480e1199202a58b4b140b753ab826e1a2425c53a9a64a237a9d3c5ad0dad4e96046829ea74717dc31f53a18e9e18929cfc71d0da94e7638e86d2a73723d4478539985ce4e5e42f882ea72b04fc0bc53938b164e462cb86cea71f0cfc369538d8a1a12e28fbc23d23ed4e2e2c182e4a713241435b5387a04a09d29c2c015003e038a9c1c5ed0c414e0600c80e2a6ff005400f80e0a6fb012c0d28072a6f716342cb863ea6f31c2c35d531b890a4c6a9bbc2a704c54dd62f68920a6db143422b5081a1021882990c43b26a132fe9908cbf09161ea43cb867b26d94dce03a9371a1ce177a98ac5b7214132fe65f92ad042e4c529b7c5bf0bbd4db61f183dd05a14dae34784c6a6d3006c008833f02f94d9e347859c910f0c5c13247dd8fba221a9b2c5f122aa09f25dbc37907022eda9b1c5910c7d4d863f793509137226c45a535f8fae17729aec1370fa14d6e2d686cf0b2e18da9acc5890b2218ea9abc18924de188e31181aaa6ab17dc85453538b5a1de436752b1a5622c829a8c04d00ed4d3e3858b34a69b00cc0d29296a697165c368531f81264c7a9a4c011003605f29a3c77b0dad4d168f485dca687024c06453418fae177a99fc83b04c54cf61ef83e32677180c056829ea64332fc1f083e3264216241405339a56e24a246bc8d70bc14cde8f485dea66b17b446a53338022102a998c3e107ba2452997c5f108a94cb600a840ea3c7478c434532b8022103a990d321197d4ca62d291eb11054c9e48d8262a64b03ec1075323906220e43e8880d017205ba990c3e107c6103c008827ea63f1f7c41c531d87c20f8c2e88065050d4b4e0198315034a4b4a98dc5f721494c662d7840ea62f110488e531587c60f74167531390760992988c62111e620ec130530f8dfe1422986c095261720e43fb80cca613026c2f88456a60f16cc830481790d2205c0d55305906e4c0e47a86b6a603122c2074aa9878e2aa297fc68f0d9d4bf60a4869b06094bee2fb8636a5f300ec20552f78082103a97ac8ef0c3d4bce12f92dba5b60322978c48b08154bbe42a878ca5db16d413652eb87be0f8c96a52e9834a40e2973c7970f4a1c8a5dccbc506ea2ee2972c3df07c6475a971c16d227e1aea970c69105fd4b7e3fc80cca5bb024c06652db8fea20d296cc71d07214b5e1ef83dd07954b560508296a5a705b482a8882a5a31bfc1c852cf8b5e121c20352cd887616fc965c04d08394b262d9911ca58f00cc0b692c5a0aa0992961c4e721dd4b063448137096d4afe09f817ca57b16cc95dc44522394ae635d92b791ea20da95ac6850d754ace3bd83caa56328bc1ba8b24a55f00e42da8270a55b0f841f192ab80b209fa954c3d70e6a236a953c23d23014a9625f84fc8d2b1a6434a52a38e6a1d82950ce4d1f2e0c6c75642f585ea052c3478340a53f1b8438651f381f647ca94ec20902354a6e29b873325331ecc11a9231218d48f611f80f3247a15d294bc077252b246c13250498456050c8245293839a1d2c29552338f6648ca948c1b50e6a0e7a947c7b30a6e15ca946c53508963f02900c23f24014a2e11f8574a5131ba40c6834ca50f0a2c8ec52858a9e0782941c1890dc2138a940c83b105d49fe5238615148549f62a78b90a4f7456c3b15279a04200941768366a4ef08d40db853922e52f661bc81870dc60d32557caad17b214e45574aad8a6e153c55652758c2a1d8a939c19709f9471e11d91c6a4e31ccc8ae526f8dc21c3a0a1c147028608aa936c54b0a9a14d45764c358e6a1ccc61a526b84721ed41bd83e8a3a31ed4399853f23a149a61ef81c10455481e0858655240d117e0e1845f0a59485e14d8659242d45fe120887722fd499e330810d094d49960df9191820e4642931c1f320954986022817ca4bf21bc43c525d8bf20a6a92dd0b1055d4966120917ea4af21b41d051fb91b647ea929c0bf24a54956079925384624946863924f900204620c2c7bd047e06128fed1fd0231493601a80dea487490c0e382fca497012c13b5243a12e490c17f52498c020a72923c15b045e077a922c7330ec1490e34c852aa48300dc041523f831e0d8a91ec4972477226c46652398a8e08ec9195237832e13ea91ac547230948ce2b89231a2b61d7a106c28b041945763d9915ca45f02f4402489f9052227a916c1c7045546c6296821d108946660da8735236207828c2c6152309429e39990a723321d82915c03d01bd20762a7881ca4530b6c1b348d78fae235a913c291009648963ef88488363054c0d847d991221f62909c7c52425488e825817ca44300dc02a8024a43f0154040521da2b615c290dc03b0811486640a887b07d1485e3018844a42b108c25152138caa4846319867aa41f) (q (ReplayFast.packedGroup 6 0x26de2c481a51097159c7f48d051fc63ed47cb851d086a126c276884b0f5503160b1816700e6002406248ff826616342c5859f0b120ff48068eeb1c3a36841538fcf11fd267e04a8477019123fe008907710622284812824d0266009c00983fd11fe3c6402587d1012602547a98fd108da142c4cf82a904ea160c2e384bb1f72136c21a499f80260a6a47fc01105060aa415988ff1ea50a7e14f8e6090c70ff409a80910fa10fde284851f0f921eaa14fcd330b3e36a414f8e631cca162c2cf858907ee38a2425c71f0a110fde1fb8e56909315742b281c30a5d0fde236846b054e098c41887d3091e0d3428588a10d060fdc25d84db086a394a1fbc2a704c620c43e9848f069a133400683f71ca5147e28486ef0a010fde153826310721fdc2b38435093a126c64e8e5f1cba147c28e84ef09da08ac3d5884902220fdc42581f70ac9212e2ad8248909303140e885650f86142214fce63053e38a22ebc2b305350a7e23b85eb012a0a9c1318831107220d444287f711de115c06686250a1614ec0e8874f0ac6397a05cc027002a004c0088e0f01720a7c2eb8da8901f170402582748baf175c73147e587460c0a2ebc58b0b3e16247148e65054e098c41a88ef106209341fe86830fca395c2f5847711aa18842eb8c588fcb1a0c1538263106222843e9846d08d6142c24784b90966002c26d8435263e394a305c3111c8912d630585de882b02542f58f68853f16342c5859f07fa34e46938d3b1a220a9c341829f20ee20c441c8837207a22843fb88f50d7a1aec3a787590e1634dc69784151a5a4eac285846d0ac634c40e8809508ee033220ac31f06060e641d18be91a550a7e126858d0b3e0c1c18883171a5a34bc1808303069e0e641d18d291a5617042f6915517d102e62c6858b0b3e162401380150026004409984b50d0602e414f8d4d1a26105445488a1101e212c48287e5060e0c4c69f830307320e8c5f48d3c8fcb3534341905f0d7a24a40e8874f0aca352a20ac3fd096e12e426d850b086a11b46a18d450b7e02542f5847718b226e420a882c853f1a0c09983fd049a0c6c14f8d230fb612dc25c84db0a1610d42368d191a3616fc2f5850d0b0e348447a880b0d7a417c3a781d10ac51f6e18d88a91076220a14fcd8f06361a0c09993c120ee20c441c88371142203447a84b920be1af4494850b03a21d3c2b18d9281731a0c099858d0b16167c2c483fd17fe1f9405c824d063609944188839106e228440687f711ea12dc25c905f0d7a1aec26d850b03a207643a786ff0a0a11b42b18fff1f960a9c78140b98d0604cc2c5859f0b120ff4750825306260a7c40688a720be3e2c21d804d18b202e43ef434d8b7e10ec026841a853f242c34186bb0dfe0a7c40388a11d8d0a7e48586830d761c0438586ff1da61af43a8813307fa417c0b681d303363aec4528ea110ba094c17282e70732210c1a685c1009609d42c382a90bda0a7c747434d90920d34431886710de21441d085ed054a024c2c3828f0fb616ec07b82b08fcb16242cf8f070d0604cc2c6858b07fa267c183831906020c0c3f2888b115223a425b84b909b6142c21a846d21c216fc21d804d0836177c4db8c59089620bc3058ec8a1c30e647558ec11d6e0d3c1d184771d023a2c4dc85c1054a4d923f2c3990686212c3f2931321c20d3c7598be907463a22870c3991d0a2fa41d18e7a97d317b41528be89f1712dc26d84351d71267e2c4859f1e0e1a0c09983fd1f162414485890d1142203425b905f02da136c5b781a5086a10ec0378eab063e267a7c5c5890b3e3c1c34181330b160ff435d86ff0e163b1c454880f20be05b45b7806f133e0c7c756499f9802267c05c800e9d8f1a0c0998ebb896e12e426d850b086a11b42828ee11d8e3aec23b843b18b13c1e09983fd049a0c6c7834bff8d0604cc1fe8f8b21c22ffc1328831107220dc450880d11ea12dc25c905f0d7a1aec26d850b03a21d3c2a186ff0ac614147064bff87fa1a0c87093230d0604cc454890d096e1aec26d870b086a36ec18f8dbd08762ffa991c3fd0d064384099880f0fca05b40d28dbb26460c7c180532386860d3c6da93138b82492a870c30706360c6418083031b8e36ec1a1834f074636d46db824f0b82012c2f690e09f173e2c189831b1b713e2e341813316de10ec7c584b709b610d46f84f8b915220ec4418dbe896b12d47024f878b7e10ec2f044b5896a3fba798d02b0fa93c1e9898264896b12d46a782a716053c0e04a84770fa203240368c58896b16342c5859f0b123b540998027002a004c00883fd049a0a9c13192d3106220e444288a10fde4c4c183830f1e620024025804d1e0610cc21a848f09b612dc25a85850a1611b47838f6988ee1152781cf871ec24c8c7814f079f163da47839323869e0c02798c8a1204a1f4c0138015002600441fe87d101260254991830106060d0c9dd843b1e6210d426d84b7096a160c285827708da3c1c1a78f8a9e630e8c79853bb98b202dc03a5323802600447b4846d08d6142c24784b509b610d47b0931f88762312989c839101a05b4989806f16dd4c4e9918b7a9c1f39847078fec9f9f09340138015060e0c3c18a93bb1efa3e9c1a783031e320e8c0258f53263e098a707c1330b3e009c3418fcf20063b7c707824d054e0c6c9e388bd097220e441b850b101a) (ReplayFast.packedGroup 6 0x9043e083e92146440a4dfc3ed05b107560ea8c9e925f31d429c8ae683ab3b246788c2d19f20754412c4cd1a0d10662b4850083ab30b467c8ce70a1a366c9e480b119fe1e7411487950ad208643d185670ad631d40ea8c7118d226fc391848d06da16bc2808a7f257610e421f823b031204a40d58a15102a03cc4658d0719c631fc64288250aea106401488630eae24ba9e4cec90f2a1e8c39085671a1a342426693ce9b3733e46168ce71d92366c6868d09099a4f229eacd0d0e16336a44fc89f092d3c66079823f237e046a483c1d7022a3c6406348e391c6241a661c5690ad6330c89c8ce4a7a700dc9e8c059010d4f3e2868c74a79b04f41814c2d985a327a9e5c5f90c7130b66168cf4a79314342b38b8a985b02c48a7848d19ce33e47638c2d0a1a33c2616c567171616cc11287a3067e1dec36986d70e3a1a441b385670a8e306c5428c2d06e2335a9e3c5a50062099a9e2c50d27554f0e19e8270a7831a4409e832d06053c6678c8074a7772d7c1ba8b408837014c2e3841aa60301042d79300a74315a42228500a17f15a42b384c521e2006c2c990be80a301443e8537583a205ea9b6c8b310494d960c4823b0f6645242b853638b160a72991c1ff0abd4c7e2c49362a4b72adc29c8c04a3e3121c8cec5af2281466e1529374a303159c574853918ed45562b3856b227f02b4301846ea22f1a4418150ff88fa03e2876c77d0ac143863a7856089bb137c26e8493092243fa845c01901bd03e62b3856b08d2119c009858b081d03d607a80f90fa142261d183caa1070e8c1e4506b827a498282bc13d02f93ffe89f86bc9f9f0ccc3c04fcd847e03cc8c04fcb9f962a142a38a7e9f9714dc2998a829f731a4436b4f8b81f647c27b4c0fb0c9e496a78cc7f50fd53c1e8b186729e074c9c03d4ec98ad2159c75d4ec78d1e43c275dc13f0989383e3bf81fd0ac136862d8832f04d5367e01c90ec9b3b0c6c1324d9b8dfe43d21c8c3ed072136162d88d67867647b26afc5670ad635762fb84668ec71ecc3b14d4b8dc206243dd838107d221ec40a88b3122606b4272843b0e21351629b8ae29a7f01948ce4d398a8e1aa449691170e1d34de3e487289a5b050c2634d2b8422466a694c3990539348602982749a37025423a936c9a230a9c45e4d058542357a454c8a906220c4c69348a99a5a0c6c69f485f8b0a12e2201c5f90805062e01d818b1b2114763fb906a89770e8c5fe4405a0ae41da0c5c4050266062c200803b008e009c0098683097611fc2438d47049a0c6c42f81d90a3a417c403880b10ae20dc45e82a11aae17e414e839907460b9c6b1485f8b560c6c26886830266217c454890d096e1aec37f84db0a0a364a42fc31b049a1a0c099885f107622f41508d5d0bf20a741cc83a305ce359a28ec4d10d0604cc0ec850d20be12e44508806897710140c584010076011c01384bb1a9a367c2d5831b09a21a0c099851d106220dc45088f5096e1aec26d86ff0a0a365a25dc40509a2062c200803b0b4e12ec9e08d88993b229c42e4c898eb2420a0c5c03b008a062c6994bff8f921c844dbc7a10cf51016022803b1a650756255853103a9100e1d1829c83171014201803b008e062c6a345638e7e149a0eac5270a1a11d4631418b89a21a0c09980c50076009c126831b0b56158c0c5905f100e202c40688a1106e242c25c88bd0d7a0a843a7863f0bf217dc6ae850d1aad062e2b185ab0636093426886830c0e04cc06284070076009c00983fd03aa074c0ec8c89136e26e46ae82a1012622f4418883711421f4447a84b70972062c35e86bb0e661ebc3b08d93124610fc10780511af126e62fc863e936f07642d5831b049a1d3c35e890d107622f415080c31aba30042fc83bd0539158e013856291ff17e431d45638ac60c6c2d5826491730acc92e45638b560c6c26886830266158a425c5a504c51f6e2fb846a880b00ec01380130806101425dc0470076351a202c4d10d0604cc18d85ab080a367c83b8831107220dc450880d11ea12e482f89290d7a142c0e890891b3510162d5831b09a21a0c09984050976367428e8563906220e441b88a1101a23d425c905f21161af228ec31b110512ee18d824d09a21a0c09981d920be201c40588a1106e12e445e850b0a1a0a846c28d5f092b180c23644058b560c6c2688683026641dc86c87db106220e441b84b70972221440688f50312142c82f89290d7a1aec0e881d503a61d3c3aa87510e161c040d685631022322445c88db0fc6145424a8414880700ec6c8429fa3d2098a062c0410076011c0228027002600442d985af080a100c05c829f09a236440088013004e0a7c06284d11c0903160088013004e0a7c2688ed50022004c013829f09a23fbc0088013004e0a7c26888ff049a04cc2cf858907fa0a9c131883110661f4c3eb80c5097616fc21d804d1f0e10743e886ff09b602542828fcc8977009c1538263106222140088fc7082a3ed42478432818b009c2cf82a704c620d447788390fee1fbc406883111421f4c26884cf0b161624009801108da11ac247834d018a26dc28582a702663fa47da843509b612ec2c2851d02d20c54425451d83a202fc9d08564818b162c009846b08da159c09984d1099e16240138011018a26dc0b4807303a2012c65f8fe91fc63ed428e8435093613b43d587770ac9)))) (q (q (ReplayFast.packedGroup 6 0x23ee48988faa8ab2334335c8fd0cd50afe15f8662a8a70284071545182820c02a27d3e500e951365848b7f0c362e82a25c2a9101d512602d8432a88f05bca22c00d0199510e0989276922324443875419805a506229fc7b50a7d4c462d49310880b00c420250d980624362696cec71a59470611b91c0a8631bcca1853798b464de2a0dc23d28351ad62d386b4a7670c449d94d398f5e34e2938c53724e14d3618a934ca4eb1ec493a5285846a4a1291cc7b3247140d69569034a82308d4a0853dd8a724f72a20c12324994dde018937691a300cc46853f58b5a4fd2676c4cf19d934461268d1095530f0c554532587b64c928b3c53d22cd50d61529434a87f00b442552a58de64a9222fc55908bd431e11a90c6917b093445e4c7d829a31f287cc10321f1407e2b3901ea87b16fc2e08efea8770f2c1e9943983820ecaa1bc041090245d2a1ac0930bda0a3aa19c51908d950c62cd8195004a109c27d542f8a66440aa16c05b0886439291bc6fb246d0c8e34883230da90d2e371834aa85715cc91d8498a853070c2955427862a0c646a7542580c610c2a11c21b04260802a10c5fb08dd507e2e48432a83b017c115541b87ce42c43434f7d82fa08027b0c24301fe08aa73cc13103a939562e082748c17182c187831b1ee9182e3058e649c87390c188830f1ca9390e721831b1ec1392673c8f7d0636392273cc311061e39e2a0cd32700e5505e34a8302a82b15ac081822aa82708e40d554118a7215c2a07c5551182228aa06c5491cd9502e72f8ecf06363fa2a04c6590b39501e30a87b10ce1501607986490931500e34886cea803028414e522d8f261e6c3c051d18f861c8243ac567245914fe29f8733248a4744491820310e94fee12180db21754f760db932ca71b08d40ef532d846a0782962c4c50b1a4cb287ec5b721f949de34282e4a1ff0c6c1898ca882a3054467a4ca5829a3292862cec719e133b6099938c99d70c8c1804c93826604c466646d18bd6187219bc6910da1075601992c482a30cdc6608c93087607540a88cb327f24f7466b41d5993e0754648833f27b1324e95e8c84866f4f240a892bd066e28f464293c9034a335a48bc5ad0bf24fd2468c31504c922be3dc927690bf0ccc81d44af8a1a217c68d444f802a103220ec24d117a431446841578e3a0e4a0a8c1510b1a43c42d98cf109a2341a0a8c151257633d20a8ccc127f650048308c85029a404c87f8cb3009a10ec29883f9198609342d2815126a240e43f387f10fd21bfc3e988e910660d3420e85df04ca1b843db830706360c540ab870f0fa2245c45784d5095e235422790d719d905462d2824d1986058c0a88265106220cc3e887d70bc21bfc87a8ceb012a324aa00d40119f2133c67854019d8e33e49ffc4d31a0d4ff62678d08a7f74fec19ec33d04dd4fee023840d1982104422393ef27d1338e2db8047194533062b4856b19c644e466053f98b4a0c54969800b26994fde99b8264a55f0cf495753f58ef618e2915c1f9245536760198d9c807300e413653eb89a21aea694c85704a6235417385e71a51330e2df85c127d6330a9f9c03b27a14fc61c48502a7df0cbc1374337866e09ba95bd2b704c920263f48808a7db23bc30e53eb8ad214042df843f19c54fa63ca85690f461c8c28153e787da0e3a9f2d0250fcd0c86190906aa7c7028414d53478b5a4d1a9f0c1f9279d4f7638e90f4a7b307e40bd53358fe2222a94bc04b252d4bc62d7804125e14866020840ca16b159c2b584812169454601f93da98fb31f465281fb0ace157c63e8489194b07546484ca3887e103264cc2510b424cd263ed03118f932361bd9219035531f66519151194a4f6465387590f3a1e543c081d5191a00fc67f87a318fa14cc9ed8c990e461c2c63c4c7d83aa323401f93db194e33fc3ca87a30ace3264391870b18f94f6e1978892a7b307546469155807e4bb28a8c1d51b0a454464650e1803e004c0bc41d5993e07549ec46b58eb21ad2663c5c120f5331634186ba83ab43840ea8d02955b012c49841d5993e075455685670ad6119c2c59140955b33140ea915521c2331c0188cff0b4a11c455681d125ba1fdc41c9376955b07548708aad198933a61f682d6955b11c42f6809322aa331c0188cff0b4a2ab467493da955b11c42f69155198e16949ee8625155a33e29eec0310b4a23cc41d9376955b159c5564cc5998a07529edd077267f0c1c0bd4cc5a2aa3312663c2a70542331a870c1d51abf11fc6af4e0f8b5a1dec7dc4d0f8b4a4cfa66fc3ed05b218cc1e94bd5826e0b9a0eac1d5193e383c66f8d0327922f5423b85eb012a343c67f85a119d24ddc9ed4ce98ace20e441a87f721c132be01b90f702f92f566878d03195e4f7c7648ce919fe16845ea93d783fa334e198817a97ab33b43418cff0f2a15a43d1856719a61c8c385831704c62f5495c53c9a062327a870c8ef019a1894819c1d121c1343e01890331965342e1b3891499bf383c0ea8c9f27ba3b246858cff27ae159c0fe93df1a1e1a0c2b0874f21a632e40bd85a3060e0cc466f93c90e164c129efc1fd0ace43b29eec2a727b7327c9ecd031196547b62db91eca063010c81853d78062434c6594e0f993e383c0ea53cf87da0cc41e94e0f8ace383a9e4c30711054dd62fc829c9b3710e42804c7fa6ea0332638cafb185b) (ReplayFast.packedGroup 6 0x8fc8b952338d52151c91955638a5e15728b9c0bf0a9a45caab0d08f24e5557e02982768f0b154c3c250bd8f5e42f2aaec37f2a115486a9091d8aab73e3caaccfe30e163f7a3adc9090eb5555eaa78024849307d412451498cb2107c8a4555582921322a8ec7b328554c9e993807695675474559553f9b1254fc7c74bd58d0a2f52aa9d1e904c1288e5128377144555460da932ca43b153c90e554f8f521e9c0a094a6aa9b14247c7554b8b9210daaa4c691060103fe08184a280cf03fc0335547805a4ecaaa2c5a92699550e6c48fad08763f7aaa0c241046a08ec5124c5f8a72152462f553f834a3972a9ec7a90f4e54ee04f809d045554e602080deaa6f05141d282fcaa6b017c21955338bfa0a6aa98c54d16f554be054822a940708d4501552da00e0c5c770552b8046166c2645529802200640735527877a0a62a92c03d01ce007c0bc49b184b2096c4d894951349548e1c0854d185953d60ae85530f6653d2a87d50f1021548661192a2a983006421952858a9253025edc37917b545c62a791712509547e2fe82988897112c7e2551d82b6058c561551b8c2a185c604551982ba2cb2a8bc235036a5274439839aaa2b15340ee523b9492081c89251b98d8a1a72892c15d22490d2e0c386e30695104e2098575247646e2a89c01d086554462a38c2caa1f06dc3f14bb18b26165c3314bad975a112c5d84623830e1b8c311550d86f62cd2a85c36706ca064c14155098f66056c2a794f4aa0f1e6c3d0950585f253f6a7e836aaa0718cc3c054d58aa65352a80c6e1255153fe0da90cea9fb086c1d94d39847634e2a7dc5f30c7153e612b825b06c953de2fe93e2a9eb08bc2b888cb119220548568a87035553ce2f9863aa8131974a045147a28e06a2a78c7a90f4e412c0bc5149a29249ca5dcc03d02f12ede5db8bb8a9df175446a514984b61a6c2ce41ef83de039a527c2ef06cd292611d815d22924452510c5db1611033e0678a49149e059c51054ed832a13eaa75c68f0da953a619990d6a9cf0ed457c54e583861322a71c5570a59538635786ab1721537e2a2854717a1537611a94dca65b4cb42b754dd8ade232406190ad27b952ce27d94b309e9536e052829aa9b3131c29754d782c62a6a9c6c1b5215a4e32a6ac75f1047208c0ef516b831245aaa69c6b31669209e94381b5104d534635586a91659209e4378826873b1cd41ce521da43a4a8aa67c38128d153362a5823b0ec51e1e11d8d390d521e1c91c54cb82ba078aa64c1c30ab214b2311c6230e1d531e1d18298a98b1ee42ba54c388763802890d1210add53068a4856ea97f0bac8344e43832e0daa718c22f0f5e153c3b1d21d0ec522a67188e43087622a299ac18d09c549ee2a7927b218d2a9e99a8aa715794cd60ad815d18292a9e0b18ae4819f4cd40678aa6a66b056c0ae8baea247448c2b94ea7830e06245a14e4987161c8a5f5c7b9173d2ace559815d17d538c67248e311d4e3baa305c60b1daa38a41898ea0a65b42bc9964d4f809a4b3499a8074915322a46a754bd876a0c141a054bb9c021c2c7024ea786260c6c75354b987720f0c18154b791123482a5ac7b30a8e15c2a2ac23b28a952ce0c884c89efb007c0df8f7ca963081c0ee47e981861534a5847d58fd21f52a58c23522ed52be2968527038e131a8f1c7b923c552b637084e4a3c708ec8f1549d8f7a15d294ac7bd0ad938c67248e309c87390ca4e5119813e163c06b9118a3c7478c5ec4073a52a01caa55c5bf26515176026945d26dd52a68258198875f0ebc11554558f7a51542ba4bd397a6152c5e74f03805a3c0a8e3c7c1238d529e0a2822aa94b00b4a1f843b009a4232a46c19706d15226489870ca70f4e1c41840838036020a9f2c02d0062348a9a1cd8f1fd610ec7d952f58142356293ad2f5106934862e38d209ad30514a444d3ba7ca203a352c6a511a930be018851d2685000e018851d000522a612e88a91a760c3c6b44beda91a14b2447c88f08ad07961d1834083c7078c10181e4950f081c0ef4a698a9e431c8ad92749407153c86390af03c920763d9881c93e3524c0328661283d274e1d183ce939b274c4f889cb06e627324f8c37906fe27c24e9ca03166a0dc44e94a6394d22cd45f6837914c529a6543837f06e629a2543cc2f06e22a1aa51ca4316ca0dd45a247e586521f928b5c23922d552862448408a93f1224073549d9d86389c1898e9ca8e7027ca39549b865e432aa4cc5570f01525e2a78c2ca92b07341d9549380ca0a0aa38c06128e1524630a86171705523e2e0880f107b20f42ef4d4f9152353a24cc23f093248ec2ba548d839a070c1e8548b80c613bc21a5489874a0c0aa43d45f16c90d2e40a886512260d2c0d583130e1d0c760b186af0639521628084c909f9520e14d948180260064043547f80b2015c1b5547d8f7251ee11d8574a117004484554799daa0c34750547786f62beaa3ac37f15e939f61898e7ca8e707b406f5459807a5162444c84311124242a38c355050951be120945ea8db027c0f680e694970ddc525546b87520a72a34c23928bd519e1bc8af6976b2ed43098baaa8cb45242ba546395ee2c2c1bc8a2aa8c307fc072545f8f8247968f2900ea8bb439c03a545b8e16401aa2cc1f902ee2aae00f80de819f058c55540cb8e3a1422001c0cf0006032aa2bc4832151)) (q (ReplayFast.packedGroup 6 0x352e1b686431a9534f68698d3c9a9b2bec5158381161534f669e83c30abe04448ca82d11bda0ef40808129048610e41838e7b1a9a344a73dcafb14562a2457c912b160537b615b82d09a7b34f48ca82751bda3e52708c55f04ea46546f68dd99bb23aca6f6c7a10abe0f0cabb8e7a9bb337b41508f249aa708d40ae92849a7b1e846a98eee9a2734f46894dc19bb23a441528dc09a9b353415282a71d1d35366a68dbe9a7b0a941538d3c9b973d2470882a11dc1354e2af919504ea044468a838d05a20adc19783c7071a318c29884390e9e0c1cade95a11aa6185c6e54d538d920cbc1989013055210e41838d05087e563403a87e7204a354c830908c9aa73ba44078e8484eb09d41e38d5307861e84ace86070abe190c8ca8e7b1f9f55046a54eefab3a345273dd54f2b610bd617a91869b9b2e7c5b28381148509d613a8d531b6b55dc2844d5386da157c32183c305a204046a94d61a8de2bea6a9c607025208b46a5d57b290d34963d0959f0a09345e11c8d4a9207496417ac9032b0109d63bd85f30b5e18ec23f840121a6157c8ca82751a56553c3c981110f420f1c1e182d10552040415b80af1a2e1c941b495b5122a349417a8d6c9a4b0f1c9ca91b885eb166c21c901305ea009402480750fce409477d880f1f35345e2af83c3232a09d4aa787a1063e0dac8e88394905b026c997457da2661f6a13ac77b0786434c3d0855f232a553c13a836902220b4408082b7025208b42be47f58096513a2bec3072aee10e4281891509b615f43fa8dbb1a823ac40148d4f087e3aaa3fac7f51a2e0a846a947f5a0c2566c6e682a11ddd09d61978274883b16bca7942758abe34541c686ff06da46543a783070efe0cc42d785f30c7611c416881010252090c11682b7055234acaa78439022210fc200847f00ce02bc7e7867d0b3600940958275083915fe029882c883b404c6a3841d20c2099441b88f50d6e34941508d6084eb404c13a857da8be2bea13ac7f50afe15f42bb90612b7e01d43f390250fa209d46da80931cf541862d285ab1c3a0a847a947f5a0c256fc03a87ed0fd623d43fa86b71b9238d47738e99012607640635061a11a566cac7804d05423bc27e7d5a517dd3b5e76b8e2f09a23b9a68acd150abe4654aa787a1058e0e54362c31f06d510766c88d331afe10746ac455f8d8a3f3c08f8125059a01042af86cd2b4e103c06d95a48abf434c83087a90f4e01043cd87930f021224a36822b2b5a55dc1e393b92a520ef4a1b95a90cca10e43a783070222157c20790632a4a167cab4949eab5f28e45c0838116b5157e32a879b0abd56b61e387930f361e0424493b92a5256a43d095af2b5a4742ad7c79b0f260cc41e380410f0212249dc952920c2434cad486550cca10e43a7830702221e84acf954b081e418c2cf949f898e527c6a38d911b0e56bc699549fa93e56fc714802b00ea439cadd55bf8096013474055bb9d724dbc768549f9dfe4232830c0410cae1e6c3c982572b72569c00c83c7293e1e027e7c6770d8b3f3c1e383c320c21b14adad5a52b754186ada8fcf0f361e4c8308780ab7b444457d912d151156ee5f782d0ab73172c14155b78b960aec14155b59f9e122ca7954578b824ca27e7c6cd0b1656a43d4879b0f4e1e4c2d783c3078e1e0408f8125232a0b44330945707fe0104a94946d04563f3c223855f8abe552c279852e9f9f0104ad483ff21fa0f1c3d487a728da08ac9dc95292b5253c47e795772b5b13fc1c481989f9f1b341de83c30b1a3f3cab495acab5f00cc26892b7a56e56ba7e7c3951f9d3bf677e82a31ddd444654d911116bd55a63d0959f06825234ab455b38d0a1af2ad8c369122956b6ad68502a77300549dc55af8d061af2996c235265956b61c49576ab570dac1ca541980965062ad4d1c301b24c04ad486cd081956a63cd879309121e02ad3c6cd2b4d41e63d4879b0f4e1e8483c55a78d8a446aad2c97f12ea44b44a855a3a20a2beaad0d10516c9567e1ca831f1c85567636491d0a32b0aec68ac3c305a1344e68a82a31a25372e308860d1b9646547a8c2a51d1d372e6df82a31a2a3536acc82a31b95348e1508f509a0b348c6828d4cab37012c84655278bfa549a6ecc2a31bb156660259592ab2f169484655958b52168476f55738f261e84ab955938b524232ac8ce2d034a3aba846c02d211a0992aabc25b2aad563e026804b1b9d5636026804b1e01555615391928d371a6caaa52f381260a84979556f8b520992aa8cd530546350277fc04d00963bfa8dcc32723713f3eab4834098c71e6c3c98fce976f08d4aa84a518a72318a525c7bf0c2e55bc3384a29976e292c528462386f2188a511ca23145145b63de916cab1706d4892558982861312511c3811445561e00b802101cd45b630b916c9e0f52742ed8f06ab0b05740d455838b4a30ba8dcc79b0f4246e2ac0c7bf0ce1458e94a91630cdd55fe11c81a8aafb04f40bc42ad85160ab2abdc7bd22d950360ae940caaf309043e0857521464962abbc7930f4255d63648722aae71b2439255718f7e19b4ab7c903230d55b606980d9204130be1508c2eaad70a8476e554f8426088c09444e18dc21382411c735036a208a562c79b038a553c1d9482390461d82514cac506ea28a2ab4d54f0609559e11c823314514766863887323b155962a58572a2e7) (q (ReplayFast.packedGroup 6 0x57ae1e182ceabd3005c0118178abcf0acc6da55e58076111aaf1c5f70b39578633b87aa914f229c48555df8caa57763e4867aabb71f243778720ab8b016cae255d9803605e2aebc445011146b601d8441235954d624e9534abab004c040502fa05e1acc83b55d38bda464aae8c0a301c5573e18d905cab9b00dc9ca55cb85520b4aae4c01b098d571e04e80a3108957162208086ab87122c07255c1827e0092adfc7d3259956f602285af08fe103aaddc68905c956d62f58456ab6300a403a55ad906256b2445c88b0fa620ecad6c8e1287e185c9b755a9a93a4824272510d8caa443492e417181f605c2ad2d51f26762112ad0c6c10d8e5022acec3e10de21eaa24ac0ad0929562e032958aab1f1bbc3915015a02a0a1aac6c9db00e228baac5c5d1086549261d59248ab031a5417f54d38d52534aabbc6970d261eaaab9c6f30f561a5c27e556986360752aabcc230ebd48c6346868b0f55078611880bd03c148be118922ea2bf05cc0ba91368adb1ecc2a386b30e6a48c42b64cdb81f6457a66cccdb19b208aa8a3c7bf228d549e37686eb0b3954962fc9400a8271f2489e86eb0d821c8a388c6490ce11c3e370871087d3062437087bb07d221ec40a88b31226504c94184d10e1d52b60c494aca3e7043433091f3094952ce39f873b0f3213fc8e886c72966109439e54f18f7a4a2a903c7c30f01439620f92668e1b1edc94588cb119a244c47e870d0f1619ca80bc381201d13063e286552422040ca7890f9240e016c2608655108a1f1433d8629202e4394a89c2430efe0802a78c123240f13040818243025219543e292f10cf5130632a87c50cf61954121862f0c5243e4210920702062114a78859d088204a406880d726360094260901ea9e3195487c863302062114314841f004211b480f859b0046131a27dc7c50cf501ee37784fa80f301ec0008078a9c317dc237549f8b9a1eaaa49c58b0819517ea70945ea91b1234a43c5af081952162db840ca8bf2cd45c786b317454e662ed8b32a53f095c16251f397fa0b1247dc589081908f611e86d88563176c32588fb253d05c632791f302e20ac27fcc6b30a7612b47fc52efa5de0ac29c8c03304ca4df682a8168a6ef16b49c88638a5e71a3c26152a58b2a544a8f2c5890b2218e247dc8fb0ce546b602d8084a32b011420451758bea18e28b2c79b0f1e19ea783c7b71e0d451e12091e4a2573e2c8f98171913a214a0a8c15119fd05ae0b8800502d52b3e2a48533159d4446015937c857f17f415f4a4f8dea293a82ec02d11053f3e2d493769e931beca464db58ba2524a554c1912549117e3a3845e920f00a448346c584a64e620c1c1870305157e3628db52ae62aa41e1855f0f4200ec043805920ba372a796c6610caa0b426f6c1970a0136d655486c51b6927c62e589f09a971dec1a04aa98abe1e4c8958aa90d8a55dc03e83c30f361e8486991111e5a2454a7c83bd2b6e352c32b95a72a3e3d226a5d0d30f361e4c1688ded1a961b347a4c3c70f0214c46e095bc9e5b1b148958f8e9e4b0a9c7444d258476451a554c6770d8a55dc3bd8aa92222157c6cf807f00fa1b141e183c7083a465409081271bda349410d847f015e46b4aab83409a971e8448a94f906ca0bbc5f74d2588e21b141e1830702221e841b489151d5e37a47908c6380624bca5e0cde71e3e0a847564aa98d8a0f0c8ca8607078e190c3d08503291a24547e746c58f421b14554959c9777005400d80869553157c554944f290245946318d4b0ca61954a2487a10a0200ec043819500363c92362d1110d892e9675f82a31e591b166a5865722ca549c6318531065e2aa42af9133059a19541b68d250d892aa66a5912b22ca318c29886572a4e0cbc2af9133059a19541b687a122225674362c6c503020ef46e09175185a2aa45dd8ba517821ee41eb8f48a2eb30b45e251658cee352a692c3c31a493c9601d8409223a155c2c694849c233bbc8b28e0305423b4a241c48322e9352e2af8d4b18c614c4197836d078e0f0c0918ded1e4a38422fdc5fb08cd348e7748d231c35513e00b801d010d352e1e383c31a954cbe02d941e9a9755043038d4aa50b3b346fe8f392b063f7a8dccacb0a7231228d6c03729e145e62d7911ca2670164adc512b888a157a063c1d902de003406351118246157a6e5c9151f1d37066e08dca8d8b1b141ca50619fae3eac21d8d868abf0f1c13a855f20c20b34aa78677222244ac29883bd2aee2454899512b8f361e4c3c095a52b4d44463cd87a12aee19dc3c983bd149e0da483c86cd0f0214c489591051525418613a855f059a19dc32b836d18c60cbca938531077a0f1c1989061220a2bec7779111162628d45a5815d051638fa8b2ceef1e7d1b163d086c4a2674184895d111220a28d45a5958b16cd41866168a92a0b3172c1404f518f7a45943384f49836a03ec82c4e7b96b22dd41c08a369c230db43218fce9a7b49cc28142bf8b960afa13ad0d304e9345675882a31e4509d61e182750f361e4c69e86c90f0214c468a95a29a7b0f0c69e86431a2a2bf457d8b091cf62c2a68ac3c31bda157c7778d15078637b47084e7b8f7e176c12091789a2b345413a838d1cf6318c298836d0abe37b4792cc711ddf3bbc15191ac9ddf3d446df4e7b878639ea748c5a5087601348464e7b8abe0b440808129045a) (ReplayFast.packedGroup 6 0x6dc2a092029a730de469c48b1a48a22c488f47d58faa01da922c4ad2669410e8218f86a2071ecc881915b2489519611d946483bf14e40ef48c58f7250423eec5a30fba2312158c7b7056147be11f91eead530a846f450a3847e456211ec7b3047a428c94556a78c963c1a209c64f08254ea632793a88eb71d6c46456a584421eaab51c2a71bd15a863788364ad3f0d14add88592056557ab45d68b29e1025e099939080a3025c02851e1849a00c404a91e0ad3b09342d485eb2502099ab4dc02d0b52420413151718f6645c29b2c53726c9557e2e3955ead330f9416c524f847e0462902c23f249e15ca8b3c54f046a1ecc8b392050ae15a5e280851f09f95a561ab8284903f207c9ee5693836e056cb3d56918c2a4a8ab47c0bd24a95a36324957aad1723343209200ad130a2c8de56878caa12828ded201237a3e2ab42c2eb2c4d05fe88b908f028a05fab41c38b0de20f841b38365044a064cadb87aa83bf06d411a87b92822232c46388c9122621b4856909f03be0c2c189926ea97f13fcaed4773871252fa290c7ab0a4202e23b4c7730ed21eaab40c6cb0e4d59fe54b9497170559f61758396acf708d429c9122acf314d42a6854515c559de2a7823522b959d62478454ace7152c2a28b90a65f1954997567192fe15144bd566f86f60dc459d5367884a4d9ca62566d8be617d43d5566b8a8e2e0ab34c37f164959963599664accf1a3c36b56658a8e1d8a1d7c35b075d598e5c68a43281a2a82b30c7c30e51597eb158a42acbb1ecc2a795209d3f129474f534b8b164d2ab2dc14920b5596634784c8acaf1e843c98728acab1b04363859ca68320cc2c09340aca73b7c3858ee2a8b7516c80156418f965902b15cb9f06fe2cca5efc37117bd586e37786fb072556b62e686ef086d531637784f8a6ab12149aa40c9812a03229dac10301fa11aa25fc425032212fa86cc68505cd12fe27c84bf0b393dde32a954a818b102406284069ecf040caf84f65847e531244dc6e10312192407984971136138a7aec685061a586a752cafd13b201c45154e438df6390a74fd62b227112d60568603053502e6abb84c8816f02dc05c8e4508e2465205cc0b907f202dc23b847908e210e47b78e451ec645048a7859f0b1a16dc7ba8f71276a3a842df8f6b049a0a9c3418f6d088a3594a1f95ad106623543eb84b491170a9cb0740b988e202dc05c8f5b087e3db205cd1951c8902de23b847908e202dc00a801f081e162c05c84ab2cad101618d90d881733db423880b7002a103c2d984090256594c87e814d087e3a847b8860b1eb63a7c15394a5017e101205bd6552ca601a423890fd029a11dc23c860701623a9444580b7080e57f420480b91ed502de23c84772ca659547b6888b08e243f401780b69eb316cc36b4ea5acaa594c23b847911163db474fd65308e243f40178e9f080e02de7b8843f1d423dac7ad824d054e50fc1fe8133009a529441880b70fa13a7e2d98f7509a23daa445c47121fa131c74f84e711163dbc8338f669d3f3d948338f769117222c21d8f5d20ce3d62445c5a1098e136c44590672cb23a92445c5a11d3e222c7ac56599eba222e44592cca6c34d8441c5655aca611c487e85970b1a103c20380132ca9595e7b78f6328663daab2ac47708e23dc47508f631eda0a9ca1f846b087e20c42478f5b0fa60d32b29cd6508e258ec7b6545f860e517aab0d56120d109c606f82711c21569614b81072b4959462c585970dad593e09584c8ac9b054491851f58ad247d2b25c6950609480e0619202a5c71a0c09992e2ab830ae414153c3874a0c12102c5ad2785047601b95c0822f045c102811c915715c426c88ab119159263da81b70a86480ab23c6f506d20dac17783968a2b15cc902851481ff107c07f56458b12164c36b418581620612a97c297014a54bab21c3871e9159061c586f10e5147be3de91ef29e15346a688b36ac7f2ca41bf8b80ac7b1a6c939563b888a486ab1cd0690a0956ee09b95baa76304dc9d895baac6f16941305635826e4ecab19c7a122660da2b18c5f708d90fa611c83e8983f29b460f837117ed52a6a54822aac5f16642c7863e945328a457d562d9fc23efc23b8dfca53f096494f562ba0b6406ab14d2371b6a3d22a53c3e1031e529cb13c6f106cd0bb61768362808f011c2db840aac4b1ed43d78382ac470d145904f319e624c4ab10c5a921023f3ab0fc5c10bbd28a61f28a28ac3b17b4312561b8b820d142f088e1204a215c13b800b05c958663fc92dcac2f094404987d0a90b011ca42457f849e15faaeac0192ba94ade2d592b68ec71ecc3b1561582661344b09c68309714bee2d792faac23120402080e0ac1f1694a1f91e91f0d4e1e9c38262954f2a9c521560d8f9a19ea94cc54f2531447e29d911e89eb1bbc27a48b1917622c2a87d50f0355582e1f1865f0f55582619f817a838f072c0e35607ac0e19ea492c9250eb9581e3e487c50d9d57de2848503083e57dab02c43f2bf957ee25095fb108957deafb84a68c6f16b431b56038d1a1a3ca144925924a220436c56018b665022affc32920d157f62d9840683d707ac0bc55e38b5a578aaf2d5e5081d071e0e38024abf7087424e852eabf3090c85d55f7844613f2afac21d0a5d57ce3a187470b3957c632a8844aa071f14a8155ef8206129aaf6c0450819))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff66dd8def06223782358c31b1c811a9e39f94988c333a1c1528ea88c1f0a94776424ba87e20c441990250fae4c4c1a1824a8b870624646457f816e574c7e7444d84b6095412c8f1b1d120c447934271836e50e20a9d5cb04e20c1c0a9859b0f924d1c86d4271860e166c2c786d482a725ac0a9424ba5a217820b2c1870312178a0a9c18502ca03c412589971292163c0108259002e054c226895312b2255c3e09105239a5adcb68895b12c618cc1de8270889b08fc0c2844d0afe02f48ef8641119a21f48639259136a26943a089b0889b14e422691051321078685681e082a700844cb801701be0594125825504b208fc0a9895312ae5adc1dc895f12c63bbc9384153847e06140a9857f017a477c3fe8641215a233486385c3134e26b48de83c313365b4c4d481e28b875adc1dc89c28aff263cb5b899482a708fc0c280f107b606dc29c844d131e264c49a83b9076a193c4cc898d218e1ecc93887332a3a4a6c46395612cf617ac46d86b102a5113611f8185017a207c8ef41658496265c0c283db126e250c499893f046a03ec32796b7128e06dc29c893b10a60ee41da894b127a431c3d992710e66547494d88c72ac259ec30c860f11b6054e3538e7d089a05940a985c30afd214e88289408497265c4a2895512fa0e643a783d1060e061412588530516254c49a864c90a706147c589ab10a525164cb8185126e250c49d8235036a0a2c7c58853109e233c43791cb0f0625142b94955830a03c44cb8955133a268c4ae89af13261f04b8049a3934655e44c849a3830a0a2c8de8f8b017a21348bf8958933b06141e1897d12c65a244cc4955932e0e640c2897d133a25544cd898d017a46f24cec3990792259c0c2825b04aa09644de4997830a096c12a825912c20edc1e283c1132e26644d689bd1345265e4b083b7132e0f041db8971030a096c12a82591366264c4ce89bd85165bfa4d9c1851356214c7c5828b12cd26ae3d988cf2515265e0c28943127624fc3d9873505163e2c429884f119e21bc8e582030ae92586abc8974929325244b08185137a3da44e287b32dae26cc1db83c1132e26ac4d0873505163e2c42789092de22702b6bc9bd1ed25b5c4e24f69830a0f141df89b31356265c92c828b1ed125264a489bd2e0a2714b8396d913655c1e0c283b9132e26acb44c0bd2d115c1692a80bd132d455e2ac81c322ad5c0e9d38720a83b018ca0e518b8f7a462ab80c0bd254d5bfe78e96fd9d1e0c241f68f1eadf706f410051578486455a525c64914955be60858024adef08fc9194b718a6e2dc2b7acdb5094a562aab0c1b7046a1452260c0a30082120407194370b5e17dc31f84c10c75527eab0958b1e9122263d087930e45179602292be8bc72224aaf45778bca15dc2f145c98b92527a9d2d0251caa1f4415493a49353059c4d4539ba3364e6c35a4e7d84b6095412b831b1cf95bce011801702f9449e370912721795bc635985470ebd5bbe09886850d893bf60c282a904b6095c2ca82591df95bb62af92109dfb0d8ca85821b0f320eca73fcefd1cfd5bae37784ff1a6d5a9610f96a4add3140c223521d846a48728b8c23522e15aae11a96aaad071f2cb41564d997e5932443c5a5110d0bee2cd82fa85ef071417b568587125a129e1c1452785538e39f94e2adcf1694468561181465842176c18f05d94bee23f92faadcb028492451378552061489b40c7805e031ab71c235224548763d9921c86970dcc1a554dd8a6a5372a66c7b32999060e129818294470f945114785845e1e128a4c65d229148ee3dc923aa4f71ecc93d4d4f8876353a18ec37f063934b63478d2c85f71bd417d50bd845e42f24cdc18513360a2c4c656e1820621124c0c25b04ae061c0c4896f1c862602b69c5491351572eae58184ada3153c29b895ea873150c923529f830a0aa4167522f8466474a836c28b12e125ae0c282a920d909d67218502830b25ac12a8259030a48bc49c82cb02024a7c4b38975130a190c3cd824128720bd430b8eef0c2a25ec09180db131609d41e45439ad6e50e44c189510a724412917c2c712710616b70896b2da225f44ba80f3059226143de8649030a0f144b3811104aa008412c801701be2544777922e830b26144b3897d0b1e166431c898b2da618540c256e192d65b8433283e502220b62b70d6e101e626143e0825504b2259c88292a7239a02c44bd8e110c66262c2a3897eadc35b444be56df9fce3b3c1518f3aa4231f1490856dd88e611e46fc56db9d423ab41858e28adb344142a489c0928b15244a256d7a20a151c4e0543984b60964a1c56d58abe0f22b69c25504b238444b356d1821a198494f48b18dd222c2b67c7b10c2a1d72b48c7b12d215ade0e696b6ad9b196c16256adad5a1c9c378838ea2d30a2c32591690cd90bde17b83b2ad9734ac06b81bcad9309dc2c182e2ad8f139c69f56c58f9244c2b61c2b305a15b0638987190f555afe2e085a50bc15af63d087930e415aee37685d2810b00ec04256b99fb61a247ba56b784b609643a583b2ad6b14bc294873f0ac9525e54d8b5f292e2e42b59ceaf1f3a5ac61518f20ad5f228467656ad8f921c82aa8d5511ae149163749244ad571524a7f55758ef218faa87d58f0a021c9a689c7c32ae934166898d04a7531bc41b4520382ba543a69cc3db27511b8e3718d38a23f) (ReplayFast.packedGroup 6 0x265607c9262932703e4934414381f2050a4c8c0f92441015607c8054858703e4161495d81f22f5a4adc0f92069255e07c90c091c703e484e480b81f241423f6c0f920951f9607c904c8f5703e43d5422b81f208aa3d3c0f9283a10ca3d1c0f904ae1d943b7862d220d1e562d188e30d751b96936895c8c0703e45fe84b50c0602b412c804109024294a1b9453205a4ed494981cd0486412493346938b261a4c8d3836a8b8f1a443f244b189621b9427140f999ea4e8407c4569806a048c87180e2883300c496d41518b8e235207cc0f9196632140168cf502a233fc66190f5083210e437f93288acf20cc3eb936e85cf1a24173451187da0e52114c02d26510866016929681f303e410c8569045231f42818ca10a223434643802b19fe168c9ea90391502339426890bf1a1108a607c82190f2a1e8c39140f98432335c1148c851d8e33c407c93c8845310e4a4240f9826606944ab802b02a203e467c856700ee1fb4405816903a243b210cd1511b421e9c1148795043219ec09489be84431bfc81d415182a20c1c8d0815104420c1c3d382290f2a086433d89bf04d2526c0944151860e03e467c914b193e0544683831b1965054607c8cf90efa054418385b30dae1a446654225a6964fd2110c95b0f461e5439189910ad208a411282190442140c66c495b93220544664830701f233e43be899482a3265c0a88991061e264c6564151932e053416d8307044a1e8c4c9895b02a209cc1b593e6932f327c07c8cf903fa4cfa4c8c99113270c1c1374991932203e467c89930efa0c1c64f8315061632a44cac6911eb1264e4c98cbb063232524c9c315062e329a4c8c36d0f461e544c9872321ea26444c9c0f927be33e24c8cd0d062e32da395c3270e5512be44288a1095d25ae151961c904b0d14add4803946e0dec5ac45118452089410c82210a211e761e282d88e4b56d400696128ce316ac18895b28ad717b483d451199b2321c0d28ca081f303e43928567153614e45c540f981f2144426787252c12327a288d0c501f31444298879d0f2a1e046af80f88a231c94288899d2301144629985670a920e2e2a38aec81f303e44128cf11d92265a07cc6070e4a03e42b3856b133a46043198ce710062b7c5718ae50a1e1444324890323720ee456483d70ad62b7c32487bd0ad22b8411287a30ce247ec47b86e10dd221b45738ac3073e0e2c91448038e4a26748c080f90c66181c2b3856b0a7208d4634968d18e51c963928ce70a62088410c8991216a0802392c80319661c9429882210432264413482009007200c2a3880301f214c411082191322080406d85670a66279c29985670ad62e1c29882210432264410080b101e6264c299856716c6159c1e28b9c900703e429882210432264410080db016226744ca899d12d61c9407c8531044208644c8820101b602c42b5850f0a22268c5af83b7078a305c6358a1718660c3c1cf8871100648024d1c7c11346302c7e689fa93470c54187900f10fe21dc401886d213e268c9008a17077e281a4d1cc6b077e30c24cec567133714dc5c5499981e6192430a8804932b159c2b58c69142a31dc07983c51892264e3e092a692d7264464f472593221c94763899312d64ff4650496b84320f041e380f90a6208844c8820101b6159c4ca8537189208f44b5499587820f1cabc8c4c932714c411082191322080439283291d8e0ccc8aa83c7060e15a467f8c9f02a2330c87a86ff1326366c4854993844a1e8c1b38567195232d465684cf068a30ac29b8c28921700cc99447259322327c392899b121600ac019844519020cbc9f4490b9336341c3928999060e14c41108219132208040e880f90916111467f89951016203441b890b27d20cbc18f8993125232e4ae78c8a932b0c1c3ca85690f4605bc2818995063e1c8a4cdc4190e4926664c88997a7fe327a392c7250f2a1e8c39049958ad2159c09584c51925264e33e86830d0a43c466647258e4a0c7c19783c1060e26440e88d0d194232dc66784d3006604c40b7880710ae0e541a192768e4b0f1c4c887950f46159c3928d0d1942134c67f93d518ea14dc63c499183f232924c7c013003e05f22e1c2390b8525c631995dc92d728542a38a1892c7284c29b8a1081f3159c07c8b7b0a662df24afcc3b0a6e30f24aec95d15ba14dc56d495d8a72153c632495b92b6329c64a8311192d256e87f8cd1061e32ea4acc9590a9229424accadb0a662b624a9c5970b1a18ea07cc95301f2339c23a93011921255e025804d19812556008938092a703e4681847319cd252e20484070022162421949498d66154c3af49478f421e4c32e8659126e1c924a2c3332bfd250e3749334928319e4af0493f9c3e0a847aa493d8c5618c42ce493b8c5a18d4a934939806a487a49bc6cb0d86167249ac2cd122924ce0fa808a865b04f4196817c90a7410c966482786320694971481f855e1e248e5444d817a49420a9c153089a262a0a9c15312da061415495ea889b25340c2815312da0aa4226895107820b3a226c939046e26044b3818501e2054c4b683db017a11341da882712e111360e8874f12ea0f3cb2496b71305054e0a9836d04b6095c4a6837f06e2261cb50896e82a7207c0a98185253e0fb41db896720da113240fc021002e037c0a981850552096c12a893912ce254416780bd07da)) (q (ReplayFast.packedGroup 6 0xa8c6e94f9d9f3a5a8c75743a9a4d250741ef85c9283a0ea43d3543194722e04a678b5aa83b0a6414b85912981505e314862f0e7a45529ffc76b0bea18fa9b8d37100f1336612183bb1379324e66c8c9327fb0c5c732522ba1c248aa9f4c37913b92f667e68366902f061c40b8bd897bf0114a4340a9815251aa52cc9eb00e22dd252ac3a305fe165ca004a5394a629541bf8bde94ab295452c44f1abe614bc27887aaa6770f4c99d83cea7bf090c1e753d581520a7225fd431097e2aa29e4c24303da035c4cb8cf095b72b6c5ad8a9329ba2d8a89ec36b2c8e1e6489e9250a76b4e041e94749934a1b523a2c3b30e8a1d229d0c54915cd4e0617583cea6e7028c3024ac59c4a53dc56253558c2a49c283dd65b20d1238e1ef87ab11c641ea9a3c74507653a2674489bc81fb497474992e501fa08aa99fd5270e4149b63e2926d0f554cee18f83b2a66b1dec2d6930b938a18e252ac37314a949a63009268a5c71d2ca4a52db81164b4605083b7052d06660fa8198a54f00d4a398938a53f18d43168fcc85e3034c06d8025079e0714178529b8b32163c31c529986a20c0294bc9dd06e22722777c0191ddd49b62e484350de644f2934c3ab0531498e4d384c6a4a30ecc1e7484588ba2112918c0bd157948a68ab874c95931f2c564522381f210d2910c06104fd1dde12182008edb1db43bb521fa95e130a8e6c5a52721460631487c522ff18bc3b591559f9a1eaa75ac799074e0d9a74dc389126e1c8a712d6d5079d0c4e75a8e9b06263892883c3c30772440e449826b00264d8a87fc36906d643d618f8396a1e35af4b2b8937071d43b63e1899c9abf224c13580111abd438e32b82a9030a0f8c3e495270f5543161ba8b48a1832a945b48a471746548c5c150bf92ba0a1285cc7ab12ba3f3414250b586ae1eaa855d01b128a44e2178c2f1076542762fa907b8e8a1672836d1f50dee167255bc54f156d414629b9102941728349388a0aa09b1424ac78500a09710942e9504984765992821c5af1371273e11d89cea06b151c8ae5023acaa2222429c5a30e16214a3a4c7490b39347e7f7870b1fd5341e6838d9694cb299468f4c798286131a3bbc7770f552b9e63c854f15cd2bc62a38af0a02b17242194fff8e163ed421d8d909f4735b47c9843b1efd3e667288fa309a23e627e6c6f90dea16727b4d5f31ec3071c2964f5d8f860aa40c28715136659520ccd38501c606644d44f55a0521c9a692cd2528f53cbe11591f503313c9e38a871b0f553bbe00f81989d930c446f24ec7932a07cc0f48cd69d270ea405493749d130ea41154e878ed61dd43d5471f8e2e1c7c3d54e7da7c6162c8504c95992a08aa724c55f29f53916052810e82df3ffc0b74e41a15618fa70fc7c9126e386ea9387229bdf52ec6f34de18e16168c7ae4dd5938a1da431f4d9d813e037a6cdc6fd1389357e2c482849a1b173cb4a4d09999a18e2683c1a51ce1340e6ad81a51c7933fe1398cbf0d2a0d744e2859c99f3571c89c41ef813e07ba67ac6fb032e26a493c44c189824d52678c285037a40841154ce78f321e3c3914ce58b06177a66ccc931c51335e0cc822a99a316b4aba4ccf826655a2666d52712ad332e020848b01c533264d2859c998713bc2184cc1809617049b94cbb9352038a65ccd370e4e16b4a934cb7837a08aa65ac125023e08aa270c92d24121382659c5b32ccd32b66568dc70b423712656c5a50b52386a654c21d0446052a5edc73d0f01294e59a8bdb14a5274e1e989d30681329e64f88388a57071c2954ca5abe6149a650c31506323b8a452c8a525f9327e017880d0fee511a64bc52921a132560a0819899270c5418c8ed484bf4c2c12f479f8f3e14b2648c5ab1b3932363ac92b6897316142f384b90a1611ba645d29326751476018851d019300c4064488f8bd6223a643cecd1fc60c447b644059fc639747e98dfd1fc210147664c858d2a0c02619cc33190a37d41508f2e990b0a8c1538dd499031ecc69c45ff8bfe11ba292c5252d4931f6af9852c98eb1cfc0e74c738266076401784af100e05ba635c68319d9236684788a5903242e2392c5a70bd60fec286868311b2161c44888a50e491016099840498d3071c23080ae98cb319418a83091c893196726830f1ead30f676781d91b7d30ee2308528986736f476082a51d1530c67498dc3054a3b9256ac54f0a6e2b523a3c1c9038a0092156c64b055912a6121899288c7118c3a395f5095130ae21f96c6985344dc1624bd7856612d2412c30d10490186030805d04552e1e2d1902296fb049c1154ae59e9244220f3c80b03ce08aa571d1ff0d1e13fc36a4ae189f206440be4adf806e202a56ec655108a1294a6d4adb8dca30b256cc0a904552b263788e4895871cd494c4a8188d611a42ff852a94a316b49d396510d161a344a08638942f1bbc27f8728942b56446a44a138b52098207cc0f92839284607c921e927303e449c45c981f217224a0c0f91281281e07c96c093cf03e4ac049c581f259b2290c0f90a4102e607c80b88ed303e43b443af81f20eba4e1c0f92951270607c9222937b03e4a9749b581f2592a4d9c0f92c1526c607c94a6935f03e4ac449ad81f255ca4d5c0f9282d26a607c953a934f03e4abb49a581f248c24d1c0f92029267607c959c932f03e47b043f781f20fda34ac0f90d29) (q (ReplayFast.packedGroup 6 0xa6c33d8d1905bd350ea7b8337024a047c3d481111a321684abb87df1a8633049b7802b11c2409498983431dee38a419893e69a871f7c7414d19a9ee3d7a656c48121510b7e8698e95195a4d0c14d867b0596199408882df1f6e37d46be8ec1186600a42d2953319820064adc8f0085bf3a5465693431a56553c14d867b0ca21ea43cd82cd0596199408882df20b256e400c89972a66341469196671b8e00a471283b305d60be41e990790b3e517216fc3f926863fac16f8d05009a599c6e38e851d2e00a4ad88cc11a9e1f9c2d184db204a585c776931302564dac1a18ed9026e04cc75490191c650b7e9a182de995b3a5414d867b059619940888f8521a632b46199533003256e46b585a11a8636f46e78d711a31350e2d082a71a863eec7404d6b9be60a9c75f4cad8cca3a548698f85022242c46568e011b7e35ac68e50b1854e52a27ddc02919813e16a61957285bf54cc04683f91c063b4c7f58f11049a169401894c700a64dbc7b988e111d240943e8883b2abe0b7c4414e9585960a6c74a867a9bbb0a8c1538ddc9d2b048409387a92bfd1b1639192bd0e510ebeb38910485370b3416586650f221e3c3cb87c50f920a6c09186c51d2a0ebc7c291511d813e166be8fb72686049408f8111005a16946608f0104ae3c8c65a80411d1233621d7ce951f0a39f41d790d31d810ebe6be8fb72686049408f8111005a16946608f0100820ebc66c8cb524420d6c81083b32b950ebe9f192d50b220eba74ac1111b1e434c9a18a6b9fd63b4c3efc5a51ad51b1614d81230f921e5c3c882cd059619943ef90d314d61b1266cc11103da51b41e982f1060e012484647df8cca0b2c16687910f2e1f143e4829b024629ac3ef8cd921a63a547c1c11127c23e0c7af8e290b4200aca2e4f83854616a46b58f3c9ebf3cf41518ed09ea7086c99d80d101ae571a791c3550729336653587df024a047c0888cd91d2a434c77bced11d5a16842df9371034a38a4755c1f90fda2ee274ad0d32aed39f64ba898729f20ddc4b74df783da0e941e74de3aada56ba66cc2a30b5233640268d6b1e4656248468f531b8b0c1c3694cd984ba55da535c7df024a047c66c8a6a9a170a246854d6b805a517266cc0a104b2049408f80412b8e3a22535d3e30b2239f496a80a102220ebc0208cd9122a29ac77b8eab1f0635ac2d48d71805a3302535ce7d14d63ab2685cb6d162a2d648588b76875f0a041d7950a94d74f8c2c892d5014204440208cd914d6342c01695ea9a1724546b64a6b9b1a01345354cd984b2542c1d791ba94d709647c98e892b26408453547df88720104869833729264f8a19bc3370d8b3cac1518eb8866f0cdc15195e12aed0cdeabb843b1e790a6e3e487c50f1e0b34165866502220a6c869964b1a161b143ef8d2318663414b338dc7005251742cf85a31dda0ccc19b943a8fbf553c3cb81110fbe3edc7608d7d0b4a4f949ef83951ebe0d0c1cb885f060e3eeca9d908c8fbf3b4c08887de90bb3a447f547df9b1e599c7f546c59a16592c86982cb059a1f143e4829b0cca04443628c331a0a1f7c42e8cad1b8a51748098331072d21760888e948fbf16a415395d28d8b553c3cb829b022212d46b88de31b7a3afc6a18eb70b4200a41fd85eb012a4f7c74e825319823a041ca8343072e217c183833119b23b0c71383cf0d0a510c098839910ba1b143ef85b900920a0a6f1c79702220a9c68c93df005a378c1ca8343072e217c1838df72b2654ee00593b29ae3553c14d8d7107f21e5c76885a10b7e12d476285eb27be3a841cb885f060e0cc466c8ed51c520f3c1cc96eea953351cafa8ed09ae30a9c0888397060e347402695929a17592caa790d305960b343c887970f8a1f2414d8665022252a46858d23186634146b883672cce371c014945d0b3e168ca018eec9ae3434ca9d4d0b8222434c6b8954f1a1535c67c28eb31ae23e94b33c5a527ca5172a54d64b2a9e434c16582cd0f221e5c3e287c90536199408894a918663414a9d83671d2a32b4ae98dc528ba009c809813d064e05f274ac2a7054a00a4af58e94aa771f24a9d5251864e4942ae9c2a3005a574aa54d54f21a652a4685cd0b27bf0e8c9ef89bcacb70154043564b85961e5c09381212bfd582e3e48791059a25e4a9d959da7a25672b04c747079d57fe86995ff1d123842affc03b21a6015c0438445297557d601495eb8b425172858cf8b21620faaae9d45d1bb90a6e14d95d321a63b4aae9d5d32ae7434cab98d472bc310ec76855d3a1a6574a14dc25d1c220a6c9a194c384ba0a9cab994c31a39574e708829b8872520414d858b2239209e0158826ab9703441e74005800a0ba2ae3d0210729036606c8024ab670f4c1e7831f25c55676a409591a04243faac4c3172b25560675682a31e3d55de6ac82a31a8d35566a182a31aa955d61ba896eaae73ae4ab4c2a71be154ee166952f926a0e546dd5523985a2fdaa6ec6851da950e653294391a0d530651e8a35225a287aa5dcecd1fc20a9c6fe54a99d5a379c1538f94a94f55e45ac54999b8a0a9474a5495852e3bbc4de546baaf22da2a34d57916b5330e07c8cc30455511e50f946915250df61be8a2ea8730a9c50a437d946a0df45224f25966a2c94a678a2e9bb32cdc523837f1745374e140827f0b124cca6ddcdd91b760a947924dbb9b76) (ReplayFast.packedGroup 6 0x162400292ad0cf225749ff825700b209fc0908123024e19dc16680fd00761b423efc005135211fc00289a90c6218ac0908123024e19e433b82cd059601a407e803b15aa1f7c7e695908f531ea44ba4adb8076571256ac005135218c495d8935059a2b161ca8f8e94d73c84b548eae936f18c433c8677039224f437988e283931bdc2e940fd800a18c431586330026006400f802103924b94054926901fa1eac7e68f2f1dde1bdc49e49a9800a079c03f9318930325d44a694cf130d20f62ce86f720951fae7a2956b1c191f7e4ba84cb0f5325344c091c68da30f8405180252042071411544cb92ea25341c0898685e343841a041c5837a07141e741c9815e06f40e483ce83cf00140e6c5af25f1028e1f086790cee18a48bf4063acfe2d6a01fc3df0455001614d81e700c61f24002803f25da4544391400583ce0b2c03187c90cf653dc329865121b60bc4092811f01620a6c0028db5059a028c02087a90da207b4a368ac51c4a1fac1e98489039a10e426592a5126e1c8c5dc836d288e525c0ae85491ced028e0f382cb00c61f2433d94f70ca6194486d82f1053600146da82cd01461ea436881ed0fd51b4609287a70da210fc3ef83ca8fd70b3400282cb1b6a0a6c0f382f100c61f2486d867b0ca2194ca7b87a91c4a0f4c368821b039a5a143ef843f225e2d645bb8ad518591f7e39083332cad1ea6020879b0f52036c0ff9029240d1ea62af80410f363894368821b28da0e94244836b240e4f9c2d98ca30e511b463cd8125196a03e43d383b3086e10fc12d819721e1132e50f8a47146a592452040a383ce0b2c03187c90cf653dc329879b21b60bc4092829b000a0b3421c90150f4e010400d81ed28da10345dc84890b66481c051872306da525a039c02d00e50fde0fc925107a50bc63cb87a90cf5028e05182a31c523b542698ece814738ec7a084d31e75018e16680a3072e0e541b683f703ce0a6c16580051b6a567c87f821b00c63ddc33d878f0f8a3d4c99d89751316036c616854b12f503662e0883d2625028e86980a308720fdc0f38123059600146da82cd0cca044406c84cb122a3d2436887df0a063b841788f168fbf10fc80146d18a06365a265d5511d6639fc7d282f1805a169466040d983ce0b2c0028db505360b3406c8e7d122a3d241b48de300c6186c7bb867b0f8a2da45d18381148d03660f38123059600146da80a308720fdc33281112aa234542d08e7f198200b421f8eae8147434c00280a300c60a6c1658db5059a036487f839481b3028c00e801900220a6c16580051b6a46ec49a8f9507ee028c00e82cb000a36d4008829b003246ec49a958081470fdc0f38125023e001416680d904aa09a4850803f0b124354219843521b63d9c3cb87c5014642cc17880e681b30a6c16580051b6a0b3406c839521fe0b3406c839507ee079c00281971eee10d433d85950f1e1f147a940d983ce036486d8f670f2e132c65a8481286e446482944cb83ce0b2c0028db501b2436c7b380a30f8a0fdc14d82cd0da210d428385951fc2132c48a91bb1bc655b406b861b21811b461fb82cb000a36d47a484ef126a5aca265d6b11d5d03660f38123059600146da83f7024a047c16692a5283e10c433d8f490f2e1f1449a8f8f09de330c4d496cb1bee0f3c97181c501b22b6a1fbc1e7024a047c165800525d60fdc0318e8887ef0b2c0f392eb04b202849f18591023e485c002843707ee049474443f78082065219bd0d31c210cbe19993e685c70cbc1cb42df8b4a566a14dc791136d079e8698e110536553c0f386550ca21e4c3d0800505960964a998019283e552c16f84ff0e4216cc9b342df85360b2c0f38655000a54cc00c941f2a3e553c3d08db5059a0b7c1ca8935087e3e7214dc1e7000a110499741e78cf61e443e481e72a9e0a6c16580051b6a0b3487f952e8537079caa7867b0f921f143cb8791059600146da82cd05c60b2c16680050cf61e443e287c90536079c25a8f671a1610fcaa78db506d224d47ce42e3a7be56aa0f3c29b0cf600140f384410076582a0f3c0050882079a14dc29b1c22553c21c867b0f921e5c3c78791059600146da82cd096a3d9ca0e82df126a0e541fb8f9c85bf0da4b3e836a853710e4002805b0076021a0f3c005059612d47b394490b22520a002c0051f66434c16f8123000a4d0c332811114d6363a002d0d3053619ec16582df29ee049408f81230ca61ea43cd90f9059a199419b84cb1aaa2e942d087df04ae4164adc834303260044024801900c21b4474582510bda4f24a368e2507320e940e68e9d28423adc1fd809b09123af43f582e310ae00140f342e388e223ac30e85470a9e35120f3c3a51d3a0e64092811f10ae1f441718131060e079c71347eb8cfa1a1488d85b31d851b4612b85a102220a8c016807519b24f24a3687eb0e9e50dc23888ef0da23ca23efc29b0cf60b2c16f94f709962e942d081231aaa0cdc092811f0f52199408887df1d0233040158eab1c4d1f7e2d082a3005a330477844cb85be048c14d867b059653dc19b8125023e194c32887a90f4243e416686651a86095c82c95b90326004400c801b00c23464abb8cad279251b47128471074a0734a8581110fbe16fc1fc8e8f1d42132c08887df1d1a1684475861d0e9e3e0a265c7d319324b3433e868909b6132c7654d198596)))) (q (q (ReplayFast.packedGroup 6 0x43ec368481180c6079c1d787c905960e2c1ec85010e2e001433b836d0c6218cc1c48811079e55041ef909915aa238c38f83ad10ce21a44db84112af2525c52b80fb959e2d745b4864f01f65472434c27f2442004400c812529c25232433c42b21f1204619886d1890e1dda1ecc0050c6218ac31986d10f924cfcaed8595003a25e421a95428717018c0f383af06da1f2416580050c6218ac31986070cee262ca93838b07a60f2c1c792d727f64264471899d0dee260c2c9896f06d652fc2618273090e1ddc0a683d910ce21a411d881103560624628966517f520464088815109a232ca5a8c4519b62f8a434ca7314e229e47fc8a5c90cf311c51e8c4d26ca31221ecc3d910ce08e41f3887b10fe205446781ab0312450ca178c7a90cf09041f3887f119e30b4a5a853315090f661ec823907ce21ec43b8815109a454c55843d994fe44121c5c00503ce18cc031898b0cee1f2416586310c560ccc99f838b25ca49a438f438b80c60ccca5f83890662001433b836d075e1f240f382cb0c6218ac3199527267e121c3bb83cf2b6655041ef88e30e3e1cb423f843f1ece5aec139838b0dd2299c52b83d910ca061c4338c41189e2b3407d920290cf4a244348867116e21449228cdb188521965398a7114f2459c51246e9aa8230845658c47187e28f46268be11892061c37481b719010e2e1f3887f119e30b43e08865285e44541c5486590ee213443d886515624a246138cdb17b92ac65f28cdb18cd1dde06d8d2b0eed0ebe00281e70c6218ac03187c9075e2ac4a2795270d892a0e2d28a829563018c0f383af000a18cc315844515612bae16580050c6218ac12c92e524d2549c4a04ae99316294470d4ab1931632e21d7c1e7000a18c495d83ae94cf299c61294f51581295e5f18ab129ea295a56ac3bb21321582541d345110529fe53f8537150526a60c391c6931725d44bf914313150ebe00281e700c600eca43848708fe0db4318862b0c661b443e494bf0e424cfc3cc86eb295e0eba4c1c33314a11b4619992b314a10ebe4ba898b130614dc61641e7875e00140f385af0c7e17dc7b380630f9226a433b93ff042e1eac3778d2b0b5e18fc2fb93ff26f64674207801529b215743bb80fd220a1b42569d32b2b59071605581c500492b169e18c9494ef1fb40bc495980aa335a0f3c1e7075f4c0400241e7800a1dac317862900c61f240f38677042e1eac4b0952683cf0014031876b03ce0f1c4ac80050c5e18a43bd80630f920e3c70d83af12e925661f086f11281079e002862f00c618a43bd87c903ce2564222933e92b325ec4ba89510a9a441249ac5490a8e2a923b0d67912b11b465ad8b5d251a2d8a1a9cf3b05423b3a07ec0fd152e151454d40fd8a9254c2031c0fd00c60d4c36882cd072e0cc41b680050c6218ac31983e10c0e122c23f84870cee553c6958f670eee0b2c33c9541079e206449a8fcd0f5643fc3968273158a2b4c53b87b90ec22b3c8dc47618ec2248c467892c94ef312c53b94f515a12b4e30383e723a61ed443c89090eba14dc56986a9292d2b4e9d08aea958b55045628ad3189a315c91d8a78958b0f9c43b884d185a265c6368cdb17cd265e299853915d124d636880050c6624d24c0d229079d24d612b8259072e0cc4aa78d2b12ea43fc4c58799220a14dc99d915713051b4600286310c5618cc1f082cd126a3f3437b86d117b225044b7c3a721a20f3c1e5832722ad24d612b825b1dfa0d8c1e780db2a9d1b462ce86f70da22f6237bd56d2a9d1b46527855185f20f2a278cba3148e2da45c88b9707020fa21a9c063059a1bdc03183e1000a16bc9ff80fd0aa2250437d82cb06a636d4b744353800a16bc31f85f71ece410cb1783e127fe250437d86f9059a24d421b86d106a613c249ac00507c216bc9ff89410df65ba22a8c0050b5e4ffc03183e101fa102c00882cd12821be437d8507086a550c2a844f187c20014008819309e11b46002931f2c5e0b2c6da8f49126a25bc21b81031ece260412195f901a2035c368498187a60f3c17592e306c64c6caa7496f87c200440c98ba506c6265c9da4935a21a497400c84368def00144c080a28aa32d6451b94cf16e913c65d289972279018e00280630c6618c433b867901fa122c10b85510fbe34acaa782cd072a0b2c49a866502222b5421f8503135a25bc49e81c90dee09fc4ae84fd0036265c27884c892df25344b7898b130e1b8c4bf47df934a1b3a2a8c2cd126a142456244f18e960f3a031c2cd01fa0e5400287df0cf219dc49a86650222328c21c8063197e4b5c6418cab19ba012c183959680c716bc9ff87ab09e24c0498f937b0dfa16bc1ca81111a561b3c65684e9233a1ddc860949700c615447cc4cad872a2b52278d31f26f616bc9ff87ab0dfa18fc2fb962f26021eac69584f109d2558a278c44709e21572651d1a500091f7e1668981000a1dac07e8395059619dc3bd89350cca04443ef8439194632fc6418cab19ba338401685ab1981328e07e80050ed60e5416586770f8a1f7c31786290ef624d43328111128241b42818ad4974b51b46954ad58872111c6b78f9f1f363abc80d85a3005a330477d47df872a001431787c5126a3e3c28392f10816374caa78217002218bc314926d135a07242ce40fd800a19e416587df255a469c2c4895d27fe11fc16587df234e) (ReplayFast.packedGroup 6 0x8aa670ce9f1b6933761f08a85247d336e59a8b2106f228ba542c1411509336682d844324e5335e32985d28f2f1e943cb87288e431bc43904cc394620dbc51a4cb7964e0dfc51b4cad8b5a27143b28638995709ecb5d4ca58b4a47ac1314ca3a866165c8334145aa921a4401fc145028200fc17f4c9d966a4e645934b4786e22d1a64acb0b28ea28aa641c7c30e4532063a087c70f5517fe2ff9421133931eea3b8a2a853f5afc2d2829e98ef594431b437d86fa31ce63983812a1931ceb348b6698db43b41c74c6782f6503262bc767187d31464ce90be989f51fc1c74c4d8c0217f47934c4b8f86386a624c3e122a929b65368b6888b71bc459c443788b610da623d2672059310e9c08340988320641e74c3f8f321e3c390469d8f421e6c34e940898771694001434b82a602041a5859c88d31f0c2344c278b1a18e2612ca89161a487457c4c218f36129a411c22f02ba154c4114bfba1a225725f3cfcd155d2f961b286f50d9d2f8e00a90f697c34a7c5eec55f1d0d2f6611196470d311e8e31a87a28c074cf4301482789a2209a5e9c5392ac101461fc8050976b546c5da42cb8bee0b2a5e8c0051c9125ae2d4896a979f0104a5044638cb2118a49ec69119d5072e0e58c3a8d332f3c49e43ad8d320eb25e7c00502a52f1e28c847d0b1611b400f8bc58b1a13225dfc62f0c5200140a9859c92bb09cc4ae4bbd800a0b3a5d2c3fb23c12e761539620967353e493c490b8b82242a589cc9325412bb65c8917115352bae9e1834082971a440a54ae9965228e41b88b3e95ab06d49234ad3a7563274add4acf8f721ecc62b4acd86ce53e48104acb8b2200641414ab1971e2d7c1c08a3c9007200c5934aafa9f246ea542c145045529ce9dd8a3c933f267c3fc907486ef2d2c59c837716a929b68628a4694cf269c6524997847629b23adc7b30eb615ca4c5c6ef2cc126066c581a51cbd244e83687aa82971a3c0a547bb86820ef41824469aa4e4cfc3b287aa815702ac234470f80c20a0a356c0d101ae0092254c3d309520f2a349c3d3079650ec1a889928b871a6c34984c887cf090c090807d00fe32da0bac17302ea00921a5c0592d750b3612180db02510b2e2d7847f0c7e102c39f80132c6106aeabc8bbe82bf148c28d948c80c70ca46f69626800b00140318af5059a2bec4cb8665022228ac11c837b07ce21ec43b884d059606ac58587bb0696057c4c041ab800a0b3457d806315ea28ac1bd823907ce21dc42682cb132e06ac0c0818727522bda0d5caf506f608e41f3887b102a299c0d542cb800a0b2c4c58af282bf1eec1bd823907ce21ec48988b31a2e170c93794ad0e1e45ac0af86ad28b9299e0b18b02931709cc6da8cdb21f22c024c0cb051e922bda031c06313020b340028b0d2b46151c5814981800a259c3e28a668dc73f342e9406393025bb4031800516162bdc5158b0d0dc62c0a1f4cafb161628ac58283e916052606166800515fe568c2a5854d161a0f1c5444811837a5822368cf9b1d5e37a477d85a5278e0f662e09336842f2bec515837515ed018e0028967132e1f2453f867b14e6181c166821707c2267437889c500c6339c346931f0d3e0cfc4c083bb213255045578763220a2f1a10bc00512ce265c3e48a7f0cf629cc30382cd10222a1455886ef2b1e1b2c19f86c3131618ac95d8217079e55041ef909912821cb458186d107b12ac64cb800512ce1f2453f867b14e620442808a858f9200144b38a7f0cf61c9c65c862b2bf929cea0986ed1a2520464cb8a730f9200144b38a7f0cf6181c16682cb131618ac31895271c36387c34f833f0d862a1410b83cf2a820f7c84c89410e5a20445e38bc3159e1d8a10bc3bb01b6260410b87aa9317262c57d967322092a1695584430ba529fe328865314f324dc4444a738f9200144b387272cae34dcb4086c30cf61bb4af1893d1ece2b4caf24a7184e60a044aeccbf12b9299e2af80a30cf52976a378bbc94af07b465a4a4d8b92488a4dbc3fb2d39265e1b68005059a35824c5cbd1177e450c5e747878a6230b45e28a4d178e1e1c5e1498388fe4e8a4bcd4df17a525be0558024800b434c00242f385e60be41c749618876351a434cb770a9e2a52433c425084e3da2432c1c70a511e7e10f879e8ee7133c63946f78da21ba693e8a9a8da314cc2a38b9c87b344141ec43b1843602bc81043afa752140a1d6c3b1028a0c121c5c62f0c5219e4a938e1b0eca25021b5c5ad0d9d079e1f09021004a08ac0a2836a81f716b43ef40638de2271474d4005859a25841c580630f9200140f386310c56386c34f8cb92a4e1ba457583af059618cc28086d107a60f3caa083290d861dcc70f83df25c6446c43389410ac21cb41d688690ba610444088b5f01f62c4a374c00503ce18cc4c5800500c6079c319862b07160ebcb758aeb0f920b2c31895271c361a7c36883d3079e0ca470f83df25c62504396896f0dee1ba4408d10524b2473c40846e990ca1ba237bc6f72d092196432923916d125be21090f89023181c3e0875d132e31dc2a48aec8da31f2400286310c56386ca93863301b6085c33b894115d2269419f83bb13010e2e0f380050c66262c1c543d9a2ba2da21c5c06303ce0ebc3e482cb07160f6438b80050cee18c4319850110220f4c1e5838f2132238c4ce86f70b2625bc1b58db509fa)) (q (ReplayFast.packedGroup 6 0x2f6462b8c4f196f276c5178c7b80e23622627cc5702a62f646138a59148a0dcc5188c4f187e028c6ec4c4f948a290c2ed8c4e98af2f64303837d000a0b1c62b8a2f193a2ccc587864b28a9315e6138c4f000a181c1be82c7189a29142ed8a42989f401418b83191dbe36147374c4d86fe069cb158b1f1687192cabd495b8e4e32545a1837d12b62cd44ed8b27145e1ee403891c11b2636646cb82a5054e1d646ad8d49220e37624adc727192a2d0c1be8c2714b227245228f65119242b44ad8c3f1bb242141e2873f143e290405e93dc987f1aac7f1495b8e4e32545a18c2714b2256c51b4a5986fe2962613cd99062e0c646a491ed1a692d0e3938b4317b332dc5ba4b438e4e00141be895b166a28bc59982c704765a9c587495b86fa0f744ad8dd9245a442c1e287c70f561cfc4b78a451486287c52085db0a723ff24b7c37f2c562a8c5cd87bd2d25256e4ab8a4514861854a2d4957ac561854a9691ed1a0d170e3e585c2926f28dc1b88b3c8f530dc40388b4916861ecc0c48d248f0f148c3e5899d15ea1c6e515837115ed1b0e361837124fd1b0e5a28615169117ee08094da8b871f2416c455b950a0c0a291cc7b15e91466a48944c89eb50242504467a936015a1f3c1970b86336216bd26705ad015e02b82d187c60b3e6aa82ce82bf1bc41f340ab97fa129202bc0ab0112049c5dd9481289e00ec88e80250b16015402b839527a2022400282d10242513cace80a923b9015e0558089024e5204a278bbb0076009402a911d0b66162c9e8800505a2048402b96bd01520b1202bc0ab0112049ca40944f177600ec012805500ae44742c6840915b6048c38b846709fa057c2644467815614021f4c52309910f9e5f7895686b31d0487642f78b2e309a0e2cf71061e3b42055c0ab15b60bdc00282cf038a217a1a5c657000a054c31586991f9a09ec2e942f78156217c16880ab15b616cc38d87150552061417b8c4d056e5b0c2e98cc885ef02ac38e85b305b20aa40c2812105ee5b34162879b0cbe2fbc87895071eba24dc1e542f781561c5438d8adb0b660b64154818500fa09ccadb964d05ee0e3c4ab86d685ef0ccc05541c58e2a00ec2d98081038a1b0c3488c4e838b020402c8be3226e054c5f78f27058a18041a540ab81560e5c0e284452d5902ae0e2835905360bdc1ca80ab2baa054c01d80812042016487f435981562b6c17b81c5059e19dc5f195d506b200ec2d78081226e016416285f9053a0ef431f43cd8b4a17049fb43598cf219dc1ca95d502a618c43158bbd1f9a3124924835900b200ec0404359858a174c5ec42f7838a1f2417b80ab15b635ac2228d7c86a318cc16c42f78156054c16c87c9088a0ffc5ff862b267d071616c80ab95b60db40028121024e01f403f83591a2e07141cb838f0f520fa41e682d124ce02ac115835506a20b14b6682f70f3617ec1e583c90ab6481a17bd2e305ee119c3cd95ee879b11140028121024e01f403f8d17038a0e5c1c7836d0f520fa437883e723a20f321f4c0ad2d86079a1f3cd4f07cd0f360918121024e01fc4e0807d079a11f4b7d43e7987e0bde1d982f712dd071668b807f00fa049c090836d038a0e541f3819719b21ea4115814312dd0f9e22283591a2e071403f807d02460db41f383bd17fa37041f443e7800a0b441548185072a0cc418f81270242048c1b68d4307765bec5fe8dc10f0d07161988d1700fe01f409381210246001456d838905a20aa49338185038a13fc37784f500f653b410d80ad0d2611bc1f385192df511be377855f0f8652cc3d543e7987e4cea0e2c00505a20aa40c2926707120cc403f807d024e0484091895b038a0eec1f396fb0ab22ff4777846e92b70aa40c2902d01561a4c1158eef08d50716222800505a20e2403f807d024e04840e283bd0abe1f0c5fe82c518ae256a0e2c2a9030a499c1c481c5079e08ac4ac8eef028611f4949913f08df1a4c23740ab838e02aa3d4c0690f51345e1ac81231a2e11146f44ded9da238041538fea9bd352ecb1681aa9a2f048c68b4d43855206146a183cf10220a4cae3822a9bc7242c7314d17891a11142988d169ba713fc03d4dcf9d8a11dc7694dc7a9ba3a82684c5ab2019146628c847d08cd1a4e2c890f32d990d6603f807d024e048c0028adb06b20b4415481850d265b0c2fc82b71b8e34241cb43ab87560f2a6e3c00505a20aa40c28dc68d270d6400282d1055206141f3807d00fe001416882a9030a06f409381210246373c1c7818f06aa0b143cd869302fa544a6e7c2a9030a01fc03e8127024600146e3c331078e5bec686c4870c790d6603f81270242001456d82d10552061468696c30bf20adc6848e9304560aa40c283952b8e0d6414983ce9a1b11146864d43855206141e78811076608ac3cd83550589343600282d10552061403f807d024e04840918d0d072a0e5c6be85af08fe2f441d88d429a1b001416882a9030a5af461f82c51a1a4744408933a9a135aec2d78d089b7b001431e4d7d8b5e57924abccab12ad35c67bb867a9ad70b3c8c182d89aab00141684d4f86a20e941154d45826e00c49d94d4384560aa40c2835910213466796954a86b33a1c1ac835704563a4c1624d17a976568a68ac6790c621f7a0fbd0b72d9907c60fb81f104552efe5df867a83cf1bc40f34d0b8d965792675c1f503da) (q (ReplayFast.packedGroup 6 0x1c2c3c4866a80870dbc7c786e706fa33cc0218a4505620f1450f826b24161cac51f8463062a0c2c75183b90efa077c519472b8f8e58a437d8f4920d241ec88b874105761eaa231ca1f148a0df451f817b1c5a0ee43be83091466391c0efc1df02fe2902135c37d078a287c522826b02ce28f2135c26b08c639cc8f68ee288c71c2c231892c84d70c5c13542b19bb21854355872b24160894770831506120ac4738472ba00e0bdc3958e7323423282395cd851dc60c247bd93cd0e560e8c70982a11e95010e1b78f8f06fa0dfc3cb83c500862a8c4018b8e80870dfc1be83c51546056c021837f1546056c135c17b1ce5010e1be830d125a224c135801500861634a5c8e46925b0c5c0bd8e2c8f2f0dfc6ec861520922e3a3c5d46f16cd1e1e1e28a1e8dcf1b9c522837314611b9e1bf8b4686df01bc21c86ff0e4e595c86f920b0dce1e1c7cd8d6f1d5e50fcb0788331f021f5cb5f8efb20365904876836f15f51b9e393920b2cae1bfc03784390dce19940028d370dd61bb437887a90f162ca451789db018224ac9588797166e0f140bd80e514c91e5e30d879692573e6c6b78eaf0aee47a482e478bacae1b9c69b86eb0dda1ea437880050e4e1a7c86f8f8f0e364a5c495878b078a28f451c817b01ca287c06081671b5924ae0029297047e24ac5238a390c36152c3b1492b86e22d2459f861b29991ea634c95dc8dcf1b9c59987a92af22c923d4ca2f0e4e1ea459b83c5165a2a34401c17b0efa50323d4c6150f2f08ec34f87630a8e2cb2373c72721be595c7c786e721da1c6c1e2817b0f1628f450f854902ce1df4736478b8efa2c42373cf8f0e4e1e2c3738a43146a291c30a910520a214c42a78a411eb2580c50f46e786f62d945b486150dcd1e2e39387972cae1f2c4d28f588e530bdc9d3471bacde330a386c54714791b9e8248b5e85633de49e0872b05611b0e0508673856e54ca209cf1f1f2a0a8c75643eb9f2e0c44756436f961a5444581418da8125b82037c06f0ce601bc57a8f8f0a46590438d406f86de14c40c6806f166a2c9c51787b9047615c446688d30c82220480b8b2507d6001420943eb945e08ec5938b35166632746ca8f0700e2192c4ed82c7161d01be0c6806f06de14c47c7837d184e0fac0028a59148a27243dc928b119a190461f8dd9078a287c05e932d0412493a1f5c18d1f1e2f6403783eb148a290c2ed9005062e0c64b298463a3da39ba1f5d0d31f1e0634b15837d00de0dbc627952d12ae185c6ec963f078a155c4b7406f831a0dbc298920b07d62cd45938a2f04763e3c639892d00de233400286410827276c1648071203a2c3a1f5c18d2416250c7c7841306f9063639386e71f1e0dbc298920b2cae437c0c68a2f04760fac00287c913b6267403892b10ade0b244668b0f0c8240721f5ca2f0a622ccc94a88cd11a623f444083eb13b601c44958d4887d70fac3be8b36831b3e3c373920b06de14c43619105146a1f2cb20872914621bbc51f818d148600144e4823f08c615ba0c6c94d0d3e06344e48d350efa291a361d0df2cae0dc436180050f92267463d89dc8d87437cb2b869f0e1a1b0c3be87a88d871a7c3be86c28e1b08ec1bd966f21da3322373c8031f1d171649b8b2686df0dbc2e28673992a28846b745c586de256c9058bbf1f1e01bc0028cb712b60dbc7c7837d24162efc209c06f059217145228373146258a451f8ecd000a27247b288cd0c8208fc3dc8a2d23be104c15080bd1476287c1db95a51e7117160028a591b110ac61d18dc080df1a7c0378b35145e327459987b9047651ec78388cb0f165222037c37d0d3e01bc1588a4514860dcc2ed870d14621b9c4e442b186fa0f7434f837f2c562d1c37d8f49246e41ec834823b13e2445ca4e88c9119a242447e8b3d19023762037c37d00de29145218a3f0bb61c3415889c9058e28b2037c37d06fe58ac4c48b9504761ef40c4949d118e2324466884d121223f459e8dd9078a2a8c0ad8d2500de296416383b9163e31345aa864b2b2a183414582ad0ce6545c2e2843b2b512efe1b7894397b23e3a1b7c36f1f1d0b461ee82d08dcf0b1cb14436f90060dbc3738cb6925701c459987bd23820a9c1508d97122e356a373c36f02a633cc4ad920b2cae437c3c3892b1392063452187c91a6e26944ce86ed0dde28c451f86e7177e291a373c9c9047e1ecc2ba8463919622cc37384112a85063611f90df2cae1a7ca7888cb11922334459890911fa2cf452396610d8e43b436d86ef2a4e28f45188a3f20fa250c0c695a9248a28ec255841108c6290259ecc57280d24ae86f96570d3e08ec1bd8b110f5259bc66487c913391ea63e596410e524a5c37780710f520c546a4466f8c2a19ba401c803164e28dc1b8964116790dbe002836f15ea28bc599823b293a233446988fd1102595c86f83eb166e43b49588b2d078a319c54643eb800a2ccc49583eb161e0b1c592436f92b61a7cb2b90df0f0e345c69a8a4721da28c451e836f146a0f1450f817b0a92059c7364d35800a290c5349579143e28d41db82c7146646345164d17a1be595c34f86c316230dc4876966f16820f146338a8e8d870dc41bd800504763324b2082c70d862d145a18b1099932d945b4949d0c2a2324abd890918af1e24b67495b92b63e3a510cea516162bf40028a211f35256e393895b189f) (ReplayFast.packedGroup 6 0x5a84a1c8a311486291c30a8f17068a3de216fc3d900861c9c86996812cae10a480892192dc2111c855804307b21c9c86986c90852028cb4092190082103c2568cf30af60b7c4a1953f29810f6627887a907b210e48d2843908fe5bd4aa143d989e6434c02187a914b229ac05184f105e2095c2d783d90c7a254c31d83c3078e17dc6e695af2a8206348b695790c922d721ecc4f321a6010c3d48a5914d613c42d780a305e22f4412b847f2dc234ac1ec82cf122a39ec08082790802111c057802520f644e23d4d0d309e216bc27980a300860bc40888bd10f5224b41e1863d08e24a123d4c5af04b217e49e583c30ed61dd46248dca85e316bc86982d907864f2c17847979e9210bca1285cd06d11b9647f94f30589157606180c113a913ce98084f1a1a652ec02184f309e10f6616383c3078236d422383d889e3010c0518f8f0852010467983070aba3734167891505523d24176818509e2185cad780d301b61204244956d155e32d452783630f320bac49b455d808610a416383b525aa0b2a1eccb73146e2dd45bb81df15290b7e24484290222028c6798043060e10e42bd966307b2400c6cb8ee105be3c5a1ecc61507b228545234429808610a4279ca59059510a605182d30552010c18384f12b2a3b346c48f0b1fbe00b4214826489e3400c6cb8f171dc212ee82e8429a76e203a1ecc2a31de656646ad42498a16593a0b9c6610219028e00281530086028c3e48d3714fe1c9cb40952702e657f4315867a82e7434c0028153014634dc02196812a4e1c9c36486ef0dda1bac86f8a7f02e61f243d4840f002200549b5867b2bc617e468595ad094a57ec167855d07821b943f54173814600140a980431a6e29fcb4086eb0dda01043d4840e8147434c02180a314b20bc402180a314b205cc1ec82cf05724bc400280432d6639ec48a824904f2195c67991832a861f1469f895b128a065c3cb43d982e602c402180a3000a0b241e083b51b6a422c07295b92c1a181c31984852a8612844e883d9169a2ddc4348a9504761ee48cc43d998ba3184507925515ad05ce051800502a605cc167865707b219e42d78ccb13e228821ecc0a3008605cc16782b914b200140a98cf32d6624541248279008251cc67a822b14424082165cecd1fc20a8c79c4173859236d422340a38086028c0b983d9059e10a47c789151e92195caa18a27058a0b2c3c8836906ca509417580aa8597195c51382c51e9200140a994bb0b5e17e46248fcd05960da42529424885339ec7c743d9859252ec1da91d705e33b346fe82a11e7105ce0518173059e4bc402082f0821b043416242f18cae0a6c7c78e7b122a550c5138aaf01420b1214cc9c913d60e044ef41738146001467980430f9a0f0484580e525e20104a1b84891b3a459486d852d202a550c54a8c5f1fb9028e021830707b20a6448a8f49059e195c0b9800502a6111c2088a27058a0bc4ad784290146410a214c29b2c5a12ec1b242f1a4222ac42788547220a2d9c51a8b61047652b490491da85331f3402183c102e60c1c1ec8439000a33cc22382990cee16bc1e182f10c7e4ffc2fb919d0aca1f7c21484f323621d82214d53f13b90bc62d786770f9a0f0421c800502a633cc1838401090e11fc68a82f109e61bdc45785930852071c294910921de0d02457c00502a6299c34c44f3a0023ff46c98edd1e2a170425fc70b04510bc631587cd078200140a9842512261a643cc869505e212fa0b9c043060e0f64002804102e60b3c48a865705da44dc16280a119960a6c5574173808202c421c800502a633cc02187cd0782570ca1b908b0116037c072848907fe111c33d8d7102e6219c1f788af2a7a285468384f305463d0c71e8f471ab63d1426793f8944f3d2411190b70df20da214ccdc1000a199402182c907820ed41e18299096a569414b89dd0bce58b4009801f02f2299450a8b9d1a0d22be5228a1f115e29021ecc4390cca35bc7578efb1f3616941ec905c93a327445138a7b24aa29f252cc2b3059e0ed414c8acb052d288600c84471eee33e24f8c447084a406c67f906893bb272450f8a472d1e28ea0b9c03d0af605cc06a80248dfb1eac2e486fc839f00640e7806093130a144b7c0112bb1256e12b8327007a1fb48348cf90049255e7e6836492870ed416392d4926f52bc0e7492d859e0b6408082c48c1f37243078e989007499c16947e590321a6a3cbcceb18851d361d3874c8f0f2b9497e46bf83f20b442bd46b983fa4382357c24505b119ae54283048af700f49158179023e04943f644e1867e1c9a256c3c105b20b3c08082cc88c7434c9808a15054229921b7c6bf0af61ae2037c711208a5012021c36f08c619ac021800506de01bc4e48a2f148a08fc3dc84471f1e434c208837d0dce0b24b148a3f147a1abc3c388ab09c232840b384ab095a1b4c50f901f14811e1e1be85470a921e1c6ec472b859236d2335c36f1f1e19ac1be953f2ab605ec1e286d28cd701bc869836f1f1e010c00289eb0cd658fc0608dfd28b254fa335cb3508023b34a9f830902fa04f47b6404386de010c231cc951f1d09ae08f87e480870dbc7c7965f008609ac1be83c5166a2a345178b2d224a06d4158c3b9164509ae517965f06fa376459a81df151a08ec59a83b716461cd49198b2c83bf185411d87b90a9e42f4718915d119a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28644b14ca98f56174caf94a198a9614d450c4c3f82fa4afc61f4ca1994230042a38c08994315142a58c16857b0af47224c89858a32a46144c818266133c0ea424b8b4a092a63dc7ef001601da54ac5a52aa6178231bd35b0c6e1c6438989c494fb29f454a4c619f5e362c767960f1fc90f861f08c608e4b11cc39249998f6226620f5c13b03d5197e32f8caa88b70e2422d45fd82164852082c0d524c9028e08280a2858317f416049a182a600144d049bb82a600144dd498582a600144c240638712018a63ac24f274931ce12b8cf098cf08c48d4457f8b5215fa630c7c5282d1c96266872493530dd44d44c5f8c8a191c46a4c5d8a722e6a62bc66108462112572cae50b1a43ba211c42316792b0e10d82231585313e6d78e1909a2381a12fc03104bd313678694b71f5d310e33987aa987f04e427e4c3b87620d9a086c4950219301605f8afe94ff1a6c26184c91c860ae40a142c18582536a53dca7b14fd2e1e3858b868deb164c37a950a821b3574b188661180a0432613c13302623daa602c01905091e963c887a497f700c495b4bd9950a0bf23efc23b0fbd062e68e818b1b0d299e85b91390589108621d8fae837f108432e84a0815f06fc057479f8b261e7c5334bd1a4b614d42a68aba8fcb1f948474b7396e6134c2668e5a810b01640424bbf8a9a275a5d8cbb1005e00cc6df4bb19c5200c46d44b7596e63f542688e5e96e739947ed84cf1fd12d1e736900109a23fc2572cebb03862b92570cd871d963eacb078fd69157151c45546f38de62b8259fcfdd1fc613347e94083802a020a59ecad7094d2c966ff8ecf18c63cea1efc3df05f921160128ad710892c66982826096234274a82405f814a017c0874af18f123d42374c9350dd1266e4cd8b9095cf2b9c2a48af095ef2da45d194cf148d2b968778ebb0b2631f256cc4e722111f6e05387da8cc7198c3d54ad7820e5be24daca8513692b463c985d28afb15f46ae4acb8c96192458c466392ba198a561c0af03292b062e093868a832ae4600854118252aae5fd8282952f269c8774a95982e14dc6094a7f982614d46004a7d8a66151c60d4a7b8a8a14cc6024a6b838614a244bd46f16bd11ee44b847a94d30bfc5d889e680af0e3402b47a58f321e843d28912807f00fc1804a65a4ce406c0b947418b921672140c28112ba1d041398cbf050209fc910895d0032006c63a426d802a007c9b1826c94b3517ca688b3494631f341674a27acd62dea3dcc04b0b821ee2512c7352ded113611f844c885310a457e423d96b22ddc11e89e094470134aa24a21814a2b6250ac2b50969283e1518e3a93e34fb441a49dd802a2aaa4e8c13d1355209e38585a3104d271e00a926292b70e941b1494585de255a290c4e90a4122c657b8b0d15f22c0c58388b11609194e3b38a0687170b441c54651800a054c3288653204524de3e4800502a61b043639130925707c42b2419981ca038c00c8198924b51bc5b447b58f6a24922aec55d152e02f44f148f1a60623c23bbc5ed0eed238ea3789de91bb288c5608a2506f22b421d8c223076122be545828b1521227e2e988e290d32e445af823d13c91f7e11f8235138d1ee687485de8f53493c90080f116311e5eb5084f28eef16a484082668e3735cc18d8d2e8e1f103c00a80b88dcf269c26146d18dce336a326c011086915ee2d48c8889e71c6c95844f19fc237f423c8fdc89ab11e46f344ad9f123e542398f90895749d413144998142421a0e7c01b039d118e5848b0d0c262bfa214c9e1017a2a5220fc95d0e1d0faeac5879681f70b4407d43d987d63d5a178d57915f50a562f68b9c82c30fc493487aa81470a5416240438086028c17883d90e4e5a0434f86c914562c245818b0d0f7a08ec2a38161083e2bec16c8111185a1034afe9219115601142388a65034a05746ca8c3b21a6285220fc7270d922c3434f83c115122b0ca7341618e4e2c0c51586c9161a151c58487bd0d3e1bfc183841f15f630b410b90d3087208ec58694b5119622b4459854716121ef445584d5029a05840d2819d095628546ca905b26522c142df85bd09c9107e3938b0304761b2458685470d3e0f04544815d11550f6605183d905e2028c0218a2b16122c2c3de841f15fa176ca3d8f9b1b2a231ca338ea5076a0f0c1638af9161a2bccb14864b2a022c1220fc0a314560bc458487bd00863e3ca3383b515f20f5c20f83c3058e2c3457996290e6a192c58286e111ba22cca568411088d107e0518a2b05e22c244ec94f1119622cc4638899088e1044a569405160a107c58042f18146010c18382f10dfe1f24b2b90df133a118c214821688c700143328d6f1d4a10e4869892a8853001402182f10e4e1b2433280a3060e0f041da896512d227645448b0d0c9a2be2178c0a305e20f666a68f8e85e3001405182c905e23a9451589d904762c2c579947d01e24562178d0d308721f3402183c10592001433280a3060e28ac4ec823b16162bcc54487b907b603c422382f1082236d4ae186d128ce0ed4b148af9160a06d40c4936d29590bc600289d90cf6111c86d86430822126458042df8c92227a051c3d90146010c86982df0b5e1c9c34f86c9260218f49e5848714d60cfc17887772cc610a45238a69143d10a62318d0285bf434c1ec80a300861c9c36482df1f3a370452c8329067e) (ReplayFast.packedGroup 6 0x1fc1b6891506fa0bb403e84cb004a079c7a483d50702291c51f86e1059e353430a8203125a3b0c0568a332dc21cd451d864923f5080e1ea87a10c860d9416d82eb14661cd4954892710ee21bc8d18203073d079e0af837d000a157c0f382591259079e0af837d122a0db40f385970b1a25120f3c15f06fa157c002892d059e057c1be855f00fe0db448a82ed00fa009499881270242028c86981e712ae1b341a083c714ed079e093807f06da057c48a837d05da01f4012933114420d7c091855f088a079c10b87aa83cf057c1be855f00fe0db448a82ed00fa0094056812315b6174c0f3873c842f0db448a8f49015a140c56d8ad104da079e1ff85af2c5a56ba0afc15f00fe01f40f392af000a5b0c0918e2d1c220bc20f3c36d0d95057e4ba82cf05a201fc03e836d024e048410b89b12d42079c7a4815f14e60dd4177855094e70b3c03e84431a321c9c76187ed8652445a1bac36d06ea1b2e22287268cbf2d945ae846f84765a321bac975059e01fc03e81270242085c0f3865f04da0db4b5082d10d96156c76184452cad09b62ce8bef0145057e3788c832cc21b04363844302bd085e4ba82d106da049c090807d09e6085c689846f04da1bac562421794e629b42a38217220a28d210bc4f314e629b42a380052946085c30a806904760dd459d8187132e336c0ae8b4b07762a4a136c2d1024e048403e807f000a157c364846f125a3b7c01287ed06820ef4136437586ea44b45479143078e2d224bac36d04ae096c4a689752d4255d2771d645222e542a716d2ad04ae048c0938121000a1dec9fa91e50bee43cc8d383b1058e38b2770c00900920a3c15482829dbf3bbc5104edd8e6a1ecc29b95572355334634193ea8ceb01a4aa74513831208bc29e851302ba19d23bcd0df2cae3142066d07710721fdc4188885006217ac04a8457232e033428590328be71de4668937b263e17cc9a98ed98b5a390450349c7938e103a720c5f51c8101ae005806b27213b0e00f8013052630a2760c5b32431246eb7381a512353afe01883171c3216148cb491b923601e275ec02b06364ada44dcf8726de0d34966889b26a108962d6917529f63c9c1124ebb8bee16bc23f863a9d6f16bc95d4eb3916e083c43184e28acf1694a1f843b0acd3abe61f96e89d571bc46414d0d8efe34320b5d05502d52df60908b7c9d533f3c5ce88330b024d7a751c5a10bbe47148384e9f8bda17ac79a4d9980960d1479849139226366274ec7ab140e483484a4e9ba8de2d2a27cd0fb09f112ae2d484aa8c9b101c20485890c993a662768a4c97b716442c5920d17b53a5ea0080a904013a565f782d49d2731e4115478199ce1e02746c3eb24e53a2e018930d1c7939be92482c10f5538662d58317260a0992191c71d06451fe696e87f92c3937ae3e48e6e9b8737ac70c83171b853a161cb8721071d286653e8a189b9708740e08dca9d03425c94992429cff57942034e7da492481a289c1b70a2539ce11b89989ce30014044416f8d0a04c40b74e6f8e4619ec37586ed0d3106fe22c91b1037e0ffcaf94e6d800a265c5234beb8f7a2faa724c5c10e49391e1538eac894f251c2534c43a492310a1bdcb5b14720dec59442918bda0a423cbc79706f9368e6d28db30546368a4cbc23b03522054465857123b61ef45d042418482265a58cc5ab1631391641b88f50d764ad43418f6a9c8702240214e3d8062098a718c02d264d016e02d92408a33150c8e944638a32118a716c8110455389e57d8b0b299e28aa70fc07521ce3e1a70dc5391825384e31d85f7031938363ba876b0c5a244a703d1e50b5e4a6c9e5874496eb36447f6843b1f692dce5b98b749bef3b547f782a71c0937d67f38dff054e3b3a6f9c43b1be137a6a7191e518f931e62758c7884ef170413b4c15854e3c42309cc15182e184c6004ca1994244145fb4ddf878a0b3a6eec3a317b1372e9ea82c49b5b16a4aaa8fce9b371c9cb3086d69b33172421a48dd91ba30b26cbc7611ae5317662e8aa29b2b16a469a48fb886210bc00888fa94cb44241a049b5936a0d02055c0ab14c9364eb1e90689ae73f946c58faf1d223b3a6b8c4cd1fad35be6f08d5095db2bb45a781b51535357653282ce90bb3ecc6c7885d1da5356e7a082a31da935562d995ec9a9308d4b464d438eea32fe1398cbf138a34be3ba876b1d0e0aec3314bc3aaf22f0a691c2bb216930261548d3a956f2adc2a58d2e956f2adc6044cad9b22351c1888d6498cb3194b6d427986324d3a033c27900cd1e3e3cc878f195930ce6918d05087630ca69dc3ed059d34d669a8ee90b4e3baa69ac5a50b4616847764d2f8a9a2afa692c12902020b3a691cd231a4a526247fc5af11fd34966ee8d229a2f34ec03c4d0984ca55bc6844d159da23fac1518f3c9a17341c544447b88f623224e7c241139d341e2a78b0c9a070a8c6ef4cff8f6615d25fccb070dc714dc58643e18c5e18a437183e0943330b45fc422d845a0804aa0495f92be152c50c4c859b7e381418d8da8939f08fc4e743df87be321267cca810a5133d6168930a8e830b444e2874082ef07a40bb4cf385a2244a678c3ed08cd0e1e1ee83871b35336e39a915c8dfb269c37e4cc98df226ca661c9c50cc501ee561807a996f25741434cab887e128a629c6f118752b463c88ad09433257c29a8c5292c7)) (q (ReplayFast.packedGroup 6 0x1a40c083b5218e48744658b51169e20540c49584830304141b680c3015a1f2c50b83dd024e048403f8069000a432c4058181165e0624a8c89968303056c7198d0d1c5d041605682c7000a28b45218a2b0c9604141dc83b7148e287c30a854f046a3d42082c0ad058e28b45158005148601fc0c08127024228cc0de81048303001452183c30302291a082ca33143e06d45158a2d05160f748658a2f020a202c0ef884f1f1628ecad28e8e837b001452187bd078a291c386815e820b28bc5158a2d14660a2c18b8309020a0f145238735073a308cb674105945e0c245158a2d14660a2c50f81b5073621c441096ab1479030e09180ad058e0f741b68127024201f403f8005020a06f41e183c521963254368880b077225345168a43145e287c51981b50516077c42782ad1f1609cc51d8cdd2b4a071c51c80c31b4a0c546db41df86da21bc1cd82db18c906f608280ad058e00145168a45148628ac52381df037a28ca0efca47148a0b1c5168005148628ac0c08a2f0d5618541db927b143d06f630a87b70c961cd410141818c2a0f041da8a1f14660a2cb2e4105815a00140c0837f020a06f40f383c1076a2a445a98af903be2d5a0f3c0ad03020dfc0828b23076e0604002962b015a0dfc08281bd1bb232540ef8a8c837b0f0c1584105815a06041bf81bd020a0f0c1e28a8c820b06f40c0837f015a0b1c00281e70e6a1ebc0828c952c56083458741058f5e1cd405682c7000a04145508a891516083630a864b040745a4382821683cf37641e08aa4837b06040da9125000a06041b680ad037a0f0c5f58399058e0f74093812100fa01fc1018b91041a079c37d81971672247c1f3420d86f20014a3181df1689080e5c883d70e6a080c5848af3160a192c89342038e6a06d40ef8b1d217a21cc8e541bd836a06041bf91251659060600281bd0302080c59a8beb171e44d4b554203830206f4056800507862e7c5858ba30c2a1ec44118b8e830306f405683dd024e048403e807f04062cd44c38b550e8e08ac0c0820d07723762106c15b045e01a40d488151196431a101c0ad076a2d520e3d5a5038d079e00f82ed031e21d459c87911555071e012884508ba0ec4b1941bd815a06f45aa83b7154506f609180ad058e0f74093812100fa01fc0028987173e2c7c5858aa3078a2e8c3d8815f0a625bec1e089c082bf192c30a820c820b0f04056c07f00fa0484093812302be02b410184cb06fa00146e6891526620db40e38a35020a28fc37d9069032e2ce416d822b123e06bc0de8a41143e1ce48c4925f073d0416002815f1b9a071c5228a3500fe01f40908127024602b410184cb122a4cc437082cf056609ec6a68105004a40846398875143e29048c4887f119e2312082ca35148a079c50f80af089208cc5238615042e192451d8465020a290429f95ae84670f1c1be41e7803e29143db8a350466462443b81e7147612942328c571482447cad741e7946a29143db83d70c92292c46d95af0e7231a452041c782be353411d80ad000a5b0c0af8dcd03ce2d9c3db897712e601fc03e8121024e048c10183d709960df418389150686071c0c09021032e0ec45b084490dc20a4cad78c6908ba2d8c5ae81bb0e72192449388df10de22ec45b83a1073e145ca5684b1051a56ec20b885b23f618442c3429382be079c48a81c7015a0014b6184cb00fe048c1d88449204201f409081270406373430b829316c6119432f429396ce1edc0dd87390a6a14520e3c15f099601f403f812702424cc411581c706fa24541b68a4f059e0a4c53f8cd8852701fc03e8121024e048c0af80ad0406079c26593310456071c5b18739037a2a4c0348b610a262ac20f3c07f00fa0484093812302be02b410183d7099600146e6891506da0e043df81e7035e086c0e381bd17362a8c39c918910f621dc459886d073e0b6c8348367172a1b6c37c818911b6469c3248b8924ce104427241e7870201fc09081270246057c05684cb000a373448a933106da08ac810836106b6079c6a696c30c2e30ec5c0846117362ac4299910483cf057c03f807d015a353448a812702424cc4115835b06c2132c81080051b9a0e04091820306fa0db4b618c3b05262e8c88283c718ba079c2328b88852700146e687bf04721b6443c890910f620540938121266208ac0c080690e6a474cb6782ef1561080e1018b5516960e04519420389960df40028dcd122a4cc41b682eb0e8e08ac1de83611a9a5b0c9718c3b0766112439683bb05260d7c5b38b6916c6080c549435f8702559c5d18b9b1546185428c4293946a291c5208a1f0c2a150c91742038f6e18542a190a683cf192448140ad82be24541be807f06da0bb403e84cb004a0a4c0f3843904062e8c0568b5485270a4c16740ad948a2d9c11c836d122a3d245ca8189000a37343d8837d060e01a439a86d910f621dc43c8815116624246a686152d9e5a44177835f06ea55c43218649125a02b45c443758f621e5432385bd25510d7e5ca8a4503121a0c33f84e285df134cabf420380fe0db40af891506fa0bb403e84cb004a079c1018b6906da24547a48b610dc20df40028dcd059e353430a82ef0526085c5a542939d860a4c17587a10f3653f2177c0050c8619244968b5d015b02b4b7042178e6a1edc95488f7123a19b4385875c840700140af8dcd0f6e) (q (ReplayFast.packedGroup 6 0x1b36366845690e71a0c2688133277d21be55080bd1611213e03e954e908b086c4ad42038b82080a411ca3d102f287c0b38a2e902720dc47a8cd0901757b42c692c28fd702cc3e847e18636161a0fdc47d03f51e6e09881688f2f139c9b5405980b24f4c03e910e8f2b1c2c7c3476389fe111a3a4c7c923051d1e56b84a28e1b17c413e87e11a351c160028a428db711dc83a46cd8a161322365c34320351aae2d186690e0e23c42bc466d8d0a430a32fc7bd2409196e5a384d3099e3fca325c07d0101191e21d804d1c3d05461fc81508c2334a448245fb9cc6283c71445b187aa38a40158d4688472b2cabd43e7a80e18543d888f886fb2e445a78b1b231a2e3216dc00505fa54dc534814128290a46244946084db0d3c49e41fb978e103c00980151945029e0538ad708d507ae136842306fa3f0c2389307008233f47f68fdf179e58ec8318439087e0a4473081fb177207ac09c82da852316c46c68fb1009a00b42d4824d07f64d347c98c91106240f43e984991e7a026c14887d1073204ac09883e71ee2136c1829091069e3c3a2d8c25d09323d7a2c3c03319224b1c63d883888473f0c2398fe486fb11c487e8ed085b732d49bf426d85b63802010c02104d90a4e1fe8292844f16a41be41e7844e079a0bbc21d02ed007600e84228a33151c28c405d80ba570215ec05d057915fe2fc913a8147196c05140a9800a02a22aec58d16211486290926287bb16cc3a4416187ba05821a5c63106951546151857e88470044211453f86f2205a29ac20922e5146611d91da87370e6c5d445158aba2a2460289d889c73b444b08eb888cb313c2328e65099e382a232c4cd09a636aa1f1ced707c638d42678eda87c713342698e2a84b354945fe846526e902a647f851907c64f2c3ba876b0bf202a403e85fb25ca0964a408bbb024e19cc7068c4912b10f8e28c8cf10bf20f8c47f86350b62146403e92e5122e1c9c271948117765b0c09393750a2a0e8c1dd87972a9914661f18181059e0f8c47f85f9030214649728259056e010c2d793cb1d0e2f84a9383948a3317e42fd92e511fe0f8c0c08519056e010c1c783970de23a1c28fc2cd07a514661f1851783020b3a271c5f900fa0b1ca4143e391fe12c431a851709c60adc2fc825907c61e9428143e387c63a1a28bc4b1122e17e412c851711fe18d462545178962138c15b83e30e2e3a1a28ac259015226444e944e389c612c2289cb0f151a28bc599864b045e55ea271d1d707720b3a265c7a52a4e141a258c5af27951196009948c831b16bc75d818c88bb00143e593350e45116e2d78982886734746ac82a11a8d0d4e1a98dfe882f356c7f743e7825604cc2638fd687ab00b40198d328763134475e439f847e46fc927439b93ea02f455a43818b5a18e21bec477012a3f3c44785eb08ee0a9c74585431b590dd6687889486c711dc4cf435f809a00b471882631262583c2b3823710621edc9ab95be85df0c247ba42ed9a3a37cc70042db88ee3f0a160c21d042a0802158cde703b23932156c5ad00ca174421a84ed08664c7412b8719138a167434691f50cc236d2149c25326b90a360c98362843f291c5a483791745085e3c887990f423a72106c2d9059e195c162419188b658e201bd5d7088a090c95d8589006e4b240f4851f0a1214040c8833125ce596a0c8c1e9048600dc9078c3f03225124a0a8cf125cd080e820931283cf029473741dfa0ea025496f41c789420b0425141778436087c744413b827605da0c0c3ed0085058eabc815f800a197c51a41058a1a2b4a061c3452c6902b60028e1280fb33c403e84451f1d01fe3e583dd11122b244da407d86da030c05687cb142e01fc03e8123024e048403481050302057c4b38b050f7a06240028b0302c60f0c1e08a890dd205744cb4163960608ec1ee8af502c606a44e08815119615c488a85312df62a220c0c10506da030c05687cb142e01a40028b93031208ec5c6818107860f141dc8b33154206f45a985490352204ca7f41819742151c4cb815d02c62a841e08b3282bf0db405680c3058e049c090815f078a0f041db818115921bc44d88ee28303030c1b680ad0f96285c0af81230782432c1db83c5058e0f740939495088a1c9c5288dc082bf04141b680c3015a1f2c50b807f00fa048c16381270242057c1e181810a62071c2a48539165a25fc5c583710e7e14ac5a091092d05071e29883dd12a22a3454d83710a662a3c54f8ac90e7e34b429541bd838e535c546418186da08ec3de87cb142e01a42b888cb102a06045648ea703522acc0e383711519060686583b907ba1b043b3877d0ab65a0ca4a84450fd5057e082836d018602b43e58a1700d2057c5528b9703121ba4736815d1721057e3748615020a08ec3de836d018602b43e58a17058e01a40028181037a2a74545818902be1d8c4cb8a9106320ed454641bd820a0db406180ad0f96285c03480052a4206f40e3823b0ec6265c34f8ac91d4d06f6082836d018602b43e58a1700d200141da81e7169d060630a810504761ef41b680c3015a1f2c50b82c700d200140de8181054246640ef83b515da079e5a8815d0312265a0efc105015a048c1ee8127024201fc002880b038e36cc6868dae838f056ca8c41bd84762a744578189076a265c3b1831915190606082823b06da030c05687cb142e) (ReplayFast.packedGroup 6 0x577436a40218d220ca43be8021027a09bc1dc83a30b662d5c4ad834f16461b5438a8e111512148c158c2b11f210d3e34883b90b66096c74a40218d220ca418085b316ae1df43b8825b004212341a7911b16210d3e34883b90b66096c74a877d0d220ca418085b30ee21d9c12d85d28043008419483b9074616cc3488d690efa1dc43b3825b069e1ac416a8cc902e62d2c2ce899d0c0a53ac54046b18b660ca43be87710ece1a4412d911b0ba726745ed8c48869f0ee41a74021877216cc010834f869e0d741ad86b080430ee42d987710ece1a4412d802116ba172437c8b2f0ba52d7612d86910b6616743b3877100420ca41dc877d05aa446c4ce8bda804333240104b5796ae0ee43b88d6a96af1a44194895b13ba0c0a5a8c95d050517fe3b88767133a56842ff4b4f8d22096cb00942092cf0ad414b495b8d220f1c07c91f88d631a4412d8b2306d2446c358493794f6548a086c92d021a0b3a457cc8905a503e63bd86c10d8e2d3c07c4875800a054c88d42d7a05200549b540f996461bbc3e18767133a1b2449b8b510efa0efc1e286c70e9e074414d88af1ace07cc0f491ff2692263c16b8bfd01f2384454084711bfa3f8476688751e710b5e37796f312ce549c1118605056a256a07cc1e903e61bbc16b849d01f2269a16bd5ef05ad22be1df86c90f861d9c4ce89a5126e2d443be83c5115e37f42788f8f2af22d1c5d391af04de3b32457c767134a1f0c364899d077e0cf4457493796a21d9c1e286c10d8e377c5a589a5126e0b64091804296a31d9c36086c712ee2d3e6ef8b4b855206145f74b47aaf2307a59dc0131ef92ce615b951e965f446c16a410982120b3a591c7710ece1eaa507c03b2051229e5d68baa8dfb11148ca457d914e4f12205c061050904365108394815719dc3b5862f0bee00140a989b519e6549c055810d0816499c69d846a821b18bc00281530bee26d4a93876b19e6140c086446b8a0e390a205c62f000a054c2fb876b19e61dfc235857d003e2712086c0ab0c5e5792055c62f000a054c2fb876b141e1724055810d08da34ec00980190102102a055c77f0ed618bc00281530bee26d4a938cf3141e1bf42be9293015634ec8d6840b800a054c021843f081600444894b11800a054c33d8a0f08b52c3e3de94b11aa524de9808936960b1a344a044698f921c544b9871d0b5a00140a986c1223611a2576c315034a04cc26792c695bf010456bc43f23a92b4e151943e95a300b413145f382a617ca565c5ad0ede18b42e4859c958b53ec4bb93768e531dec3944ac183b2344418d8ca6901710fc4054ab5882a225441d85a7054e40ba559c70b1d7d2ac61a283092d912aae1218d24953f2ed45d98c070c3630724c9c9930ab52a7696284c2952f07ac7f54a85a2ca421247bc0c520c1221e3859345110d099e019937d04cd1efe1548574835b01c411b88cb119a205432081ad041623da2baca85000a2e3451e8239230e21fc46787bf0ae92a46121807d01b634924cfd023133d2a2e30a8f50950b2d7c1638b1a94ff2ff42464a778b52464c1314745960614f458346b185760b52331cda3054a0a9c71045cb910634220b7c5ab02dd0c4e18985cb1cca0c3c7ba45cb86221ac217ccc490cc6172c15f8bef05f21d12386ce391ca2393c6d3870d1c95196e32d8b471cca13347334a73a0ba00b49b044039bde29cc201870b1d5a2f0415383a326ea3e52201cdf71daa0a842018f4094e737b476882a108063cf2534c77b01f50b6e22281cc85a30b4416d466b85a219aa10bc2d1042d295e1688ede88bb0b4422e49c785a2271a489c2d1122529461688e98949f0b445be45f385a217ca526c2d11db11de6168877894970b446214a4185a23832135c2d104d51c3e168870e947f0b446a74a3b85a2330a519c2d11a5d28be1688ddc945b0b4463c4a2185a2348a508c2d117b11bf616886fc941f0b448c0419985a2066231bc2d10c6d281e1688ca893eb0b4454b466385a2198a495c2d112551486168852093a30b444e8465385a2194a373c2d10dcd279e1688cba87bb0b441ee441f85a2107a4e2c2d124c5156e168855a839f0b440e749c385a22a120f8c2d103e11e3e168878e93830b4467549bd85a231424dac2d11d0d26c61688bdc88d30b4423449af85a229324d6c2d114ad1db6168876c93570b4495349a785a23b1a4d2c2d11e4d1c7e168871e93470b44910499f85a23332030c2d100c1265e1688dd4932b0b4465a499185a229424c3c2d115bd1e9e16887a68f470b443d140f985a203e24c1c2d1142124e616889388b930b442e4494185a225024bbc2d1140d25d616889e692e70b444e240b985a202e23b4c2d10ed1259e16889c292c30b444e0495b85a226f24acc2d123e9255e16889ae929b0b444d6494585a226aa49ec2d1134d249e16889a4923f0b444d1469585a21a5248ec2d11329050e168814280ab0b4402a47ab85a21eaa115c2d10455245e15d913292070b4485c48f985a23a4a47bc237239123c615d82ce918b3e447f48c610e163f92087c2d12692043c4e043f387e60e5a45dc5a5158122be58992e118c91d768ad875c844b0b4411241c7a4ce12d40e3488f8902574243cc2a3270516de15394a4807316dc01c487785a20acc93482cf07de0fc40bb841e88f702fc2a6847b0add21d601885a90ff1)))) (q (q (ReplayFast.packedGroup 6 0xce421f80450b5e054c0fb862b0cf2198c99f913b06620fcc4b0433986722642331c1f70cee19348ce867913ea0fb421f845b02a6338416786e7041a457c4c896ad072d07de326843f0b5e116c9e582f723ca18e48778ce103ee0b4a1c3c057070d19361f68dbd15224f3a2adc3312de502b62d780ac89db1b4ca698e64841f1b7439786a10f5e236c48841d783ae24842f4820e88f707a40f9822a82ab198c6d18e33054238fa017c02f02aa1faa210d3391921106620c8fce83ff048c49c41999d76107425041938a4e50a4b0840d181a240844e04147947e156a070cd8b08423f9204ec14729c900fe0c980e1008240a40fc847b03fe0fb404e803f01a20b3c1548185032a2a745b98574807f064c2b491c30082038423d822303ea43f4814837525ee00fc2c68a2d0ad20fb427681990ec60e52276d27327e10d6e070835b01a2010423d822303ea07e487e902925ee00fc2c6858f07760d04810866a86b70104070847b03f243f48149453270a4bdc01f858d07760d041ad8304832743f4070804103f207d423d822325ee58ec814858b0b1a163c01f83bb068250044e1830503261ab41adc22307820d041ad820c83db397c7c88fd51b163f944138fe881c343f402084ed01c207b42a0c44520c913b609181ec88971eac1d38944877f182c32641ed83da0104814854083db039409183070c2602741ba81111b2d00fe2a081f90a82027497b858b214a163c2c693010c26470c02081ed03ea11ec11188f9195600fa0f7c3bf1ff6134c735403f88f642945b9844b007e4e142768a7b112900fe23d822303ea0014068857520420aa401f860b1bbe07ba2a0d2f70b1a184c04e804106ea1a5c0bd946d01ca4ee44ca811116e613b42a08d728d2f4bdc2c68a9d099213ac9bf81471329184e04e93228897514c3df93e283df300460586130896304a04ec09d03fe07ba241c3f50f9d07be0728041013a07bc04e812520c6047c47c804109065ad2073d673144d027607381c300820dd497b93010b1a163c34b888f01c62554432919f013a459435788f88d2f070c08f812501a223e4a148c2119f1039e020958701ca039ca949437023e049404f8f6110ca1a5c47c48959f825b7c453464d97a235ca276c60b25322c4a24dc43b1cc111ee4d681f513cd105611a847a86eb10fc8d2841506ea3f6421f80c4882b10fc273864c86eb10fc90d843f008e031420385890812004421a84e71d96581421f8047238603144a5848f080e16242048011086a139c7ed84ed291646548098dfb06ea3ef4a9a849b082a37ec5608b7314e23f5220ac76d12550dd61538415112a20ec1ba8d111cd12c3e28590a4916f22dc46f4a719cb63b2c5388fda95833f5423c8dfa8eef0a8c3bb4a71854e2b0241ecc6d072d0bbe18b82ee8dcf19dc33c81530c6210043158bbd107a1b9c66f93cf079e0c7c7618c89249231248718394907b11fc2438c408dcf1b9c49e883c94ab16ac2d38ee4911f010444748078b4e0dbc35d87590d063f520b6c02b068a0694098816c874327740458c2882db05b41d0880693e31f9c1d0d02510ae4e2c925420f836a083c43883a092b758649c148f18b520a9c74548238ede1eaa40fc45b08fe02ae33c80aa831f0e8ca0080a114aa165c4b383031ad2156c00a818f132a24ca400c15d0a922c3a3f0c71516461b043638bee8e371f841a7871a8fc33504a138d268ebb33fc3d9875c8ed33f4c7f184d11cb913ce119836d01f23aac1e283c709e508ce1e282328e1b06d4145881e8df3170444346b1aa4e1da2352c23f2d191a362d187e08c0b133466244a98bd60fec1318a770d4a20c21aac397071e1bc41aa89b509510b0e87282d2850f164c34682c3050d17fe46388cd10da190494e83a08ba706f44114543900233fa292c72319ce1bc453845238b5232443ac89f08a430c24b4f40e98eb212aa05cc0b9138a13a40744517914231aa1b0c03306c1113e6c887591b1d10de29089c5017231f42748524877f13342678e6486c3324441c880d1062228418d92b72c2a150c82f434f862a4ff20bfc361045503a6af987aa819f0c249d88a1280432ce44a2801f12ce270a00dc0e9019e1a441948d690efa1dc43bd876704b616cc01086d500fa05fca288301212e3a04a628015003e006c8148995091a2d3c59195270dda10dc223417f865201f434886d504b626745f7851681d31d9c1df80e90ee2267406786910d8e096c5f79641059d03a61df86c70d220ca42278300819f05fc28486910a461dc43be817f0ba6096c06787670a021bec5918bef2812065c00283290e3a4ea4746949f12ba052407484c882ff148c0678691065235a43b8876704b605fc4ca811f06b60504a5c85c7059e3324b66965523f105fe3be80cf0d220ca412d85ff060605fc00a801f23f21df43bd834e8bff148c1dc807d2a9e1dc40678767077e267438e88f1275103a607488188ba71b1c28445238ef60082067c0cf077f0ca434891f8819f0ca497083b925b21a44180801525da148c3bd83a30ba636ec00f83bf07321df4740909720321d9c4bb80cf169e1c322e9c32925c20ee427945238d220ca4a288d690ef626545ab42ff8d220ca436a402196ae0ca43be869104b616cc010830305fe05fc00a801f0daa0d3e81485ff091900862d986910652096c010911b0b66) (ReplayFast.packedGroup 6 0x2e7c1ad83c5076e2d541e08b35048a0b2458f8b0b05161ab400289eb047e2e8c27c8735040240c45c786d328be151c81a8dc3054e3b9a356cba30ab22e6ca2f8edc89f31cd458581af0386472c5cd84f910e10bce17986af163e0b1c4f58b0b0d5a4612357cb0b231a0edc5aa46ad8a8e2e3a2e3c3c509e61e2a203c7b32ac90d6e1b683ed16ce403c43f88cf000a0d6c4f5437b85922c7a1adcb8f148a0db428c94f117462e7c3e2835b0a8a14cc5c08b9b0c66217c353435b985a0f145b343058a922e3a179c3c517450bae8a18b8e85af5634593405580aa021a120c2350a9e185454587892ced06761799346808f067402380a30cf61f34a18419d848206740238e7f0b66556c5c04241a1fa195c32a8005008e028c01f8b8113c62c5c5bc8f65118e21347c582891c222bfa0cec0050935011e16b8047033a1c9cb408e7f229e110412042d7808e067487e830708721bfc01f837516f60bac5c180e705ae15941e0914316b50bae1e1946885af3b3c7f2869729563eba0ced0fd033906ae3568042833b011c0ce844500763d520cec2d7007e028c0ce81ab1592453c814801515fe2ca470885c718c906ae02380a30872067457481aa85af1c9c8a78241aa7e28e20d5cead1f2a35b40d582a706b6379a0d5c02d1f261f2c37f829f2c1e3be47bf806506ea1de20cec0470dfe028c0ce803f06ea11141bd8f931d5a3e547bf8de7111635b20cec1ab05ae028cb2b95dd229e011c21c86ff1f1e3f7c7668e5d168e00cc18a905b14be300c60394ab265209040ce85bd2b510b5e659898b05ad06ae0d585e5008a339c93090572de604e4b138b4707b2548c49b853100b506ae589957917ed011e357963b0d5e57f401f8047232a0dd405184070812162c2c68013002a1b9c37287c30f9606ac5898ca083570d0418281ab05d60a74619430586820c140f28c3303551b966738889133a1b9459494bd28d11b9e62c904d0f861f2c62d914318711b9618383df11511b766fd8ecb15c20a9c7ec46afabfa1c9a24dc375235a010a051c0a307da51a2051c0a30cca26ec33c86770b5e4674207801516f6126c31493ff0efe1dec67989c516e5126e05185af081e00ec0218015233a19944dd86790cee116c31f931f0bea02e424d897714d1126e5bd884916e5073e24d8e528147028c31e897b12a606340908b7f16b62de451c86490472181c17a40a392f616bc9ac8e411d7618ec31e90d311fe0b4c16c84a5039e028c3728ccb043a2bfc3bf83c50a5a1d841a946ad95b65792350c0a12a711a7600f80a1185119762d586598b523fba295c5b3064513868f881f6894f385c1508f4e886b164c21a4443861a36e2119c233078605ea1b3c7991d6a0d9c19389d08207182c50c408385de0f62040c6ed19ad016ea14896f0a55015e014805a803b409c00e805700b700c46a34057803a3472013c7c312761eaa00ecbb100b601f400e8057195d007602d801d088601f40a98bb1004e2f8c0be8b3d0cb2197453c401d80b601f40a98bb1004e2f8c0408caf003a015c4a3405b97621a74081805b0106483a085c5890b261bb46cd405b80ae016c085924080b7054c02d84a682071a745d8802702061a8402b84e08d3b2ec4013808902061a74350c17b0486258234ec089176250b419f95ef19e2222234bcecf006237fa335c68f243d198e2d9869110e91936426886d0e1902ae2fb863f015618ea325c7130e3233d22e7c7bf059d16663788aae8933122424c4591841e2352289d14715f513e6467928e85a30b440808a1089ab3f2c0388b7116ed120e22391f90d1e34f209ec4a10e8e04f434e446f8b523aa2212c7591b59108e4098c90882b215c812834524ee002c13b43f589aa3e521f9c3290d22006c36b43bf80521f443f98c7e867316fc2de9405113a237a16ec3170e1652aa140c82b10a20aba043c64b010d048630382c707da091c1e183c50ef646841408121130e2c4c289428187da0f0c1dc83c5048e0b1c0e787c70672122c02180a90c0e553c14082d105ba0efc50f846f15310b763828b33163a2d4c5a28b0905160b741b88f1a877f08d421143af930a25446a4897c86730fb41e191a107720f1412382c7039e1f1c1ad8338872316642c7863a86b70fb41ad80428673010c3bd877f022234ac094954f0fb645bc14082d102f60dd41df42819e920eba0e7c7c704ae073c1638247078a1dac65f828112ba2d4420f929f234e54a469541cf87da0ce40e7862d0c0e0f143bd83c3234246745898a8d165210544ed41cf839e16bc31d41cf85a60aec12b87c70c6a167439e89030f8e0b4c15d893d078a1dfc1dc83ef039e3aec2b14387924e1e8a19cc5cf0b2228ca19ac765104507de0fb864d06720cd433b8cf1088e0fcc3cc8390866b0cd42d782f723ca53ec31c917507e6111c23383f5070e32ba1f9c71f0a050e4632681f7008a16bc22d8153066205ec4c783910cee19e4b4383ed03e625841e5810f0572227a1c8ccf507ea0b6219cc64d233a07dc98080450b5e054c19c862b0f4a0cc461f4339808a16bc22d815327962b0c6e98483072233d20fbc64d260201142d7845b02a610fc19c81f710ce10941f994bf0dde4f2c17b8ac309f10fce1f9867909050fce02285af02a60fcc4b983918df60cc41c843f38c72167433b893d06621bca0fbc64d233a)) (q (ReplayFast.packedGroup 6 0x2e845508b99078e090c06d9157203e2cec6929349023909562c585970bee13d2112c6490f7a48f20c6d36b14c9058e30782a71a05057e3e5958e82435a7c7ba40ad88e215a2011c005004601f4112804302424ddc94d80ad0152121c245843f092e434c03e80430a06364c238816302be1bdc1e08a9082c729643688f9682bf04441838b248243008c112807d000a010c09085ad0c95048603e8225008613fc002802325360bdc05680a90c0e121c245843f092e0634869812115221bdc882815e8243091c3e58ac902420edc1e082d111620d4c0418a7c82431bdc07fc3531189008e01182550c0e03fc1d781210f8602b43168635044a001449d8c4b133e1e3c4d982ce81ff089401187c3142e02b431686350ef6312c4448eab0b2a03fa090c7c3044a285c22e81210f421bb437880ff82c657ba011c255044a02b403e8023048e048402190bb0a06121407f4255894602b2011c22500fa010c112850305f21dac3ba877b015a0e3c30d895904aa008c12d83d90f760664792438f8ed61dfc28180ad00fa02a43d08e25087e11fc2458819109e34ac27e83b32a560e3a17cc76b0eea02b43168635044a001437d90691e9253e44d889b522920f241d282f8871f02b403e84970d350d5e27f8726815b00141c880ac82c701f405481632dc2130485d82471ab9058e0548a6702420b3a056c00512a618f405686070242058a112c3ed09421dac3ba80a9000a0e3c2af810d000a0d5c4a984a1071e26c42af853519a61dfc3b582250e3e1bbc2d7863b0bee487c32d85ce86af12841c789b10abe14d4669877f0ed61dd41128357072a009c38f86ef004625fc4e2865a86af12842af80a9000a0d5c496438f8a6a12843b5877501520e5c1c783c9107a1bc42a286350c0e0b3c79683af144215745a54545800a107229ac4a1044a00142518535078e1dd43b583971d0a107438f4535878a1282251c3c515211286002863d09420fb454844a1a602001403e80a91a560fb42d791752675125e00285af26023aec2438d2b1bd110c60de8816844b1dec0028333044910be21784310b265722226c3c30da10f66af483c72de50c4e1f68e4c861708ec2b890af15a90bee7698dbf1d1e3b3c76a9435108e466a157c47b02f5020e1ec808328f108ce1f782d483330c4c18583170899041e0a985af1d76129425184a1033213d408387a10f2653ec2008ce902a617f40128aa905f61c8c2818f8f05aa08cc1e1826f139a294c5318ecd069e47bc57a41b18ba6055208dc11b2ce60f142a2957916bd059e1bf80dc823711c407e40bb8a62568c3c58a89046a14c43c089d90176155c57f851516061de408d8119041203c4a8a8af30f7a0b24584411b846a1904466856e81771e044ec878b0a162a2411a896512d214c458687b3218e231c46488cd109a226485689090c821e5457a881d036214d457f8b0312921acc0b390cf0f121cc493d8a03041206cc05d811b055e2bcc24b918f1601125e24b942b2b6a01343ec42af8d0e489c15745358f6614d49294795960628ac5448b0d218e232485682350a621e7a3c0ca89046a14c40028a2b1612462c46490ad0f022c343ca8af516061e7e0ae912929cd1e560028b090f7a28ac544823502b62c0c35988aa8f0314c40028b09231623248568a2b07862bd456a87808f172a245818779160e06dc11a853122411e061dc8af88ef30574515437786ee3a6a3b4c0f915091d8e3548af6892b322c24a425984b229fa30cc88508e656d2162c0eb0412424c16242efaab603720f0c2ef03c2183c1868618894f30c425382a3054e376a3b0cfef1f8e3b543798e048e8f04c41a289f08e5f1f04567470d83ea112e2258042882b0c3420a46138912184a379c47711e10e1e3b78386824300140904361899a0d82373c5a910f11b962d1879482a3093c0a8464d8f3219322cdc12321d513e62cd84f88d3b004c34e449980821262052c0a512cd08462d994ea82ef08440bb42138446084a202c769080901fe1c6807e8d5f093c6cc40cd88ee03322aec5930ab90636002818c8d5b0a943fc464d8f22294231bc7c30f01186e31a8a408b8f11c44bc44f98b1a1e7a225c1231355084e1098a2c87bf4794879435d87be0d74225430387e20f141e083b7128a0c0c33b858d29f5113618683191c45110e4448dea880f3934758831b1f4d0c2e7328f7506160c4a1cec68b16090dee99b96e686b718dc00281530b5a4c7c31f8a4d27250c16274894085e7249caf1426987da36ea0f0c7fd05de110c6e440dd961603741348ae717462a8c1798b9f000a27ac22690c70412078446442f384d22e8c06e8aa304822c2a134c0dd15460c1413442eb817a45ec8b0920084d30bac1348b9f01ba2a8c17988d323150bce440918907722d9a175c26917d60374551823516aa06d45c78549148a0574891428b8fd242bc8c54269800a27ac06e8aa3046a2c2c05e8269170215348828b670ade233432082c923be2c7a134c00513d603745518b0b017a484c5c492010c8221f43fd80f324b22d9c1dc8b550c9a0dea06ec0dd16ce171c1758ba281bb03745c08b0b076e0f145aa8ba30f66186c2a592a31246233c522823b080d037658582f3173e00144f583c505920edc1e0823f17462c7c5aa8b3505160d6c05880dd25b609a48ef87fb10da5bf41ce435b85e6) (q (ReplayFast.packedGroup 6 0x362c699809520261c6c2d582651072230c3fb880d106222140ec80c71cf2359434d850b08a615543ab8f1885b710fc5b741e59a8e009c6b680b90b5e57b421f8439002e121c23f84711b2200c42d5831704ca20c441b888511ea07946bd8d791aea1c2c04a93290b02160c22b93790a761ada0f2c03105ba363205cc01709163472055c50b08a1005e01f82db002e02ac81b80b9031502ae00b82db014600fc2d78d8b1a3a11d40558d7e802f43f4013919d002e02e47688ed51d963ab44138e28802f02e41ba919d04ba0c142d7840f0026005c01f83b303ca02ac1e541e58b5e009c47f89b926ea22e4339925d071607941f082c914b61dfc7d043cb807e467418280a30b5e009c1e5877f27fe21221d9c5af014602ac1d9434b86963982182c3e3233a0dd401391a508720c1433280b905b646740138d0d03d90c1601685a504ba2c4c44188330fae4dbc2bb8f7f0e163ed205cc5af081e005400b80b907ca4dec98f84c71c820c121f2c0b90b5e103c00b80150f8a18a433b870f138a1cfc67940b98b5e103c00b80150c7a4d6420e877501710f8e08d80a287b3169411485830d750f3e21d8a7287970ecc70a8fa11cea3d347fa9009034a0a8448743b3876611d47048db106c238721d9cfd11cb20d847e443af86820ed497e43ab9f5a3db47e98fe31e160c34b4f439f8e4e556c0418b34872f37c47d984771f510df662384948033006400980868417363c6a382a705464bd468e41db9f2a3ab420982a70142379a071c04101c506f677f80768353500c5f240e79606039c54d89e5023a46d40d480e707861ba20d4c0e71536039c51e87df13ca06f408e8a3d29e2232c46488cd102a42b432081a9249e02f458141a98412082c0d4811303b5039e4f28a3d046e0edc1e2811d16062e441be8615230a49c40738b8b231e5a345c24395a31a2c6a1c8cb5f147a27940a987c110d2533c06e838b0ca2577c4b88b8501e651bc1cf84f30a290e36013804286ab0c6c1e6434b9da23fb47eb83611fc90cd684a8334840f3c4c76a8fed097636420fbc4e7085d06b612682531d4106767028ec91b7d040e7148da91cc2560c71d4027833a0d546d08665004e040c18381f71d6e081c0d680a3087e00fc08d8d731f5e37fc6c58ecf1fca03042b341ad86da0d2c08d8a3913c62dac0d6946f1eca2d6c1c680dc86970c1c6c58ecf1fca41742d288330fae0dd4197cfe501c20cba103c1f71d6e040c18383551b42199401381530c5618c41038d8b1d9e3f9482e85a5106220cc81287d709160d2c2658ea512820d4c43b926928963c321a5c439087e0cbe9b78fae840f0fb4103863303ee0d5433b8679059e0e5419784e1087e122c28186e9284625341a5432f83ee1424103c63302060e340fb946b004e273c33b871f0e5a0db43039035112d07de08183550cf2009c0a981f707123f7408d80a30c5618c4197933e83ef0fb41aa80dd03ee3f7408d8103060e3684013836d08ce389c1ca8343286218cc57b8ecd1b123f8c01686a90916238c6fe831f066202f47b6866d1cb907de1998103a076040c33b867903ee249c38a84692e0507de39093e6820707dc980810307222504013808906aa19dc33c8da102a60db41f6820707560f2c17888e321320d4c26a843283ef1424081d03b0cf219dc2d78397075e10fc1aa8da106da1c7c38b85f503ee0ecc39d893d0d2a1d0c1f68b7302050ece33b89b50c7e34ec1a593e683ef467431981f6875f249c9cf439786aa0ebc3198396875f16bc33c802702a60ebc3158991267e29647f143af86aa0e5e051811b1fb90e4638b961b0a0d0d5633b83970efe19e422d85af090e0d544cb85f50dde0e421cbc77f0cf2144422d85af090e0d544cb85f50df60e464e3884886ab16bc8a6419d87da0b64013c10d033a008c1f68467015200146958d25125a08541218355063e16bc1cb87750ed6009c9998390872f381c1e7419d87da119c054810d072e38941678d2b033a16bc5a5439787da04342338aaa821b008c9784027859e0aa40c2802702190e4649689bd02190e3e3a784ec86170f1418582d886570f8c15384648617054c195830b0cae377a195c1530ed219dc103430b89f618bc31486b085f3113c6c542d18ce619ea138c5b506563ee205bcde5016e3dca12dc21d042a260a103c62f0c52549c4da41e395ea2c0c586856d15f106be07c8990823b2c2452181e3035e2ccc5c6851911a622049358b65119242b408e89e90ada081c5a983b7154106be0f1811d13d206bc1e083b5154221bc5a981b522e1081e2a980bd2995078e0d78ba103c62a845c68549023a27a41dc8b5310de2eda0f1c11d0f3906be16c811d96120b44550825b1742153c17c811d215a232438282d1154208bc12d91db17410476168811d16ca0ed45538b33058e1c14550822f04b62e84123924704e2078c10381af173202c43a583ed07e2557420f80dd218e54244658371102a2d140d486f10cea0da217cc11d16ca0b1c58e825b17420b44550870516a606d4943887110421e145c642d1823a2d941db825b16a60f045998ba10ada2e3212dc705047604745b283c316662c245c683c5154215241dc8b5329fe0c2c0da881b0f0621b48e582c7163904765c6811d225a2a8208ec11d09e6450c5d0411d87ca261461685310236151c2a4853316fe) (ReplayFast.packedGroup 6 0x1140be812b03a2179400e8f091fae33bc7b58dfb1faa1a14188803108f23f3c153875904be4ecc41880030af636b435686ab00120d2481286670bd21e3472a885521990076022817d0256263c2f2804f003a3bd46e88f0d062200c401bc4cd1919007634183fd0b5607440d6801d08e200dc7f28dff1ede1a5c6fa85c11f9e0c44418825f10ae235464c800921b2179c79d839918e900de34f84cd0eb2029c0ce92b7005a00dc68e40a78eb2133434180311f9e0a9c6d692b7106220dc2bd83110fa6228447a8f7109721ad4247849d0bb6106c7ad401d8d06011437e9195081e0dd454084390b160df424f846d1c22016c3cc95f70dfe0074630829f099a38042328d8c809f074434f848d14d6013c379819d1bfe14342668c12809f3d8c7e08311099a5b746004007864206b419885e5004e1a7c7ef8f0b1eda3b347f08c870b4617048a58fd307fa1a1434f8fdd167e1d643928671256e3efc4828031114223546fe93ab0bce1204587400180020c9c8354001808a00040fc93950d3e4f6419d830707ca06b401f930109121204003804f1f263c3c7b88fd71f860d142668104809f029c0278ef51ed63dcc7248f62814f3be47c68f951c923e22027c5a30e16013c7848f05099a15f4302404f8e16168c20a841d120a1d643028fd8800f06b47868f911fca3dbc52a8fd51fce3f042e0868507fa20942f5939680031a7c02280010bca224c0418007035a3dc477a8f571d4237947b585a30e16170401883fd0d06515c70c888704ca10e44188bdf11aa18247b940078d3e011444980830bca094c342800719aa3be47568de71f263e342e085ab00620ff409b826501864ecc41888352bda46545ef834710ae2354477858b08e23e5486c85ed0bd60a9c1cc8f1f1f1231d423e8009009e3e440eb825e800f1a7c0228893073e179418680cd0e16029c59a96a1000e374401880c3019103367688f0f1c023f5c1a28d44814f0c34022870b166a5a8400388931d05001e186962280031a7c0a68307067606b40008ead1da23a0c7508dc71bc21c2c2d184150b820d1421c841d10d62384482919517be58941c283830bba4ad476982390c121d6436c8ecf10f611f44568ec509ae0fec9cb882480030c1c05380010062379c6e88de51c020d14003883f04ed029e2d5830704ca20cc3eb80a71ee23bd47ab8de5170e10e48ca8bdf08e23dcc1538ab30eb23dbc23e80cd1ec5029e18385ab04ca20c419d869f008a05440b284390186111409f84750722162c2c6858f0b5e43bc1098f4906ae03749ca81fd078211eca189113014e12b20b2c685060e16ac132883511de46545ef847101923be46f38f931f2a170415389b71f1211f47c8857b0eb2466c58c8f1f0bb62ff41de8bcc81932f7c8ca85ab04ca20c442b902501923c3c1a288252abe3f5c4058fb0819311c434285ab04ca20dc47a88390fee20c4385841526f2386465e8dd11e221d6415387550ea211bc786866708fa3c144db8ab5067203220a8cfdf1e1610547c740c38b56099441c87ef1062215c0d6869f08720eac06183e5087e3bfc0de8075046e05440b28f0f104a3f5a0b2d43d097d054634285ab04ca20c442b90250fa63be47bf8de71f1a3e4ca2b8151083634840b28bd510c61c0438387371a710eae220844507563e3a23ad5ed228210e41c8931725763eb47ef82dd1f1d0e4634f804507ca202c1c88d8d1ade35b21c8c3070b561a7c77f908d02224e541e083c705b2110c1c8876301b911a62d58e4504c9030e6b68d511aca351c0618d8688cb169c35a939b121a3a3c41d8ad088bb0ae415d82b3004e38441f68041137e51cc8b2874909f64cec79189c088a757743318bfe88a30b3c168c7cd05a1113e4bb804288770cfc4c8443586624f62107c61f041e1772217c7030e121c2c823441f81264894a1a441d8d0a10549c444079a8e0a9c6c743e58e4e0bba1f1c54124990f865e2840c87b31e3c2d68ac487971dec4c843b384ba0ecc09a8017076600a404a85ab04ca20cc3eb86e5002e121c23885af079657b4a438b731ca6004400a84e7086a131a1e5c70b0b56099441987d70dca20c44428439087e08a47d785810b06115c29d8e18876700a42d5826510661f5c41887d3012a121c23885af004e3934af68439087e3dfc7c992cd1f0e1b84383802904ca20e441987d70fde20c43e9824d004e181c7bf8f9119aa0134748834d259a4c849b7890702261c440c48eb3120104d600b8471012a02e401485ab04ca20cc3eb883711ea20c444285af0c0e04d49bc870b0b0a160c33f868107b217741b7845508721ec432495ed193647ea09ac0170b5604d4730834f88e2121c23f85af008a57b40118153272a07445728e8b09d60a8479e857f08f504d605c80290b56099441b88f5106222844428095002e121c23885af1cc257b421c843f19f63f947eb8fb10a1a12bc68d86050d06013422984b3026a17bc384890709b902e62d792bb01710c5e0138c632b060d3c20340c7887e07da05ccd91002e079424380b91a66134c6c540b9802e0794013871b1a8e02e4243847f018e0c5c6998d8b0ee6361a18bcd831a620d846c040c7802e122c0f29013004e1c6c6a385ab04ca20e405c848708fe11c40638d831a62076473c8c9f1ac60a8434d8d57103217e448c8786860b0e8c3c340c7804e))))) (q (q (q (ReplayFast.packedGroup 6 0x56f49808151088a07948f8843f0872095c0228307064e04e409a813b1d1e17e40b84135ab7a4c0400b91f1029a16ac0be8f931c023f947e18135069e35c20bec5ab005a099441987d7002e05f41d98fa90dca3e220becdef1f0e37c209ccfb51daa3fb47ba8e051f8e01342df802d20ba025441882930fa63f6c965939509b62b92067c01708e24c04067813b0b5600b409c82650a1620c444293091f863ea416e8f88827706b47568dc71d723b44762870b07f216fc2d185f111ad04e62d5802d04ca20e43fb81391bde37c4a558e0082730a843a292dc819f005c79e8dd71d1e0ecc799405b800204fc0a8843f088a10e4022805b060e0cec19386bf027236447cb8fb51daa3fb432c8fef1eea38146fb80a7005a417474885bf152a0de441888391066033c3e987ef0fae3f6c44d939503a21bca09cc05b064e0cec0d68151087e111421c81391a6a3ab46e38eb91da2351c769870b0dca0fe42df88d711c232642f381711d1d04e60a8805b0d7e0c9c19d8307087e111421c8045029a04e409d8e11056605dc25a926902e2162c8a0848d03fa43849ca82970a5e0ef42b04179880e34720b8c5d712320eec870413b8cba09cc1308831107220cc3e988570fde1f5c09d8a951bde1c2c0188f951ada3d5c7bf9321294a1a1411b853f136e56ec44d413b835a3fac6c68fb11ee2409c1fc868511aa26dc2f68fc317ae3cf209cc65d064e0cec18385b90b0604e409d8261118a20c40fe885702f204ac0be85bf02e23dc20bec17902563d6c0b8c2e50686262209dcded0b7e55a47d94139867604e46f68e110b7e0acc25a8fb31f52089c6f841398b02197419d830704c220c441988570fae04ec006812b02f207441e385c70272097c7008d1d0dca37c209dc5830b720c9c183813b016e0b941a18989078e171a09dc5b90b020c9c19d8307027204ec1a1898903d207cc1e08061123e28a415c84ff134d05967658dc71d723b446a382fb1da6133402681710eb21f7209dc13b1b1e3b4caa38f72827736543ac862511d623cc42b883b24ee284c75041399f2a3e5c6f384251d59029e6c88fb51daa0f3c7f6405b887e016c2f2817b24c24d2409c891d0a0649cc27e87910f320ae465b405b808a41ac0a8843f088a05ec930813b03e604e448e962700b61624205405b83f201148a585e504ae339c02d920722821234053826f010629f407f415184ae01142d9833f07e6085c0a8871902f6498409d898f26d207cc07c8139159a0a1c36b4151867e16cc12b8217087e11140228eae827f00040a88441027d054600083e50b660cfc1f98f6d067a17947e984471b123e3c7ef8ecd005a0c24441883110ae1b2cadd413f80b2111a090c21d226e268a082c5a3257258da066cdf7082e07e4135808a8187009c1f240b58ea2411a049c5a11da5001e2208042800301140009031000e030c0498f0f1df23c4c74185b3257a355419f8ad7065a354421c943d1dea0c244b68229042e1bfc1b286d08127001c81880b51aaa3fb435f8d552bda167c7cb8ed5232a11c45ef8fef0b1605347028df71f9e20c4812885701263d0406483990746020c7ba83451562002c17040c984b21ae414e40939f9e20d447788390fee20c481e80310bda30bc0498be9051e4b744b586e702221cd41548231036a199433482d529aa039a05ac0c3000e40c40228439088a10fc0648ead1daa3b446a38eb90b660cfc8a78ae3065a17042388ecb1d421a2409b83452496178c42084df10b60ba41cc8eb907f2012c12780b527b236fc1df8093012a3a3c5fe8ec4816b3ae41fc8cb1016a00a49ec8dbe816b17041a2924b10861fbc02586af037a01d407680b50372069c8fe40c9818610fc003804501923fb47c98fb10b660cfc571832d1fae14847b840c9818610fc2228439000e40c42d280c91b223ed4025802d019a0c1c103908d20de0f32066cf970bca41ac7ed808302410326061843f088a001c02285b3067e2b8c19680c91b0e35b46b285211aed03262d9804501860cb419f85c12062001c21f8439029a00b406480cd020a329406e87130e3205ec4c793d9149606bc7084105867e16940a686ff06e64e3c36a8f7f0ef61dc4345835f0826076c52540cd805a0cfc2e085a5087e10e4101924b0dfe210c812938f0fde20c43bd8771037a212c1ee837f0826076c33940c9805a012c2e085a512da08a410c908d079a085c3db823706ca188c59040c3800e40c40228fdf1e163e3c7668fe31aaa0cfc2f2832d1fa63db418483452d3e56ec7d68859088240ac9898d88800f40c40038fdf1e163b347f18d55087217040138fe106620fb421a84671bfa3624153824a800f0cc4013817b24c207440fc891d003a001c50a8760800f0c8419885e5004e33c400e8d911e263fbc0038f40803b33c41f68331008a35549d6871d15ae120a003c5ed035a3fb47ed8ed52d7236542e08ad307fa4a02000c04500024f6c19885e5004e1a7c0228321035a001c9eb817b02fa04ec0e881f9123a00747508dc71da23a0c6df8ecb1da634d476785c108f20ff426687590e4a3b14061850b014e38442b58e8e814f029c89f40c3a81e4eaa053c49d038d013e30886bc803b01140be812b02f607e42ad85e5004e0db40a6801d1e223fac7ec8fe71ee6380c2668311006211a453093b30e0e0d1ca32401d8b56) (ReplayFast.packedGroup 6 0x4b3caf6805b08fe004431595f10d2a087410a82230b3a01bc326836908560e9c4528c96819f10fc053c02715b6010a027c027000a18cc24d401f880218cc013804f0886007a027c205014d007e0678445003e013a067c6330c5600140a980271972013c00f8039014e0bba027c633009e121c8698027006e0374008955b0d361114057899b03d902be01b8b72803f19dc243863308b619e427c8699009e2064200848b0c5618c40028153004e010c869843f003e033c8cf81c314d61e641098a072dd212f407f80af11f20094122810881ff085416083670241007e48c829d0392007c26381ca819f10fc01386e901fd029e2d783f30876001a037c59d09ea17343a04063857628ea00ecbdf000f009c0038341014e018c008802700de029c054811125e2001c1a0801d0b5e181c238862d019e2cd46258185134226344a781031686068c5e040cf8022009c05381cd000e0d0400e86ff193a11c403780a90222029c9788007019e009c6f740cf9da20c5c79e406f8022029c0e692f10e9e009c0038341003a16bc0a9806f019e121c3168c4b17622cd46f7839b03ae176c7688fe51fda3dc473084d303b205ba0ebc9ff24622c22067c0a7234901be05380110f3a18cc03740a783ae3aec0118153087200440138007068200742d781e9088a005c21f84870c5a041c05c80a705a60aa40f984db0f4a186c6a182b7189a033c2698b2c83e7004401181e9000e009c00b81530b5e18b4625850283d3009c0038341073d075e0118011004e001c3198017093635f2008c027000e0d040d58011088a0e7a008c0110356009c0038341003a075c02140a7814e39920ebc43f002e009c2218027166e02e45968a59071e029e7cb81a5014d06ae00881ab000a009c0038341003a0b5c05c41ab800a01ee0138e4280df009c003834100c7016c1cf40118c7a122c24385af279645d497d8027000e0d0400e8bed14fa0d4c57a40078b5e009c008802302a6018c75d878f0ef64ddc31e94fb279625dc243848b0802314c03780070cd6111c1ef8c8900460b4a037c02700c600440eb877b004618f4200848b090e1e3c2d794fb26ee25dc9e581ab1d76054c34f8607142e01ec3d687cb0822110421388671022381c116953f03d229bc505806f14e907a63da878905ea30d20ebc01100c61dec3c7802302a616bc013838126ee53ec12a8977000d06ae008806300465a643bd801100c61e3c75d802302a616bc013860726ee18f4a7d93cb12ee122c20081ab142e01ec3d687cb0822311462a806f141906ae0318011004618f42458ebb0802009c9bb81530b5e4f2c62984870f1e53ec4bb80070cd6111c1ef88ae810350f499440638022008c0a985af0cee018c21f81ab009e19dc33c892706b61a640408977090e264434f88772602181c3968203139e1d74a3541ab804e352c314833480c700442d780270356008c0a980270c5618cc65c804e802307a40eb86770cf229a4967877b07964af48ea801100261c4c52581f3055a081c164806304fd081e00294a728d621a42a380e083e7001497886070406083417882c103e5080e1da83c1184a07ce374835283d31dec0eb86790cee249c0028153004e57f43158cb906d507960028e42839b009c31981cd00b6010a0ebc5af004e44743bd878f29f6113c9bb401d804e00740cc830703ae1ca200ec01d17bd075e0028153060e009c33b867903ca249c0eb838b274d0796013808283af19e433b830707b9071672f8fe91d9e3f542d58422835f0714730419188fa07ec06286dc82fb12d479e41758b461a0c1fe824d0636573c1d8842310621824a7741718b46134409986830636573c1d8868d084620c441987af03361c0445087d72c2612dc2ef873309ca16ec45b4165ad4209d202ac03b00a904fe2388069027e0dd41cb815183f623da09fc4712c5a07ec0628fd2827b04748a38a92827711f47e241399cc63f641b08fe6826f36fc76984791d9d04d696781fb1b1e11dc6bf410f9f6636d478840cd95e21d6a064c9250c2a358204ec4eb045602742cb8dca816f295c525405d8bb6037202dd5fd002d016680d827b0cae054c28085092dea170c3a482f32b1d013e2d786cf073a4dda022c13705cd00de000801d1aaa011401b83e4808b1afcaf68589006e011402e80592afa25bc0bd90e1009d01669f995ed0b16465402281f312c207a40f98061008a07f4a469485290e355412b83bb078e05d4064919108c23844ac58bf901fd013e0c88284806f0cc40bd95ed24c2162402e891c803b000402d8059003a111c2e8833100ba51c4157401d803a0cc4930812b02f607e44c7843f27ae0c842f2805927de009c1b68439008a053401b8d911f6a3b547f68659019a0d7a01bc1d127de009c01b8cad033a00a40278d351da63b3c3ac84790d5a21dc747404f86223dbc05b8f730eb236b42a885e70bae3c7201bc43f27de009c21c8273009e00dc6c382f91b1634742668bfa806f009c32e8273005a172c41c88370fde23d401b804d021e4d448468f711fca3f5c11b93b30a7e181201bcfb31f5e00dc7d5410f805a0884a55404f835a10fc21c8d351b8e3ae47508ed11da63b3c76583f90b7e1d6439284cd009e059202dc001027e016cade80230b5e054421f8257008a04d42f2817b24c2263c09e81f3123a0ae408741359b0a)) (q (ReplayFast.packedGroup 6 0x34dc06e8a0f2ab5011e00890d3008a199400a806f00e637b400f84b510ee029c12785c1006e011c05c8ed31d8a16841fd85eb2c3e238446a867d00220a6c00282cf02c20b4443a83ff20c902e600886650b4a0a9c1bd8e62814f30547414073802219940398ed11fd62e742f584b51f8501ce03985a50062212c41a883311de1f5cb0f85df0b0216e431091a71e2101ce76985a100e623b43eb936f15b63ae2039ced320ea12d4762406fa1a601140088665002a384403980311da201bc747407380e63a3c79f8f3d0b4a212c9a08b9c80e701bc76882951fd501be0378ed31d4616e42e091a71d0501be2d28e3d106a20cc47787d720e24dbcb0f810e809f34ec022d0d3002f004416480450cae13ec027801500de389c06e8ded0e1637dca358e110566001401b80170da616cc1dd81a910d20a64512837680df007c6b0404f8cae004427d804505920db46b0801101ba0db44928897275e1aa46fb404580221d2200fce471f29005e0088e1110ee274c00b85b30351005e00280150dd2005c05e88dd1525005e88289de802b37f401b8da9002e16cc95e8e011a3a007c6df85a5002a37c4176804d269a379c1918de5061e04c40224015803e36fc6d48017257a347470085b315ae10fc1ba80150f2e37ec099804f1bce0c8c6f2830f008a030c02584cf1ba237fc23e96f4809f36a400b8ad7002a1e5c6fd813306ea11c421f804f1c06380400f8dbf0b4a4af468e806f062a5b9c0d28aed008a20c441c8dff0012012c44287ef014e37446fc958b0bd659d2027cda9002e007c2d9804e803f36a419e801780de005c6df80391a3a521421f8df127de381470085a31bce37bc974401784ba380400b8073060e41ac64240179c0a007c12e819d002d01ce7028e01003e005e00b80371b51007e21c80371b52324441888a1063616ac41b88f510e637ec00f80b909ce0bb40398eb71c0502e6648883711ea0c6c2d591091bca4ef495a4073803e10e401b8da9192220c4450831b0b5620dc47a88731bf637c417683f90b7e58ec23880731bf211f46ff875908420dbc2c285db0a4501ce95d858d042658ec2388607110a16ac12684490bd6123446a868519e2379434d850b0a364c245278dd7010a0c1200fc439006e36a4648883111420c6c2d5883711ea21cc6fd824d09a637fc0fd92cf1bf2380c1fd85eb00e60bb400f84712c7501ce61584e71ba244242e091e71bc9007e21c80371b52134c6ff92cf1c06324441888a100de0c6c2d5883711ea21cc6fd81fb1bf217ac1fd825d049a37c417685bf19e2235425486851c2237941d188770f0d005e7028dfd003e13442698dfb1bfe01cc7018487002d007e702806f110620cc3eb88310fa6169412e80b91be2007ca55936f004e380c6788d1d02ea16942c38e91259a0d340d0928301e646cc45a40b985b637f2039c06f110620c42d2824d09a637fc0fd8df907f617ac05c8df1185637442e08073121502e644188310b4a09342df94ab00e71a8c46a404580de220c41c87ef1062169403485b3018601cc6f383231bca032c03b908d0342066c05c8857191e011414981b901da47f2065c71d08720bb48ea80150f2e37ec26794e91bfd01ce061806f110620c42d28069049a06949a691cd00e610e417691d5002a1e5c6fd83fd099e1f4407681b318cd030e07f8dfd00de16cc70085a511064b4c96388311bce22841918de50186142c9d580b9817237ea061c5b31c024b4c6f383231bca009c701871d00de220c41888a10b4a4b1c0cd81d5045e20ec12680c31bf20fec2f580cb002a59646fd92c10d12136c41785050b7e10fc6f840cb87f638041268c8f15ae37c40268e9100a2426c8fe40c3819e01bc700844901ea220c41887d30186032a067c133026237ec34d8de48197380407d8d1d259a4b4c6f88de71bfa10fc06540c389b6033c06180ff9a3a03ee95e8dfc81eb169470040cf825604cc9b58dfa818700cc13288330fae136c2d9824d10ae1f4c64781d5258e08bc0c481a51bfa379c38e832325e638042828de51bf610e421f804507fa37c40da834d26de03d416f40b9834a37f46f383330e3a0842053c47d2bfa283c21c8d1d1bfa4d441ba8df08147004431e407b8ef6004463b406f829a2ec401580391a3901961ed8280809f0fcc0034011809e004440f96868023013c0028153004e004403285ad00f632e431595e500dd01ee008802703ca0044032807b0c6616b402795e480f7019433c867701f501be002801100f5019606180119d6e004200fcde71be238046df82dd1c090046008801e80b300dc0e78d32802310e40278665004e010c33c86770b5e073497890d300b64b3caf6801120261a5434c85b901c23e8c17684e300b22dd42d58887017239840d2831503b2134c0b58c9080b316bc1f9401f809e0014013804321a6016400f80a3002e467408d85f31f22397c7f28faf1b163b3c4c08315079d016633b867921a616bc00281cd25e24b3caf681ab0d2a278402c842928460b0411e83c1048a264a02ccb7716da03cc02c82c90f5208fc2a1405996ee47dc5ac404f814e10fc33c8677014e009c02c805b0c5616bcaf6848708fe031c1f5804f21a606ac34a86990b920eb4294874c80b3033c0378027014e01942e88283000a0162037c655019e19e402780a7000a054c01390d30b5e) (q (ReplayFast.packedGroup 6 0x23345838687251e4a3466340458052003c03590d3000a1994024888f00be0a8c2f68069060e4f640224069815a4c4202fc00f00d6001433280370522017a024c049005201cc86980370b620044542800f00d6024c8b280050cca0104447805f054617b413184ab106220cc17c903d0fae51ccb4d961f0bbe15dc29684710b76038c01f808d1fba0604aac828f12be506c4b1405f9c763d0479d8f330bd611cc29140498052001421c888f01722f3c01b90d30b62003c035801101261994024805f1ab63f1c7f48d911d3e11ccb4d405f8636324441a88ef00d21d64210805f0b0a0a8c30e84731e6501a679d877708e200fc7ee405f863603a42c284208093434c2d8800f00d600443328e650bf6395c72f85eb01d1011669d8b128053004401480a108a100a6007806b0022434c0498665002a011c1538e3d106a20cc47787d70db600a42ef80370b02188425a8e571afe00be0278048805312d400784390cca0044869809300d600541538e3d106a23bc36d804722ca35fc7df85671f5205dc1538011000a19941ba8471091a2e742bc85e70e9e2b7402f400f80d60044869809322ca00143328069002a01140238d470052003c21c84e31d9a0dd423880851d8a123404a85eb005e05dc03688eb0c3a1d3c02f8a3121b5017e47d80c700be13bc29781f10ac101b61ba8471110a1154247958b018e50747418ecb0746012c1498ea0805f01ac86980851d8a17ac0348015012a0fec0238d47001e3b3400884e306ea11c401b8e290052011404986651c223a3c83a836303be0944475806d022a074c017903d110a585c58d827d08ae11540968131264a21c484f4085a1a601a4023800f09c6351c766837508e200dc71480150052011403580110126199423e84b5187a38444ad8e8e801f434c01b8e2900d200540238d470052011400880930cca003c09b8dcf012e07ec4708ecb07fa04cc25a8e8f2c2e01340258084801f434c01b8e2900d200540238d470052011403580110126199404b88e111d2239444288ef20e23a3c43b84b51d063b14127804b19820364a4787b907f602542f58455001e045408981870c9e04bc0324097a6de587c042ceb91b6a3a0a034d0d300d200dc714406980d201ce002829080d3434c7678073002216cc034868f10ea581a034d0d31d9e01ac002888f1d8a11cc2f58073008201a400880930cca3b2c26780850c3a1d3c04b88e126de587c75c8e8315ae338204bc50d21a6004444288a12612115c9e28e8f011a3a8416883292111021647588ed11421f5c6728cec80e701a4035801121a6024c00286651daa1d644478ec50bd611cc039861d1d96145c47540738eb217ac239861d11da1f5c9b7961f1d723a0c6158ecc80d301ac00890d3012645940028665087201a444780371d9a3b147148375179e3b042f584711d9e3b543ac861d11d622846358ecb09ce48642c6921e80d310e403590d300220a6c8b2800509c6223c03480372d0e38a47668cf1007e4af45e783e31d5a01cc76a8ecf2a061d64385827918de28741e0872f1e3101ae86980111da600440908011010a363c035810f0b4a097407a80971e210216035801102123e54087825d000a111495e8085006e347c5898de31e2101ae00881091f2a043c2d280050cca10e401b8e63006601ac6c792bd010a3fbc37c8f1080d7004412e81091f2a169401b80cb10721fdc7318315021e01a40d293430182005403580be8183004401b8e630182043a05fc37508e200cc06781d91fce11f47e2851d00da04ec0998131017d04262d280110cca33c46c7802d029a4d0c084804500d636d44258f11106220cc2e090250fae492c2ee83430dfe14420abc30f06363dcc2958fee827711c406781d91fce2e9409d41098022053401b8e63021e33c46c780c18b4a04240608f10829b00440878cf11b1e16940a68f11012e04820a6c011021e33c46c7825d01ea048601b8e62821f00447f040f58022024c769810f1fde001433280f51f66159c026934d1f2a117469d40f5887e1cac07a8ec100d62972087c0111a02199464888330fae4dbc7d9817118563f62084c06908724d0cb638fd90c263b047f383611fdd03060088069005619942e0809708724d0c3098ec11fce3fbc18d836115063f6437f84e70a0d025e2e08011005619941bd83cd01b20d547ca83070686055c7f7406b80220054153806b009e3e52035c01121a637b400890d3008e05e401b8015054e398c0d283150052024cb7383cf10723ecc4068fe100d602f404b879b017f3f6456c8f7280d70054153801121a600dc7318315008e05e40d283cf2dce20e43f780452222043a024c471008e434c00a80110cca053402481a52a7e3ab400f83750ace3dfa024c015005200448698093008a19943dc806b11ce23a43f7883b264201dc03c80490182212c74191451d7101ae238801121a6024c332857726de1bfc0358eb906ea3b32035c093002a01ac00f80c1123501ae0a680151c623c0c05f806b060e0c5458983f521ae3e4207fcdb506ea3c2a07dc011035e3fb433185b32bba0bfa07ac0110e56562caef8e7a81db00443328e6320e238ea067d44504cd011e02780468127169404940cb9da6234473140c3841e2352023c047017310e473840738f921b12037c5eb0bda05f47e14047808e11c4008829b2c76) (ReplayFast.packedGroup 6 0x3ab46b6802d1f26212c418902500863e8c1ba8471006e011402e9313101e0d0c15482cf048e1f2c03987131d82005409481e700bd01ce16787cb19ce1c8cac78b13135e1bac5758af480e33be4038806f0dfe013c6b681111d5a5294016884b0b4a24c47bf8ca5106217442c0903d000a5b0c7708f1e80df013c6b68111058e1f2c2928db5067a01bc7bf40719df2013c6b681111c4e0b1c6da8f7f21a601bea528eac80d718242c8404f99e2013a034c4210b0a148a02fc1111f2a3ab47c98f1f0b4230ba027c04f00fa2eec56d812700aa017c10d803b0246521c964911d24361c9c2c6848d07d25a5a02fc21b00764b2439396970a360f82027c07d0a12013c022805d1fbd011e023804f80fa33c40918127007600e400c8bbb27e6021c57e8055003e013c2cc828d108a03743f68402808f01a4035805f1ada434c6a3831500de082c0bc8047008221dc038804f164e16644a18e7a80e3434c035806f008e21dc6a880451b1e18546a3803300be35b418a956f10624094021843f1b1a35dc0408d212abe1bfc1548343059e113410f406fa1a6351c019805f1ada0c540218afd14562bd421f8d8d1aee52ac16e86ff28ce36446a685b306520b1c1e186f50d9d01ae8698023015204342198afc80bf0fb402f8069806e34ca02fc2cf0552061408080271b1e001402f8d9110be0ccc3f0851f08c5017e0138d8f21a6351c022831b192220dc47a805f0c2a05e402384991b16134c1b786710dfe43d46b2405fa1a6351c648883110ae0c6c57d8a2b15ea0c7c6b28131135249da027cafd008a1714027912e803f005400f80a91781013e16383b507862c545a6918d16ed01263fa9312808f55dc6c74045800a047201ec0d701a100c6006808d20e6037a017c19912ee4d2a00bc3a30041003e007802f0062005c0088feb21a63b4421a8e611a2a1b0caee84fb0b5200143328291111e1a847f28a971f8607442f585231fda03ec2d992ff19023f5a018c04f005f005c869800f002237b4017801721a6003c008829b1a2a3e4c36180a12bba0b4448a8041155d00be00b90d3001e004443b8d14802f005c01782c9007a0db46384017802200bc32b84fb21a6005c8b280311a0e2fe457f8a890902532201ec011005e1d24164800f1a9a3e4a017c011001e3fac69d8f93005e00c4037800f21a63b440088feb0cca4c445ce8307062a00549ec8e60806300440078feb03d600440078feb000a11e44478e00805f003c7f290d31da23e4c05d82cf078207f457a83151cc100a63e28005002235aa007c00f002200a486980170cae13ec1649165000a0104447829100da2bec5fc9104801f00bc00880290cae13ec3a490d3002e003c0358093000a0a8c4478031056617ec02f82910b6601cc04a92ff2dbe07446408f3680630014008802921a6005c32b869d01c601041d087490592054c01883ff007a2704ae381950a061c3201ed0d30052005c0208011000a51cc447806b001e0a8c017865709f61d2411182b5226e017c0a586ce8063434c0148017008200140088657074207d4a39869d111e01ac00782a30e920b24018822b056a3b0402f403182a6571c0ca846a805f0044014865709f6434c00b82c922ca07e401e8005220236741fb4029806e003c022801121a600a470880470cca0124238802f1a66159c72983751cb900be022801500d6012423c84710cca00448698093005238440078e3d106a23bc36d88330fae20c481e8031008e01a4255807117d250d41eb8735005e35fc6c581fb1b0e0ff4099961701ee031421c961f0bbe15dc2dd85bd0f5e4bba017c06b008a0054007801121a6024c0148e111c7a20c481e804900e22fa41eb943500d211c441987d7106a23bc12686650ace00bc042836d012e0dd407f962d09e2170415581fb01860ff47e940978872011400a806b08f211c4007801121a6024c0148e111c7a20cc3eb80470cca0e5c0a8832e810b10e4022801500d6012423c8471001e004486980930052384471e88330fae011c332808506ea57f41cb832f1efe3ffc0c8408588e258b4278953f03f657f4202402f808a00ba038c471001e011486980110052384402386651ab2159c79583751e7101a6022801500d611e4007801121a6024c0148e111c7a20cc3eb80470cca16042f685df1ab23cec21c8567027d01260078045002a004486980930052384471e88330fae20d447788390fee00c4023806b0cca2e7423780ed20e215e403485810dfe35643a785df0ace3cac79c837508fa3cec0ec86270eb201c47a08dc5019d01160228029001e01ac00890d3012600140a9888f260e16cc02482a32dbe00dc7998e3b00e60744042809519023cdc34796c525fd025600890d3006e01ac00782a31c7616cc1838315061e104c78e939d08a60bfa042c06b08e617ac2d993070022434c049800502a619943a7876909f6569c30e887504220212039c01121a64c1cb6f806b000a223c00782a31e6611cc2f580371c764594020806d0b66024c33289dd00e61d3c27d861d10ea5964042c8eb0cfa5abc79b4073a1a6004498386f72dbd01b60a98f61233e422a034d0750dce3cca024c0450b664c1c002888f0162003c126806b0022434c0499165059e25a44ec8af30f9a03c433d90db0c8621d4580823f249e19f434791bd0ff619040c985ed109a)))) (q (q (ReplayFast.packedGroup 6 0xfbc6b48054825b009c02180c1122e0fc41ae4129804e45e402141278d26021a092c3af0111048e00880868243428ca7840e3982e047455c91b70109023e051808f002a004404483c501c5023e04783c50225047e29b9184823700441ec411583ba082490240e980221b043b280e901e9044e0088088822300fc3c3869b09022062078c1d101b5008e1ed80f11051000e00180228063000c018410f8006075a036c00300d9043600183e28213000c16b41078006096a073c00301cd040e00182c28203000c3ce40ff80060c2a07dc003046503de001810681eb000c40140ed8006570a022c045086d03a60228aca81cb000c2e140e38006145206fc045042d036e001953881b3011448940d7808a312a069c045037d03460018e42819f000c15e40cb80062efa064c00313b9031600187de8187000c1a840c180062f8a05fc04517cd02e600193e8815b000c49940a9808a549a053c00328e5025e00189be812b011439e408b8006022a048c0450329023e00180e48113000c16c408780060b4a042c00313f5020600189f280fb000c50040798006272a012c045004901d600189d880e7000c4ed407180062752037c0031411019e00189ee80cb000c502405f8006279202dc00313f1016600189fe80af000c4e44053800627da027c00313ad012e00189ec8093000c50d4047800627f2022c00302a500f60278088805b0d14029827680474b4416a401f8c1e058c49f401b8b36010a002c01109f5000e00183ed005a013c8698003000a10d42d84005a1a60b3c154801b005a008c741803d0872000c0138ed3003e0db402280051d9a0324760803f179e034c9168e7d1259008e00d804f21a6351c00f86ff0006009c0888ed10126191c75c901b0712008a01ec01b009e351c088804b007900b60278d2521a6006c00f8003005a1c74766402d859e000c013801b21a63b4c12182a9005a0adc002801f06da011401b8e291d9a1c5c064813d0eda30f201ec0750fce40944078ed0805b384405d82fa803f000c01683ed003d00b600183ed008a03743db8003004e006c769803d06da013c7138a35059e185c0808b5b059a5504549947d119242b45af854914920574543401f85c6000a00dc02d058e000c1b680450a2600b4163801f003602c4001836d008a185c01e8a3516b6036c5498801112d00f6001836d228e0112016cd3b0005008e08f825700060fb469d93e7007a40ec15d83d306b20f2200fc01b0006009c027801f060e4f64731831b1fde00b4788802326862b7c7f0402d8006009c00f801b060e4f64731831b1fde0c3c7b986911ad209b40a089948047000c013801f00360c1c9ec8e63061e3dcc18d8fef1fd6013c6c7802d0222012408f8343024a051200fc003004e3f840018027009e363c0168feb0b4a099441890250222097442e801b0006009c0278d8f007e10fc24083ed2dea0b3ca258f10803709740018027009e005402b801b080e38446f682a710ee169405380371fc2398c00f826510624094604880e803f009c0ab401b80060fb41b68d608007013c02190d3006e16c400180450036005400f802300b2011c0d28a371456138c15382a1268602a479e8f2b0bb6176481c404780b200540278d8d1a8e5b9c4189025008e11c408d95fd1b16102409a818a808f011c02285d9009e35dc6a381112b0635640548877038e101c6a88b010a3a44ac6904059802a0114027811108220dd42388059034a068c6c680471a8e10f42ec9583111a356444080a9230e101c57d851d058e12d46bf4059809e34ac0028a2b2af228d412382c707e242ec3d3864d075216242e48e110ed633d2011c015009e16c402281111a66398471485a500460dd423881032b0602a4af38e631c6e199c153841900965064048808f1176069c0cf8064804739842d2804f1a66044402c8e53146e191c1bf8e90803f005402785b1022210e4011843f008e007c7318e611c5216dc729401f808e011408881a5145601e46f68e110fe2024c48d887711d23b4c741801f0c2a345c02486ff148e0aa41a1844d059d006e027804321a600dc001810d023e00fc166801b00b610e421f804700be0694abc8a3480bf04447308e291ca6529474885fb060e420c632405b809e010c01f848121a60b3c2528613021a010401b800302224754649805b1a66398c7308e291cbe3994748870b0eb2394c06e83eb0c6e29b202dc041009e010c8ea82a9030a00fc24084a501a6434c08f82cd0c26049401b92190aea16342188b730286031c47c818d09d600940338aea8037013c021804107e2006c8ea904c8037434c02780430c2600fc08f82cd006e16c40018111087210fc023805b1cc238a47298e5f05ba3a443748e650036319202dc003009e04440d285d3147a0c1c1e189351ae5007ea1e85e08007013c6b68111000610e40118f951f2616848698ead00b6007c20988771df2566c01b8307031e319202dd0d31d5a000c0118f951f26168421c804f1ada044455680708007017c037804f0086434c75681111f26169408692cf00b600dc00a82b108e2000a037c05f21a6043400f405fa1a63e4c02f84131f2a3ab40ed8673003e011430a804f008635b408880370c263b0472686031f2e2c4c1d896e11d223e340fb8f7e80bf011457e8f9300ba017c77c806f1ac1017e0278afd21a6) (ReplayFast.packedGroup 6 0x17041a54007807600fc24084710912010498084d3004e197418d8c91106220dc44288f5000e035c0088fc51fd602ac053800f03a203540fa81d51cf204ac7b980250fca018418f8110801f4c047f5803f09023f142388041016204340458d8f001e3cfc7d9885d105a39cc1e7401189a6035c019831b192220e44068031118620c444282a30eb20044306867d00d2074404580c90d9a3cca034c1d504921552003c4d300660c6c6488839101a00c441b88f5106222141b080e51fb233bc2f5845705461d640088069100e11542878f370ce219f4324842f011602b400182b51ed63e34003831f145d009e269803f090211c481f8ec50eb217ac0138ecb18d6143445188911182115c2aa806b811a03c2013ced1007e40fc3ac84d3090201040538b9109a6035c76285eb07f6169ca71869b0c1606b46e380271252241446a85d5125e0f1c59a403b807e122401d8e291d9e134c06c8bc2807700fc240847109120104980824d0cba02d407380e9281633dc7e08e5f1fca09841fd85eb006620c49888a770cce00ec00780e11f5e31842df82dd00d5003e00780c681d31d640748e570bd6413c53b88f307aa20ec6788b13142503a63ac80330022161453b40e78cba398c6808fc51fce3fac2698033063622f406b8831107220dc442880d11ea02ac3a787b10ea600c406185850c8a041438091fa81871b8c22b40ab81ae34041b786bd0ce21edc38085850d023dcc8fd869b0c9202aa05ac03f09124c0409c803f09124c0432e848108e2030c05a875901ca17ac53b803b07a9039672b83611f7902d6126940b038a3f5467b8fc11cbe09843db83fd0d0617ac019883118be235453b85d50dbe02d206fc0df0129038e015816910124d4206fc07d2d163042007c4a50105000e007800281b3003c07340d7801e0472067c00f0201033600780fa8187003c58440c1801e2a7a05fc00f193902ce00782be812f003c04b40af801e2af2054c00f17e5028e0078c0e80b3003c02c4049801e012204ac00f1839023e0078aee8113003c61b4087801e3062041c00f010d01ee007808880c73554a87405d819e01840bf8cb680ab3e3c01dc445007900d600287268047153c86488c9121242b4463886d11a61ecc1eb92a3252206d48bb873523b202cc3af86850306008c3f180ef083d009e00c800f006a000403980ff151a08fc07f80050f86009c05e803b119a190408c8209166204748be86a701f900ee00287c3293a15bc60c853120fd00d600c8af480530cac0f78e771fee13448054027817a030200cc083078600a2002c005004e010c1f68018804f01543294019804e0222002d2bd000a33c4b2b4005800a1d9c4d24005800a1b1c360877d0d92366c05486f10216437c01a8019007640a4246810721ba049a01ac6c900321b1c05480f9006a5104045937280ab1b043638b4b10ea021a022c0bd0f7a0452013c6c10d8e21d4002401d89a216ac667401186361082003c31f028d000600e8001000e015408d806309b6023c0138487087e111400886f71fca362c7c880951fd1004600885af0c7245d4a7d848725f64794293807b097a0fc4022401d80ba0004031800700aa023c00880270236122c2d78487290a10349e58639003a004c1a984030dee2b9c0af807a80bb023c02a84db000e000402e80631512342c08d80270916121c21f84451b163f947f48037056202564298fae80bb0004003802700ba046c072904c80bb018c5448235000e018c68580111612181c02e8bc917962f3435480cc80bb001c0318d0b0022181c584805d22c50006003801100aa00040cb8223004e16bc9e58639024e010a000c0270086000422081288003001c008812900aa018c00080271ba613dc91b9377071a367cae6812480c7004400083c10111001e04780c30786000602a808f000e030c0478055000e18b431a8001014610ac04a842d00c600443e380df01b1028e00092670245018e00080110205001e00080110206001a02ac06301460152031c0a300220bdc08980a300c6004426180bf0782039c2b0811b015d02fe051806302260f042b086f71fb9028e05f877b0146035c008843f01ed037e33080868147028c00c40d7817e035c281812881af023c31a862d004e03a406b40c1836e14e499640bf8002028e008808387860222031c08f0022021c0448063231e0f0c000406380c6004417b92fb0b5e45d4a57407b8bee117c6204063890e023a02ac019000e0004008843f01e9001e00c8011000e0044000812300aa12c40b940558022009c02a80010246499c69f815f011101562848018800f16b432586d280030154008810101da00040088015021e181c00340018002383c01391a1006e2c4a02ac5af0002383c8d0802700aa41ac5894055800241ac05184870022000408983f119ea18e42fb801900aa13a446c40558002004431c85f71c1e044c8ba8bed00aa2dcc0718bae80ab0fbc00882f71ad2383c18182010292270c0588b7301d629f408e865f0109000600080550022009c30391a10106001c08e405580f600443c785ad0032046c06f876f00c60e1a003cb2b0d4a01ca000c26f0002001a00cc0270086367c1e58027073e006402a830105fa004417b83b90111015601380c1008500660948113011e009c0218019025a01542cb858d080202fa02ac0270086)) (q (ReplayFast.packedGroup 6 0xe941d3801f04de00a200fc5650ac211f4297400d8006007c3e38021001a0fb41e1817b04de3aac44489750045008600f8009000a140a00fc003018a03640418031003e52d42a388c91212035c30a96912d1a01948db8ac6803f008400f8aa48043023c02480890a9202f45db401f8f7a152488a91b5003e2324037815d2719003628180098872000c27f8009143e0034062808301ae2a64a4e88cd0c82231c44c88cb10c20aa426d80252d1a03740388a9b2402501415394b7063a478c0039643151d0026004801f1479002627f80030042037401380d704822d045c883c30011009e0ae854901ae011405c923a804300941f68f48803f15240154003802e0f041db800322062ce41f882450042001c1f680cf003e1804017800307820edc052891d24c1007e1db83c10006440c1f8824507da0a744c78021000e00940cc8e9721ae13fc38996a1016d000e1e0826f00660f0400383ed000600041348027003e0c64835815480670f04001800124163842018c02523e500b630a90488057035c8da8056802f01ec1f680d1261e004e03d801307da03743e58062802752141f783ed01ba1f2c01580130046005c1d180a500fd004e015803d07da03743e580430e2647540098a4a8057000470880030595009e0f08dba804b009caf38024804f009c012c001004a0cda013c2b3038e49a40bb82cf019a02cc1f8805d02c1009604b800300f60fbc225402386820664003401d82ce001a008c0030022070404f94410037025c0214011812e010c008824503fd004604b801a801f0f04003400da1ca020a005c00b029e5b8a005d0c9119242b411f802302b244a2003c00715e900261a186ff02f61b441c985d31c99001e00381d101ae0904004807d07a246d42988ab70a72306c45f881918221124175400980f60fc40008009001a003c008805308b2002c35385570422158a008c07b0772003c04080d7000e0744065828a801f020c006800701ae46d42a68009231e2ca2006c00900f60ee406b87bd000e00340408047036a1ce4a088bd3118e112443691cb094a019a006d1b50a92386a004c007001202f4039400980e6035c00391b50a92002446686412402302a004d4f101ad001e06b800700f62a341e28b36800f0024003874f0c2a49c400691850a62003c55d83d1117e2ada007c07b076e003491a800f072a2fc2007c07b076e003491a8bf1001200340038661001e46142a5874f0a6229f40698b28801f1cd403d86150002042401e949d0eba048446388cd0bfe1a7c436864111fa0a2416281170cde02c405f8d051592357a006c0090c2a01ec02783b701021cd481a8084801308ec11f8078800f01ec003805900b6013c32483c5076e01f4040873507ce151c0424007800e0024546400b800a1a9a004c07b078a035c0048c11246a302a004c0d700f60f1411f8649001202c400580c12af5002e0e1807b07de1564100800b08920892005c5e50a51002606b807b078a08fc4cc8b36800f08fc03d8007151a0f1400480a90146021c04a8735037603cc3d9928f0a6e49c44639205054a495a004c0091822047c60640098c92002c4808009280e306a005c7bd047e233c53e8572801319243de88711202501c3888bf523560a9406f4007876e0ee40578abb26aa2afa001c003257a4c5400380370b61001e003803700063b0421c804115ae4af401f84812602025c0048fc51cae35fc7c48a231f51002601b80030b660fcc01f8041014e025c6328007049a3b0421c8ad7257a120498083fb0012363c6c68d771aca16a42f5956f0b7e52ac41d882f0dfe19f434491f90d9e361ca7183c701921322004c0030b660fcc00380371d8210e40208ad7007e11c4244930101623194004800d001604ac007809311064234418883910661f4c44287ef0fae01dc11b801129560d34966936f0926124426d87b726d620146138e5b2b6a143472f40119ca604c47ad4009a60200447d98faf1f62394c7bf85a92ade4fe40d2934d272220c429e80090c3100461fd824d260202c4026800f0126220c74883cf295620c411b87d30fa20144966808d013204640c480db0ffe47f40e888b3193633dc6409282801f3fac73095451f25001e01b80031d8210e40208ad7257a16cc01f84811c523b146a38eb907f601341f981ad1d4204c404b8ead18ca0694071806b0fa9000e01b80071cca4c5476a8033000e025c7cb800f1cca4c0401f848909023f1c23880411daa19744688831110a004404582b30005004676a8fef0bd63fa420b8f4114ee026c3a780c2801f025c003803f09023f1c732848926023fbc0078ed500660104589956f106220e48128885101a0044046809b0062036c7a08b7303ea1b0c00182b52dca050c04e806d098900460038f971e264c047f7803f09023f1c2f584891fd211c422b84550a1a123c7ed80c702223ed47ba802d1fd9003e0038f131cca4fbc13780391f2e0c1c6c8800f02da0c947ba400f800e399401c8d9100564fbc7cb81a504de0c1c789803f09122dcc671811116ea06f43a38f74800f4c5401b803f0902122402093010076001cb6f8ecf1cbe022c0508003056a074400e96e5015a27047ea806d0122255a003c03b007e120424480412602001c2fd8e571c52398c04580a100060acc15a824d1c6e5b9405689c100da02444ab8e5b0e4a) (q (ReplayFast.packedGroup 3 0x35c0088d0712ca25a400580d72192232c4568af9076a001c0ad800d01b1001606b824100e9000600c807b078a002400b8001000a0fb431b4009802e1bfc1f680bb0026002401a40178ba605ec00a801d0625005602b801500f60f1403d8a2b0006035c0008a470c2a3f8200aca1f1456004600b8009003602f40e8859b0029003635984d8801706d43d8854f103a002a004c07b0012140c00680110012000c00080d907720fb41da817b003e00841d182710361008600683b9076a000c00480110f9603641f683ef003e1c4c000802502ca02dc97185610dee482c253401f82f6001c00f826f0331007e0bd80012212) (ReplayFast.packedGroup 2 0x30002151c06c807a8003000c002801500f600040388075001e035c016805e8003000c002807b0002001c54483b70782078a003d18501ad000e0008005154a01ec00a83c1161a001c00183ed0086015400e83712c822d22002c001000a012c0088b0c800b001403d8001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35022 : (runProg 6 (evenMask 217) (s35022,get4 s35022 0) p35022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h44 h48 h76 h84 h86 h88 h94 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R Z7845 u44 44),(R u1 Z3 1)⟩,⟨Z719,Z4825,Z719,Z719⟩,⟨(R u98 Z1751 98),(R Z5552 u106 106),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2744 113),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3619,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z965 u84 84),(R (R Z5040 u76 76) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u98 Z1957 98),Z5964,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2917 49),Z7179,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1285,Z1285⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6645 u40 40) u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3073,Z7368,Z3073,Z3073⟩⟩,⟨⟨Z512,(R (R Z4230 u20 20) u84 84),Z512,Z512⟩,⟨Z1413,(R (R Z5283 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u49 Z2514 49),Z6857,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,(R Z7655 u44 44),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R (R Z4905 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,(R Z5601 u106 106),Z1797,Z1797⟩,⟨Z2776,Z7038,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z3697,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R (R Z5070 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z2024 u104 104),(R Z6152 u44 44),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2966,(R (R Z7220 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u88 Z385 88),Z3875,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1317,(R (R Z5222 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2338,Z6727,Z2338,Z2338⟩,⟨(R Z3118 u116 116),(R Z7429 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z576,Z4410,Z576,Z576⟩,⟨(R Z1471 u30 30),(R (R Z5311 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6882 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R Z7682 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3503,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u98 Z1848 98),Z5726,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2805 u86 86),Z7095,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z263,Z3745,Z263,Z263⟩,⟨Z1171,Z5116,Z1171,Z1171⟩,⟨Z2128,(R (R Z6268 u40 40) u104 104),Z2128,Z2128⟩,⟨Z2992,Z7263,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1338,Z1338⟩,⟨Z2357,Z6752,Z2357,Z2357⟩,⟨(R u127 Z3154 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4662 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1538 94),(R Z5365 u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2598 49),(R Z6912 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7799 u40 40) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z886 u20 20),(R (R Z4972 u76 76) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1906,Z5788,Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z295,Z3793,Z295,Z295⟩,⟨Z1256,(R Z5172 u106 106),Z1256,Z1256⟩,⟨(R (R Z2210 u44 44) u47 47),Z6490,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3024 63),(R Z7285 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z474,Z4178,Z474,Z474⟩,⟨Z1387,(R (R Z5262 u20 20) u84 84),Z1387,Z1387⟩,⟨(R (R Z2397 u106 106) u112 112),Z6792,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3201 u30 30),Z7604,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4774 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u20 20),Z6959,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3326,(R (R (R Z7825 u40 40) u44 44) u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3413,(R Z7850 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),Z4848,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5558,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨Z2755,(R Z7024 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3649,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1023,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1023,Z1023⟩,⟨(R u98 Z1968 98),Z6013,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2932 49),Z7190,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1290,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1290,Z1290⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6656 u44 44),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3084,(R (R Z7377 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4247 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1424,(R (R Z5290 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u113 Z2525 113),(R (R (R Z6864 u40 40) u44 44) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),(R (R Z7660 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R Z4919 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1801,(R Z5633 u106 106),Z1801,Z1801⟩,⟨Z2781,(R (R Z7046 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z3706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R Z5077 u86 86),Z1129,Z1129⟩,⟨Z2029,Z6184,Z2029,Z2029⟩,⟨Z2977,Z7225,Z2977,Z2977⟩⟩,⟨⟨(R Z401 u104 104),Z3881,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1321 94),(R (R Z5226 u20 20) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2343,Z6732,Z2343,Z2343⟩,⟨(R Z3122 u116 116),Z7453,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4486 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1481 94),(R Z5330 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2548 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4938 u76 76) u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1871,(R Z5733 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z7104 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z270,Z3759,Z270,Z270⟩,⟨(R u88 Z1217 88),(R Z5131 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6404,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3004,Z7270,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z5246 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u48 Z2361 48),(R Z6759 u44 44),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3165 127),(R Z7481 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5375 u86 86) u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2632 113),Z6916,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R Z7805 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4988 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1919 u97 97),(R Z5818 u106 106),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2870,(R Z7160 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R Z299 u86 86),Z3800,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1261,(R Z5177 u106 106),Z1261,Z1261⟩,⟨Z2218,Z6608,Z2218,Z2218⟩,⟨(R u63 Z3037 63),(R Z7290 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z480,(R (R (R Z4191 u20 20) u84 84) u86 86),Z480,Z480⟩,⟨Z1392,(R (R Z5267 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3211,Z7611,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4781 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1629 u30 30),Z5510,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2705 49),(R Z6977 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3352,(R (R Z7829 u40 40) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4871,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨Z2766,(R Z7029 u44 44),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z199 1),Z3665,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1048,(R (R Z5061 u20 20) u84 84),Z1048,Z1048⟩,⟨Z1989,(R (R Z6076 u40 40) u104 104),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z7197 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨Z1297,(R (R Z5209 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2304,Z6713,Z2304,Z2304⟩,⟨(R Z3096 u44 44),(R (R Z7381 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4270 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1443 u76 76),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2530 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u97 97),(R Z5680 u106 106),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2791,(R Z7050 u116 116),Z2791,Z2791⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨(R Z1154 u24 24),Z5091,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2095,(R (R Z6205 u40 40) u104 104),Z2095,Z2095⟩,⟨Z2983,(R Z7235 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1326 94),(R (R Z5230 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2348,Z6740,Z2348,Z2348⟩,⟨(R u63 Z3126 63),Z7460,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4534,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1492,(R Z5335 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2574 113),(R Z6898 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4950 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,Z5742,Z1892,Z1892⟩,⟨(R u127 Z2834 127),Z7114,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5146,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2146,Z6448,Z2146,Z2146⟩,⟨Z3013,(R (R (R Z7275 u40 40) u104 104) u116 116),Z3013,Z3013⟩⟩,⟨⟨Z463,(R (R Z4122 u20 20) u84 84),Z463,Z463⟩,⟨Z1370,(R (R Z5252 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2365,(R (R Z6772 u40 40) u104 104),Z2365,Z2365⟩,⟨Z3182,(R Z7486 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z671,(R Z4741 u76 76),Z671,Z671⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5389 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2636 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,(R Z7816 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3595,Z159,Z159⟩,⟨(R Z915 u86 86),(R Z5006 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1924,(R Z5838 u106 106),Z1924,Z1924⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7165 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1267,Z5192,Z1267,Z1267⟩,⟨Z2229,(R (R Z6632 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z7298,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z485,(R (R Z4206 u20 20) u84 84),Z485,Z485⟩,⟨Z1397,(R (R Z5272 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6827,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u94 Z3216 94),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4813,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5525 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2719 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3359,(R Z7833 u44 44),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z746 79),Z4897,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,Z5578,Z1783,Z1783⟩,⟨Z2771,Z7033,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z212 1),Z3680,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),(R (R Z5065 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6124,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),Z7201,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3866,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R (R Z5214 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2326,Z6722,Z2326,Z2326⟩,⟨Z3109,(R Z7396 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z562 u76 76),(R Z4310 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R (R Z5304 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R Z6877 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),Z7674,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨(R Z2801 u86 86),Z7070,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z256,Z3733,Z256,Z256⟩,⟨(R u88 Z1161 88),(R Z5108 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2108,Z6228,Z2108,Z2108⟩,⟨Z2988,(R (R Z7258 u40 40) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3982 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R (R Z5235 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u48 Z2352 48),Z6746,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3140 63),(R (R (R Z7469 u40 40) u44 44) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4593 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1530 94),(R Z5350 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2594,Z6904,Z2594,Z2594⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7795 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4964 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,(R Z5754 u106 106),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R Z7149 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z286,Z3769,Z286,Z286⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5158 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6474 u44 44),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z3017 u106 106),Z7281,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z470,Z4146,Z470,Z470⟩,⟨Z1377,(R (R Z5258 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2383,(R (R Z6786 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3194,Z7597,Z3194,Z3194⟩⟩,⟨⟨Z689,(R (R (R Z4768 u20 20) u84 84) u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5411 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2659,(R Z6941 u44 44),Z2659,Z2659⟩,⟨Z3321,(R (R Z7821 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3615,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z960,(R Z5011 u76 76),Z960,Z960⟩,⟨Z1944,(R Z5852 u106 106),Z1944,Z1944⟩,⟨(R u88 Z2900 88),(R Z7171 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3827,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1274,Z1274⟩,⟨Z2238,(R (R Z6640 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4214 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5277 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z6852,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,(R Z7625 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u94 Z714 94),Z4818,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3380,Z7839,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R (R Z7846 u44 44) u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4836,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u98 Z1754 98),Z5553,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2745 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3620,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z966 u84 84),(R (R Z5041 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,Z5982,Z1959,Z1959⟩,⟨(R u49 Z2920 49),(R (R Z7181 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1286,Z1286⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6648 u40 40) u104 104),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3075,Z7369,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4234 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1416 u20 20),(R (R Z5284 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2515 49),Z6859,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),(R Z7657 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R Z4908 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,Z5606,Z1798,Z1798⟩,⟨Z2777,Z7040,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),Z3701,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1083,(R (R Z5071 u20 20) u84 84),Z1083,Z1083⟩,⟨(R Z2025 u104 104),Z6156,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2968,(R Z7222 u44 44),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z391 88),Z3878,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1318,(R (R Z5223 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2339,Z6729,Z2339,Z2339⟩,⟨(R Z3119 u116 116),(R Z7431 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z577,Z4418,Z577,Z577⟩,⟨(R u94 Z1478 94),(R (R Z5312 u20 20) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2543 49),Z6884,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),Z7684,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1853,Z5727,Z1853,Z1853⟩,⟨Z2806,Z7098,Z2806,Z2806⟩⟩,⟨⟨Z267,Z3747,Z267,Z267⟩,⟨Z1174,(R Z5120 u106 106),Z1174,Z1174⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6276 u44 44),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2995,Z7264,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z447 65),Z4018,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5241 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2358,Z6755,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z7474 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1539 94),(R (R Z5366 u86 86) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2608 49),Z6913,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z887 u20 20),(R Z4976 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,(R Z5797 u106 106),Z1911,Z1911⟩,⟨Z2855,(R (R Z7156 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z296 u86 86),Z3794,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1257,(R Z5173 u106 106),Z1257,Z1257⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6576 u40 40) u104 104),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3025 63),(R Z7286 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z475,Z4186,Z475,Z475⟩,⟨Z1388,(R (R Z5263 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2399 u106 106),Z6810,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R Z3203 u30 30),(R (R Z7605 u40 40) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4775 u20 20) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5463,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u20 20),Z6962,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3327,(R (R (R Z7826 u40 40) u44 44) u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7851,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),Z4854,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5559 u106 106),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2756,Z7026,Z2756,Z2756⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3651,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1025,(R (R Z5058 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u98 Z1969 98),Z6024,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2940 113),Z7193,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1291,Z1291⟩,⟨Z2295,Z6668,Z2295,Z2295⟩,⟨Z3086,(R (R (R Z7378 u40 40) u44 44) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4250 u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1427,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1427,Z1427⟩,⟨(R u113 Z2526 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),Z7666,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z5637 u106 106),Z1808,Z1808⟩,⟨Z2782,Z7047,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z238 65),Z3708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,(R (R Z5081 u86 86) u106 106),Z1142,Z1142⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨Z2978,Z7229,Z2978,Z2978⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1323,(R (R Z5227 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2344,Z6733,Z2344,Z2344⟩,⟨(R Z3123 u116 116),(R (R Z7454 u40 40) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z588 u44 44),Z4502,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1482 94),(R Z5331 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2550 49),Z6895,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3263 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z811,(R (R Z4939 u76 76) u86 86),Z811,Z811⟩,⟨Z1873,(R Z5736 u106 106),Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z7110,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z271,Z3760,Z271,Z271⟩,⟨(R u88 Z1218 88),(R Z5141 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2135 u97 97),(R (R Z6424 u40 40) u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3006,(R (R Z7272 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,⟨Z1364,(R (R Z5247 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u48 Z2362 48),Z6760,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3166 127),(R Z7482 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4737 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5380 u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2633 113),Z6917,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3297 127),(R Z7808 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z146,Z3581,Z146,Z146⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4989 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1920 u97 97),(R Z5822 u106 106),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2880 u40 40),Z7161,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨Z1262,Z5185,Z1262,Z1262⟩,⟨Z2219,(R Z6612 u44 44),Z2219,Z2219⟩,⟨(R u127 Z3045 127),(R Z7291 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z482,(R (R Z4194 u20 20) u84 84),Z482,Z482⟩,⟨Z1393,(R (R Z5268 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6820,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3212 94),(R (R Z7612 u40 40) u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z704,(R (R Z4782 u20 20) u84 84),Z704,Z704⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5514 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),Z6978,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3353,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4875,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5567 u106 106),Z1770,Z1770⟩,⟨Z2767,(R Z7030 u44 44),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z5062 u20 20) u84 84),Z1063,Z1063⟩,⟨Z1990,(R Z6084 u44 44),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z7198,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨Z1298,(R (R Z5211 u20 20) u84 84),Z1298,Z1298⟩,⟨(R Z2318 u47 47),Z6714,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3100,(R (R Z7382 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z555 79),(R Z4282 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5300 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),(R Z6874 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u97 97),(R Z5692 u106 106),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2793,Z7051,Z2793,Z2793⟩⟩,⟨⟨Z249,Z3719,Z249,Z249⟩,⟨(R u88 Z1156 88),Z5102,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2104,(R (R Z6208 u40 40) u104 104),Z2104,Z2104⟩,⟨Z2984,Z7236,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),Z3895,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1327 94),(R (R Z5232 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u48 Z2349 48),(R (R Z6741 u40 40) u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3127 63),(R (R Z7461 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4542,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1499,(R Z5337 u86 86),Z1499,Z1499⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6899,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7780 u40 40) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4952 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z5746,Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R (R Z7138 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5147,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2155,Z6464,Z2155,Z2155⟩,⟨(R Z3014 u106 106),(R (R Z7276 u40 40) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z465,(R Z4126 u86 86),Z465,Z465⟩,⟨Z1371,(R (R Z5255 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2367,Z6781,Z2367,Z2367⟩,⟨Z3183,(R Z7487 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z676,(R Z4749 u76 76),Z676,Z676⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5402 u86 86) u106 106),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2645 u116 116),Z6934,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3318,(R (R (R Z7818 u40 40) u44 44) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3596,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z5007 u76 76),Z917,Z917⟩,⟨Z1932,(R Z5844 u106 106),Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7166 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1268,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1268,Z1268⟩,⟨Z2230,(R (R (R Z6634 u40 40) u44 44) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R Z7302 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z491,(R (R Z4209 u20 20) u84 84),Z491,Z491⟩,⟨Z1398,(R (R Z5274 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6828,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3217,(R (R Z7616 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u94 Z709 94),Z4814,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u88 Z1649 88),Z5529,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2727 113),(R Z7006 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3372,(R Z7836 u44 44),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,Z5580,Z1788,Z1788⟩,⟨Z2773,(R Z7034 u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,(R (R Z6141 u40 40) u104 104),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z7215,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3868,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1308,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1308,Z1308⟩,⟨Z2328,Z6723,Z2328,Z2328⟩,⟨Z3110,Z7411,Z3110,Z3110⟩⟩,⟨⟨Z567,Z4374,Z567,Z567⟩,⟨(R Z1468 u30 30),(R (R Z5305 u20 20) u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2538 113),(R Z6878 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),(R (R Z7679 u44 44) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3496,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R Z2802 u86 86),(R (R Z7075 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z258,Z3735,Z258,Z258⟩,⟨(R u88 Z1162 88),Z5110,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2109,Z6232,Z2109,Z2109⟩,⟨Z2989,(R Z7260 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),(R Z3986 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1331 94),(R (R Z5236 u20 20) u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2354,Z6747,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4610,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1532 94),(R Z5352 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2595 49),Z6905,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3271 63),Z7796,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4966 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1900,Z5760,Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R (R Z7152 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z288,Z3771,Z288,Z288⟩,⟨Z1235,Z5160,Z1235,Z1235⟩,⟨Z2189,(R Z6476 u44 44),Z2189,Z2189⟩,⟨Z3018,Z7282,Z3018,Z3018⟩⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,⟨Z1381,(R (R Z5259 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2384,(R Z6788 u44 44),Z2384,Z2384⟩,⟨Z3198,(R (R Z7598 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4770 u20 20) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5418,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2664,Z6942,Z2664,Z2664⟩,⟨Z3323,(R (R Z7822 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3616,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z961,(R Z5013 u76 76),Z961,Z961⟩,⟨(R (R Z1950 u34 34) u40 40),Z5856,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7173,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1277,Z1277⟩,⟨Z2240,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R Z7338 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4218 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1406,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2511 49),(R Z6853 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3221 94),(R Z7626 u44 44),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z715,(R Z4819 u106 106),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3392,Z7842,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,(R (R Z7847 u44 44) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),Z4841,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u98 Z1757 98),Z5554,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2750,(R (R Z7021 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z190 u84 84),Z3642,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z967 u84 84),(R Z5050 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1960,(R (R Z6004 u40 40) u104 104),Z1960,Z1960⟩,⟨(R u49 Z2921 49),Z7186,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1287,Z1287⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6650 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3080,(R (R Z7370 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4242 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1418 u20 20),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2518 49),Z6861,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z7658,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3460,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z753 79),(R Z4910 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,Z5607,Z1799,Z1799⟩,⟨Z2778,Z7041,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,(R (R Z5072 u20 20) u84 84),Z1086,Z1086⟩,⟨(R Z2027 u104 104),Z6164,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2971,Z7223,Z2971,Z2971⟩⟩,⟨⟨(R u88 Z393 88),Z3879,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1319 94),(R (R Z5224 u20 20) u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2340,Z6730,Z2340,Z2340⟩,⟨Z3120,Z7432,Z3120,Z3120⟩⟩,⟨⟨Z579,Z4470,Z579,Z579⟩,⟨(R u94 Z1479 94),(R Z5316 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2545 49),Z6886,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),(R Z7685 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3506,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u79 Z787 79),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u98 Z1859 98),Z5731,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u63 Z2808 63),(R (R Z7100 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z268,Z3756,Z268,Z268⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z6324 u40 40) u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2998,(R (R Z7265 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z449 65),(R Z4022 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5244 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u48 Z2359 48),Z6756,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3163 127),(R Z7479 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4726,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1542 94),(R Z5371 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2609 49),(R Z6914 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3292 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z888 u20 20),(R Z4977 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1912,Z5810,Z1912,Z1912⟩,⟨Z2859,(R (R Z7157 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z297 u86 86),Z3795,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1259,(R Z5175 u106 106),Z1259,Z1259⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6584 u44 44),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3030 63),Z7288,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z476,(R (R (R Z4189 u20 20) u84 84) u86 86),Z476,Z476⟩,⟨Z1389,(R (R Z5265 u20 20) u84 84),Z1389,Z1389⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6811 u40 40) u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3208,(R Z7607 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1606,(R Z5488 u106 106),Z1606,Z1606⟩,⟨(R Z2673 u20 20),(R (R Z6964 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3328,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z7852 u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z738 15),Z4858,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5561,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2757,(R Z7027 u44 44),Z2757,Z2757⟩⟩,⟨⟨Z194,Z3660,Z194,Z194⟩,⟨Z1032,(R (R Z5059 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1974 u104 104),Z6032,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2943 113),Z7194,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3849,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1292,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1292,Z1292⟩,⟨Z2300,(R Z6688 u44 44),Z2300,Z2300⟩,⟨(R Z3092 u44 44),(R (R Z7379 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4258 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1433,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1433,Z1433⟩,⟨(R u113 Z2527 113),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7667 u40 40) u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,(R (R (R Z4922 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨Z1809,Z5646,Z1809,Z1809⟩,⟨Z2787,(R Z7048 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z5083 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2084,Z6188,Z2084,Z2084⟩,⟨Z2980,(R (R Z7231 u40 40) u104 104),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1324,Z1324⟩,⟨Z2345,Z6735,Z2345,Z2345⟩,⟨Z3124,(R Z7458 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),Z4510,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1483 94),(R Z5332 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2572 113),(R Z6896 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3264,(R (R (R Z7777 u40 40) u44 44) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4941 u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,(R Z5737 u106 106),Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R (R Z7111 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z272,Z3761,Z272,Z272⟩,⟨(R u88 Z1228 88),Z5142,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2142,Z6428,Z2142,Z2142⟩,⟨Z3009,(R (R (R Z7273 u40 40) u44 44) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z459,(R (R (R Z4054 u20 20) u76 76) u84 84),Z459,Z459⟩,⟨Z1366,(R (R Z5248 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u48 Z2363 48),Z6762,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3175,(R Z7483 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),(R Z4738 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1549 94),(R Z5381 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2634 113),Z6920,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),(R Z7811 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z148,Z3589,Z148,Z148⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5003 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1922 u97 97),Z5831,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2881 u24 24),(R Z7163 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z3811,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1264,Z5186,Z1264,Z1264⟩,⟨Z2223,Z6628,Z2223,Z2223⟩,⟨(R u127 Z3049 127),Z7292,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z483,(R (R Z4198 u20 20) u84 84),Z483,Z483⟩,⟨Z1394,(R (R Z5269 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R Z6822 u40 40) u104 104),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u94 Z3213 94),(R (R (R Z7613 u40 40) u44 44) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4783 u20 20) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5518,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2707 49),Z6980,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3355,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4884 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1774,(R Z5569 u106 106),Z1774,Z1774⟩,⟨Z2768,(R Z7031 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3670,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1065,(R (R Z5063 u20 20) u84 84),Z1065,Z1065⟩,⟨Z1993,Z6104,Z1993,Z1993⟩,⟨(R u113 Z2953 113),(R Z7199 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z364,Z3861,Z364,Z364⟩,⟨Z1302,(R (R Z5212 u20 20) u84 84),Z1302,Z1302⟩,⟨(R Z2319 u47 47),Z6716,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3101,(R Z7388 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),(R Z4294 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5301 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3251 127),(R (R Z7671 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1815 u97 97),Z5699,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2796,Z7052,Z2796,Z2796⟩⟩,⟨⟨Z250,Z3721,Z250,Z250⟩,⟨(R u88 Z1158 88),Z5105,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2105,Z6212,Z2105,Z2105⟩,⟨Z2986,Z7237,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),(R Z3911 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1328,(R (R Z5233 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u48 Z2350 48),(R Z6743 u44 44),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3128 63),Z7467,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1527 94),(R Z5339 u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2576 113),Z6901,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3268 63),(R (R Z7781 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4953 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1894,Z5751,Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z7144,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z282,Z3765,Z282,Z282⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5152,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z6465 u40 40) u104 104),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z3015 u106 106),(R (R Z7277 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z466,Z4134,Z466,Z466⟩,⟨Z1375,(R (R Z5256 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2373,Z6784,Z2373,Z2373⟩,⟨Z3188,Z7488,Z3188,Z3188⟩⟩,⟨⟨Z682,(R (R Z4751 u20 20) u84 84),Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5406 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6937,Z2652,Z2652⟩,⟨Z3319,(R (R Z7819 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3613,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),(R Z5009 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1933,(R Z5845 u106 106),Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7167 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1271,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1271,Z1271⟩,⟨Z2236,(R (R (R Z6636 u40 40) u44 44) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,(R (R Z4210 u20 20) u84 84),Z502,Z502⟩,⟨Z1400,(R (R Z5275 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6848,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u94 Z3218 94),(R (R Z7617 u40 40) u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z711 94),Z4816,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u88 Z1650 88),Z5531,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2731 113),Z7007,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3375,(R Z7837 u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),Z4903,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5585,Z1789,Z1789⟩,⟨Z2774,(R Z7035 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R (R Z5067 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,(R (R Z6142 u40 40) u104 104),Z2016,Z2016⟩,⟨Z2961,Z7218,Z2961,Z2961⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3873,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1314 u30 30),(R (R Z5219 u20 20) u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2329,(R (R Z6724 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3113,(R (R Z7416 u40 40) u104 104),Z3113,Z3113⟩⟩,⟨⟨Z568,Z4390,Z568,Z568⟩,⟨(R Z1469 u30 30),(R (R Z5306 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6879,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3255 127),(R Z7680 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),Z5724,(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R Z2803 u86 86),(R Z7077 u44 44),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z261,Z3739,Z261,Z261⟩,⟨Z1167,Z5112,Z1167,Z1167⟩,⟨Z2122,(R (R Z6265 u40 40) u104 104),Z2122,Z2122⟩,⟨Z2990,Z7261,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z3994,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1332 94),(R (R Z5237 u20 20) u84 84),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2355,Z6749,Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4638,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1533 94),(R Z5363 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2596 49),Z6908,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7797 u40 40) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z864,(R Z4968 u76 76),Z864,Z864⟩,⟨Z1901,Z5766,Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R (R (R Z7153 u40 40) u44 44) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z291,Z3773,Z291,Z291⟩,⟨Z1236,Z5164,Z1236,Z1236⟩,⟨Z2203,(R Z6482 u116 116),Z2203,Z2203⟩,⟨(R u63 Z3019 63),(R Z7283 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,⟨Z1382,(R (R Z5260 u20 20) u84 84),Z1382,Z1382⟩,⟨(R (R Z2395 u106 106) u112 112),Z6789,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3199 u30 30),Z7601,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z693,(R (R Z4771 u20 20) u84 84),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6943 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3324,(R (R (R Z7823 u40 40) u44 44) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z174,Z3617,Z174,Z174⟩,⟨Z962,(R Z5020 u76 76),Z962,Z962⟩,⟨(R u98 Z1955 98),Z5868,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2912,Z7175,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1282,Z1282⟩,⟨Z2241,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2241,Z2241⟩,⟨Z3068,Z7341,Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4222 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1407,(R (R Z5280 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u49 Z2512 49),Z6854,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u94 Z3222 94),(R Z7631 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z716 94),Z4821,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5540,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R (R Z7017 u40 40) u44 44) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3393,(R (R Z7843 u44 44) u116 116),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R Z7848 u44 44),(R u1 Z6 1)⟩,⟨(R u15 Z731 15),(R Z4842 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5556,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨Z2753,Z7023,Z2753,Z2753⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3647,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z969,(R Z5054 u76 76),Z969,Z969⟩,⟨(R u98 Z1967 98),(R Z6012 u44 44),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2927 49),Z7189,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3843,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1288,Z1288⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6652 u40 40) u104 104),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3082,Z7376,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4246 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1421,(R (R Z5287 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u49 Z2524 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),Z7659,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z35,Z35⟩,⟨(R u79 Z754 79),(R Z4911 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R Z5625 u106 106),Z1800,Z1800⟩,⟨Z2779,Z7044,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5074 u86 86),Z1095,Z1095⟩,⟨(R Z2028 u104 104),Z6168,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2972,(R Z7224 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u88 Z396 88),Z3880,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1320 94),(R (R Z5225 u20 20) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2342,Z6731,Z2342,Z2342⟩,⟨(R Z3121 u116 116),Z7433,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z582,Z4482,Z582,Z582⟩,⟨(R u94 Z1480 94),(R Z5329 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2546 49),Z6889,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R Z7686 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3517,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u79 Z792 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5732 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2811 63),(R Z7102 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z269,Z3758,Z269,Z269⟩,⟨(R u88 Z1216 88),Z5130,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6344,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3002,(R Z7267 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4030,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z5245 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u48 Z2360 48),(R (R Z6757 u40 40) u104 104),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3164 127),(R (R Z7480 u44 44) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4733 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1545 94),(R Z5372 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2610 49),Z6915,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z139,Z3577,Z139,Z139⟩,⟨Z889,(R Z4980 u76 76),Z889,Z889⟩,⟨(R Z1918 u97 97),(R Z5817 u106 106),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2860,(R Z7158 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R Z298 u86 86),Z3799,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1260,(R Z5176 u106 106),Z1260,Z1260⟩,⟨Z2217,(R (R Z6604 u40 40) u104 104),Z2217,Z2217⟩,⟨(R u63 Z3036 63),Z7289,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z478,(R (R (R Z4190 u20 20) u84 84) u86 86),Z478,Z478⟩,⟨Z1390,(R (R Z5266 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6814,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3210 94),(R Z7609 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z702,(R (R Z4779 u20 20) u84 84),Z702,Z702⟩,⟨(R (R Z1627 u24 24) u30 30),Z5502,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2700,(R (R Z6975 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3351,(R (R Z7828 u40 40) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4866,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z5563,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2762,(R (R Z7028 u44 44) u116 116),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),Z3661,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1046,(R (R Z5060 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1977,(R (R Z6073 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z7195 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z3854,Z349,Z349⟩,⟨Z1296,(R (R Z5208 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2303,Z6712,Z2303,Z2303⟩,⟨(R Z3094 u44 44),(R (R (R Z7380 u40 40) u104 104) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4266 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5296 u20 20) u84 84) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2529 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z7668 u40 40) u44 44) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z759 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u97 97),Z5650,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2790,Z7049,Z2790,Z2790⟩⟩,⟨⟨Z244,Z3713,Z244,Z244⟩,⟨(R Z1153 u24 24),(R Z5087 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2086,Z6204,Z2086,Z2086⟩,⟨Z2981,(R Z7233 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1325 94),(R (R Z5229 u20 20) u84 84),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2347,Z6736,Z2347,Z2347⟩,⟨(R u63 Z3125 63),Z7459,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,Z4522,Z618,Z618⟩,⟨Z1490,(R (R Z5333 u86 86) u106 106),Z1490,Z1490⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6897,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u63 Z3265 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1887,Z5738,Z1887,Z1887⟩,⟨(R u63 Z2826 63),Z7112,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z273,Z3762,Z273,Z273⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5143,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2143,(R Z6432 u44 44),Z2143,Z2143⟩,⟨(R Z3012 u106 106),(R (R Z7274 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z460,(R Z4066 u76 76),Z460,Z460⟩,⟨Z1369,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1369,Z1369⟩,⟨(R u48 Z2364 48),Z6763,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3177,Z7484,Z3177,Z3177⟩⟩,⟨⟨Z669,(R Z4740 u76 76),Z669,Z669⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5383 u86 86) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2635 113),Z6923,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R Z3316 u112 112),(R Z7815 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z150,Z3591,Z150,Z150⟩,⟨(R Z914 u84 84),(R Z5004 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1923 u97 97),Z5837,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7164 u44 44) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3813,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1265,Z5191,Z1265,Z1265⟩,⟨Z2224,(R (R Z6629 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u127 Z3050 127),Z7295,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z484,(R (R Z4202 u20 20) u84 84),Z484,Z484⟩,⟨Z1395,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6824 u44 44),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3214,(R (R Z7614 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z706,Z4799,Z706,Z706⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5519,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2717 49),Z6981,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3357,(R (R Z7832 u40 40) u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),(R Z4888 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R Z5571 u106 106),Z1782,Z1782⟩,⟨Z2769,Z7032,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z207 1),Z3672,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),(R (R Z5064 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6120,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),Z7200,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3863,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R (R Z5213 u20 20) u84 84),Z1303,Z1303⟩,⟨(R Z2321 u47 47),Z6719,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3107,(R Z7390 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z557 79),(R Z4302 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5302 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R Z6876 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1817 u97 97),Z5706,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2800,(R (R Z7061 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z251,Z3722,Z251,Z251⟩,⟨(R u88 Z1159 88),Z5106,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2107,(R Z6216 u44 44),Z2107,Z2107⟩,⟨Z2987,Z7257,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),Z3978,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1329,(R (R Z5234 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u48 Z2351 48),Z6744,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3139 63),(R (R Z7468 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4561 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1529 94),(R Z5341 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6902,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨(R u63 Z3269 63),(R Z7794 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4955 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,Z5752,Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R (R Z7145 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3767,Z284,Z284⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5155,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2158 u34 34) u44 44),(R (R Z6468 u40 40) u104 104),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R Z3016 u106 106),Z7279,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,⟨Z1376,(R (R Z5257 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2382,Z6785,Z2382,Z2382⟩,⟨Z3189,(R (R Z7571 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z686,Z4754,Z686,Z686⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5410 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2653,(R (R Z6939 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3320,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3614,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z941 u20 20),(R Z5010 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1934,(R Z5846 u106 106),Z1934,Z1934⟩,⟨(R u88 Z2889 88),Z7168,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3826,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1273,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1273,Z1273⟩,⟨Z2237,(R (R Z6637 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z7334,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4211 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1401,(R (R Z5276 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3219 94),(R Z7623 u44 44),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4817,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u88 Z1652 88),Z5533,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2732 113),Z7008,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3378,Z7838,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,Z5599,Z1796,Z1796⟩,⟨Z2775,Z7036,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,(R (R Z5068 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2019,(R (R Z6144 u40 40) u104 104),Z2019,Z2019⟩,⟨Z2965,Z7219,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),Z3874,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1315 94),(R (R Z5220 u20 20) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2330,(R Z6726 u44 44),Z2330,Z2330⟩,⟨Z3116,(R (R Z7427 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z573,(R Z4393 u106 106),Z573,Z573⟩,⟨(R Z1470 u30 30),(R (R Z5310 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,(R Z6881 u116 116),Z2541,Z2541⟩,⟨(R u127 Z3256 127),(R Z7681 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u98 Z1846 98),(R Z5725 u106 106),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2804 u86 86),Z7080,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z262,Z3741,Z262,Z262⟩,⟨Z1168,Z5114,Z1168,Z1168⟩,⟨Z2125,(R (R Z6266 u40 40) u104 104),Z2125,Z2125⟩,⟨Z2991,(R Z7262 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4002,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1333 94),(R (R Z5238 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2356,Z6751,Z2356,Z2356⟩,⟨(R u127 Z3153 127),(R (R Z7472 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4653 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1536 94),(R Z5364 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2597 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7798 u40 40) u44 44) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z885 u20 20),(R Z4970 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1905,(R Z5769 u106 106),Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R (R Z7154 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3774,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1238,(R Z5165 u106 106),Z1238,Z1238⟩,⟨Z2204,Z6488,Z2204,Z2204⟩,⟨(R u63 Z3023 63),(R (R Z7284 u44 44) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z473,Z4170,Z473,Z473⟩,⟨Z1383,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1383,Z1383⟩,⟨(R (R Z2396 u106 106) u112 112),Z6791,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R Z3200 u30 30),Z7603,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4773 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5441,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u20 20),Z6945,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3325,(R (R (R (R Z7824 u40 40) u44 44) u104 104) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z180,Z3618,Z180,Z180⟩,⟨(R Z964 u84 84),(R (R Z5037 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1956 98),(R (R Z5926 u40 40) u104 104),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2914 49),Z7176,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1283,Z1283⟩,⟨Z2276,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2276,Z2276⟩,⟨Z3071,(R (R Z7363 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4226 u20 20) u84 84) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1410,(R (R Z5282 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u49 Z2513 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u94 Z3223 94),(R (R Z7653 u40 40) u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4823,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u98 Z1750 98),(R Z5544 u106 106),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2743 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3394,(R Z7844 u44 44),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35022 ok35022)
