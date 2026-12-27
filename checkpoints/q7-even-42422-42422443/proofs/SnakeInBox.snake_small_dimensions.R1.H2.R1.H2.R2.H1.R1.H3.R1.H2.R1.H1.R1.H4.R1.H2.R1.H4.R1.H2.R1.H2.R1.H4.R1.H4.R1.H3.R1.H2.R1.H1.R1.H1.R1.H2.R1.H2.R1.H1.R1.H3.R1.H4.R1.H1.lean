import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s35108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8560172032700990390284) (lf 57349)) (node (lf 127005338443943) (lf 7084306408210998558736) (lf 1044949469739221040) (lf 127005338443943)) (node (lf 963883583311200390) (lf 864786791067549742) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676933) (lf 909832140035276850) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7231952420594004721684) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 756690501989793816) (lf 8707746009480191049784) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 8043708263219759530048) (lf 114912858300615) (lf 114912858300615)) (node (lf 1076488969238724782) (lf 1062977062656868447) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 107214866432024) (lf 1098971775351734308) (lf 12013756563)) (node (lf 101717107957927) (lf 981902372551442456) (lf 8707908145663846449220) (lf 101717107957927)) (node (lf 64327135043605) (lf 105013292728328) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 1062942977795899400) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638221) (lf 1135014320964337722) (lf 936839987327270950) (lf 103914654638221)) (node (lf 8389107741) (lf 1134992876326748188) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 1044956066809085960) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3506497) (lf 8707854071681992327180) (lf 1335435)) (node (lf 26940786663433) (lf 7084369458605781860368) (lf 8707691962986127622194) (lf 26940786663433)) (node (lf 5436383241) (lf 981880383795314734) (lf 5436383241) (lf 5436383241)) (node (lf 1908841) (lf 909832140706365500) (lf 1908841) (lf 1908841))) (node (node (lf 1140973579) (lf 3408249) (lf 8707709960891962720276) (lf 1140973579)) (node (lf 35737416572945) (lf 981877083783626776) (lf 9003002001051137835064) (lf 35737416572945)) (node (lf 44535523155985) (lf 981897974504865868) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 1044912086343319560) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558702747780) (lf 864780749122306076) (lf 1044932977064558628) (lf 116558702747780)) (node (lf 8120639543) (lf 756690506821730332) (lf 9003056054142271029322) (lf 8120639543)) (node (lf 1761367) (lf 120952655151112) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 909824986230177800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 116561319460940) (lf 9003056034351061729318) (lf 221207)) (node (lf 1581247) (lf 837761897184313384) (lf 1581247) (lf 1581247)) (node (lf 1135028616763703452) (lf 105015977410596) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178761) (lf 8707529812508821061644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 1044916484390027284) (lf 10000375941)) (node (lf 128105521160359) (lf 7896071233846752313360) (lf 8117459203021131530290) (lf 128105521160359)) (node (lf 129207314768011) (lf 1135007169977614390) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7748569341049868779540) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 981884780365135896) (lf 8117477222917199183932) (lf 1089971177395601554)) (node (lf 120410953392339) (lf 8053981260) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 1062930883167813640) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269787) (lf 107213658980392) (lf 891820483057057828) (lf 1269787)) (node (lf 105565532897448) (lf 7084387479601361141788) (lf 9003074085033454960744) (lf 105565532897448)) (node (lf 991317) (lf 860290892316508172) (lf 991317) (lf 991317)) (node (lf 139104664395965) (lf 882808885621522440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564815) (lf 119859854639194) (lf 846774590507466800) (lf 1564815)) (node (lf 1153027620231151776) (lf 8043708250025619996712) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942187) (lf 129749620613156) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 846753699786522636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751602697) (lf 3391835) (lf 945837291111579668) (lf 2751602697)) (node (lf 15772115115) (lf 9298086833846011674640) (lf 9003001997752602951730) (lf 15772115115)) (node (lf 59928820162629) (lf 102262635069498) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749317144652) (lf 945870277333106768) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 87970662170764) (lf 927848735286345744) (lf 91262686642212) (lf 87970662170764)) (node (lf 3825508373) (lf 113254932774936) (lf 9002902928456405270596) (lf 3825508373)) (node (lf 5704933397) (lf 963886876006727764) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 134148203511816) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 107214061633582) (lf 990906273405468708) (lf 33537050976269)) (node (lf 138001260109979) (lf 85769960652828) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 105013292859412) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 909835981346619400) (lf 974943) (lf 974943))) (node (node (lf 352291) (lf 79172353589264) (lf 1044938474622779440) (lf 352291)) (node (lf 125358554259650) (lf 6863008546213539004462) (lf 125358554259650) (lf 125358554259650)) (node (lf 8929278100447367282850) (lf 103360468844592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 6936804511016068513804) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 8707754992490189996044) (lf 155659)) (node (lf 127005875364007) (lf 756683910288834576) (lf 1044956066809086000) (lf 127005875364007)) (node (lf 5436399685) (lf 864786793483468846) (lf 5436399685) (lf 5436399685)) (node (lf 7047274567) (lf 1044940128856637490) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 7748461254658811691028) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 85767007469592) (lf 7674755362948341383224) (lf 131403384938639)) (node (lf 114912858267791) (lf 954868682172563520) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 1099008059235991647) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1946361877) (lf 113262784528408) (lf 107756703318052) (lf 1946361877)) (node (lf 135802102669479) (lf 119854284357656) (lf 8707773038774536716358) (lf 135802102669479)) (node (lf 134704470319301) (lf 12818186248) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315707) (lf 103358119936008) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730837) (lf 954870336271843392) (lf 6936777503711955402790) (lf 121508719730837)) (node (lf 12685107357) (lf 783718699239850024) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 990896931314827284) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105597) (lf 1099005860212703240) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 9003074034455920082956) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 819734304535265296) (lf 8707709977384637136946) (lf 57727112241161)) (node (lf 860241) (lf 1135002771931463726) (lf 860241) (lf 860241)) (node (lf 8121032745) (lf 1044938474623066172) (lf 8121032745) (lf 8121032745))) (node (node (lf 5301723147) (lf 3539321) (lf 7674728321559367811092) (lf 5301723147)) (node (lf 11215908654132681310224) (lf 819750793317302296) (lf 7305793462074738245692) (lf 11215908654132681310224)) (node (lf 7583965261) (lf 963886874261880908) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 747678904554258440) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 89620667564060) (lf 882806686598234148) (lf 5838921751)) (node (lf 4362543145) (lf 6862972507520915324956) (lf 8560280156475442823248) (lf 4362543145)) (node (lf 135804116066455) (lf 134148203733000) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 1044932977064558600) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778263) (lf 13087211596) (lf 7231925411090868355114) (lf 778263)) (node (lf 1581121) (lf 7896071247040891846696) (lf 1581121) (lf 1581121)) (node (lf 17248788689) (lf 108864469516324) (lf 17248788689) (lf 17248788689)) (node (lf 3293453) (lf 801717702841630732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 6936723450620822208532) (lf 1543577607)) (node (lf 127555698237606) (lf 9298023783451228373008) (lf 7748542335944778924082) (lf 127555698237606)) (node (lf 1053962173196812426) (lf 981884781841825846) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 1044943972181205062) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 89619861536784) (lf 9002947938064399990804) (lf 26939175837705)) (node (lf 3825623077) (lf 102259682131992) (lf 9002947960054632546364) (lf 3825623077)) (node (lf 120410819158163) (lf 8043735292514105196622) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554908754148) (lf 3221520392) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 1044942872669356068) (lf 6107389979)) (node (lf 12886417576) (lf 837755300651417628) (lf 12886417576) (lf 12886417576)) (node (lf 1549304248285167640) (lf 909832137485139980) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9445872513900345000124) (lf 990895278289027080) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346525) (lf 138551552344184) (lf 1044932977064558640) (lf 4362346525)) (node (lf 581699) (lf 8043735271623384268840) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 105014769352746) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 936825693676109836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3244381) (lf 1098959680723877908) (lf 2885787659)) (node (lf 15906349227) (lf 954842293893496848) (lf 7231970454783723536440) (lf 15906349227)) (node (lf 59928820162573) (lf 9298113878533520130106) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484331) (lf 1062963868517261392) (lf 16980484331) (lf 16980484331))) (node (node (lf 114359947894924) (lf 963877532305375248) (lf 882796790993436708) (lf 114359947894924)) (node (lf 7852236837) (lf 7516815384) (lf 8707773037675025088580) (lf 7852236837)) (node (lf 64327135158341) (lf 116556286525524) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147497) (lf 882796790993436680) (lf 8121147497) (lf 8121147497))) (node (node (lf 85835946946058649289785356) (lf 878307492667850806) (lf 1044950569250865188) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 927827292662120476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 105013292957716) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 1044943972181000200) (lf 2105591) (lf 2105591))) (node (node (lf 1466531) (lf 6420169578360718196752) (lf 909834881834975280) (lf 1466531)) (node (lf 1026937276495052932) (lf 7896026214343152943150) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 114355585286192) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 8117396131735627300876) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8707773006888699510796) (lf 1204357)) (node (lf 8486322021408760414342) (lf 7084333429808762830864) (lf 1099005860212703280) (lf 8486322021408760414342)) (node (lf 663623) (lf 95665028431918) (lf 663623) (lf 663623)) (node (lf 16577798375) (lf 1098976173398679602) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 3457393) (lf 9002839851673342902292) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 85769960259608) (lf 9002920936257845018680) (lf 1071961176664227982)) (node (lf 1071971074416656582) (lf 963875881427320896) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111225898279995991998988336) (lf 801717702841434120) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 83418980732527781374738436) (lf 119859854393368) (lf 129749620228132) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 138546787516440) (lf 8707854103567829532742) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 101161445556232) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298289549712696230074) (lf 114354578391048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939732) (lf 107215269527616) (lf 8560136018197622521894) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 9297942731852075089960) (lf 16980123837) (lf 16980123837)) (node (lf 14832853205) (lf 1062954525352886292) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 6567707499954620760076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 801722100888141844) (lf 2483101701)) (node (lf 31338833158153) (lf 837748700628860944) (lf 7674728338052042227762) (lf 31338833158153)) (node (lf 1663051) (lf 8043645207327418089526) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 909834883244310596) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731956871) (lf 3391869) (lf 8707745989688981749780) (lf 9731956871)) (node (lf 3959873587) (lf 954858784151683096) (lf 8560172059089269456956) (lf 3959873587)) (node (lf 14027448465) (lf 1135023662652096588) (lf 14027448465) (lf 14027448465)) (node (lf 16309182643) (lf 828743699054886920) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 878297596123529256) (lf 1062950674377408548) (lf 14429642887)) (node (lf 8120639529) (lf 8043564128240474112028) (lf 9003056057440805912656) (lf 8120639529)) (node (lf 135254360244374) (lf 666609717040283660) (lf 135254360244374) (lf 135254360244374)) (node (lf 141304224719085) (lf 882806686598234120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319063) (lf 963886881576763476) (lf 7305793452179133595690) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 9298023796645367906344) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17181671584) (lf 114355585286180) (lf 17181671584) (lf 17181671584)) (node (lf 3457297) (lf 909804095509135372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 6936741465019331723284) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 981863889644388368) (lf 7748569357542543196210) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 864793388137316410) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250187) (lf 945866978798223434) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398537) (lf 783715955024183312) (lf 9002956945263654748180) (lf 44533509398537)) (node (lf 4094058517) (lf 1135009369000722456) (lf 8707908141265799938108) (lf 4094058517)) (node (lf 8043744303020015894674) (lf 963883577471844430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138554908639444) (lf 107756703219720) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 14698127515) (lf 927848737299611694) (lf 1044943972181000228) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 864776897878818844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 990896930777956364) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056891) (lf 891820483057057800) (lf 1056891) (lf 1056891))) (node (node (lf 10805813393) (lf 819734300642705424) (lf 891813885987192880) (lf 10805813393)) (node (lf 1630403) (lf 963862686750916648) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 990896932791222314) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1062926485121531916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10403029131) (lf 3514795) (lf 7305712375291212873748) (lf 10403029131)) (node (lf 15839232170) (lf 963849493148254224) (lf 8707709980683172020280) (lf 15839232170)) (node (lf 59929625468941) (lf 1135009369001164858) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 1062964968028889170) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 89619862323216) (lf 1044926379994693668) (lf 5570207763)) (node (lf 11363716799950966112292) (lf 981897974504865816) (lf 8707800059272789360708) (lf 11363716799950966112292)) (node (lf 7852499029) (lf 981902374564741206) (lf 7852499029) (lf 7852499029)) (node (lf 8121032761) (lf 1044926379994693640) (lf 8121032761) (lf 8121032761))) (node (node (lf 85837127663780156267462668) (lf 107214598504502) (lf 1098999263142838308) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 954848890963263516) (lf 35738222026781) (lf 35738222026781)) (node (lf 1126020867820175514) (lf 860288693830090772) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056431) (lf 1044946171204288520) (lf 2056431) (lf 2056431))) (node (node (lf 56627600613383) (lf 702640711807500304) (lf 1044942872669356080) (lf 56627600613383)) (node (lf 5839052807) (lf 9297978763947629002798) (lf 5839052807) (lf 5839052807)) (node (lf 7315693605) (lf 129755190755376) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 7305757406889440149516) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8707800028486463782924) (lf 1204359)) (node (lf 31338833174565) (lf 8043564121643404345360) (lf 7305739413381651562546) (lf 31338833174565)) (node (lf 581641) (lf 954858786031042606) (lf 581641) (lf 581641)) (node (lf 16040911015) (lf 990896933730746424) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537279629) (lf 3178869) (lf 7674692292762348781588) (lf 10537279629)) (node (lf 62125695688745) (lf 92364077334552) (lf 9002947957855609290808) (lf 62125695688745)) (node (lf 1071970524325265550) (lf 1135012667536048192) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679251) (lf 891789696731021320) (lf 7852679251) (lf 7852679251))) (node (node (lf 954848892909928580) (lf 138551552344088) (lf 882803388063301668) (lf 954848892909928580)) (node (lf 1515577) (lf 7084306414808068325404) (lf 8707800062571324244042) (lf 1515577)) (node (lf 990909030104334484) (lf 108858027065352) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68726792364093) (lf 134148203610120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270363) (lf 1135014321366990912) (lf 9002893904764476096550) (lf 270363)) (node (lf 532543) (lf 819747499211669544) (lf 532543) (lf 532543)) (node (lf 121510733455517) (lf 93464864047140) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 891794094777729044) (lf 4630618117)) (node (lf 57728186064937) (lf 837748703581650960) (lf 8707746006181656166450) (lf 57728186064937)) (node (lf 99740291179273090748661770) (lf 963870381587398710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1044942872669577284) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3506557) (lf 7748542319452104507412) (lf 13892706443)) (node (lf 133602945163411) (lf 1135002771930857496) (lf 7674737350748855124028) (lf 133602945163411)) (node (lf 102157552558725185994768402) (lf 1135024762163740748) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389599349) (lf 909808493555515400) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893641) (lf 963877533915988008) (lf 936852081955274788) (lf 1677893641)) (node (lf 66524816023577) (lf 7084369465202851627036) (lf 9003074072938827055186) (lf 66524816023577)) (node (lf 5839167513) (lf 105012756086796) (lf 5839167513) (lf 5839167513)) (node (lf 141304224653501) (lf 990893079265738760) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269903) (lf 981902379597906006) (lf 8560226092389193351210) (lf 1269903)) (node (lf 141300197728441) (lf 92366493548584) (lf 141300197728441) (lf 141300197728441)) (node (lf 876645) (lf 120952655151140) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 1062926485121433612) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 828743699055116308) (lf 13356032135)) (node (lf 12550791339) (lf 7822347307946563190800) (lf 9002947954557074407474) (lf 12550791339)) (node (lf 59929625469003) (lf 9298023806540972556346) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 1044946171204460618) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072136) (lf 878304191582781456) (lf 8707908119275567382548) (lf 82209907429036952849072136)) (node (lf 7852154901) (lf 981890277923356696) (lf 7674737355146901635140) (lf 7852154901)) (node (lf 1744981) (lf 981897976518230094) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 115454224138248) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 1044946171204288548) (lf 14698111115)) (node (lf 138001394393267) (lf 954848888547278876) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 1062954524816015372) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 990899676335603720) (lf 1007735) (lf 1007735))) (node (node (lf 1319057) (lf 927820693310210064) (lf 1062950674377408560) (lf 1319057)) (node (lf 5704884293) (lf 9298140890235679752232) (lf 5704884293) (lf 5704884293)) (node (lf 1925315) (lf 97862910623792) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 8117369110137863028748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624270987) (lf 3309923) (lf 8560090972305744085012) (lf 13624270987)) (node (lf 1433647) (lf 9298140877041540218896) (lf 7674728341350577111096) (lf 1433647)) (node (lf 1695823) (lf 963875879145537600) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1062970471157170268) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 107212852920344) (lf 828755793682972708) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 981901273039798296) (lf 9002956971651933814852) (lf 93694038668630720082395158)) (node (lf 7852433429) (lf 1135024762164019286) (lf 7852433429) (lf 7852433429)) (node (lf 8389615707) (lf 882798990016725000) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 954870335869190202) (lf 801731996492890150) (lf 103914386186381)) (node (lf 68723570860061) (lf 963856090218020892) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 882786897200971796) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 1044949469739221000) (lf 1958079) (lf 1958079))) (node (node (lf 88859811084653856798556166) (lf 702640714223419408) (lf 990900775847247920) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 8043618181331607306286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 828760194346844210) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 7305793435686459179020) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 8707745985290935238668) (lf 90117)) (node (lf 100616656707719) (lf 756683907336044560) (lf 1062963868517138480) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 7822284274044454305838) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547845) (lf 936846585403932722) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3260781) (lf 7305739396888977145876) (lf 1155085)) (node (lf 96218744414351) (lf 783712100156669976) (lf 9002893914660080746552) (lf 96218744414351)) (node (lf 131405666967755) (lf 927847084408291392) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 1099005865245966440) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 107215269134360) (lf 97859890708516) (lf 14161240211)) (node (lf 101717107957911) (lf 117655261069336) (lf 9003056050843736145988) (lf 101717107957911)) (node (lf 121510330785989) (lf 81370235961352) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599003) (lf 1098971775351734280) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682637) (lf 105564055633984) (lf 990883183661023270) (lf 121506840682637)) (node (lf 12953559227) (lf 1134992876326813724) (lf 12953559227) (lf 12953559227)) (node (lf 68725718556749) (lf 936830092729516052) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034801) (lf 1062970465587003400) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3522881) (lf 9003001976861882023948) (lf 1597579)) (node (lf 57727649128487) (lf 819734302119346192) (lf 9002839868166017318962) (lf 57727649128487)) (node (lf 860229) (lf 981880384332185646) (lf 860229) (lf 860229)) (node (lf 8121098345) (lf 909830485197799484) (lf 8121098345) (lf 8121098345))) (node (node (lf 3154255887) (lf 3424633) (lf 9002857866071852417044) (lf 3154255887)) (node (lf 62126769446953) (lf 92366493253656) (lf 8707908139066776682552) (lf 62126769446953)) (node (lf 7583965263) (lf 113257214492748) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 1062926485121237000) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1062947375842476068) (lf 1237015)) (node (lf 35737953558553) (lf 756690507358601244) (lf 9003074068540780544074) (lf 35737953558553)) (node (lf 5839151175) (lf 127556167467016) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792886373586534460) (lf 936846584397053960) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221199) (lf 117660831105100) (lf 9003074048749571244070) (lf 221199)) (node (lf 1564859) (lf 837761897721184296) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 103360468844580) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 9002677717688710758412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 1062930883167944724) (lf 13221601413)) (node (lf 12349415590) (lf 8043645186436697161744) (lf 8560181060790966075442) (lf 12349415590)) (node (lf 1053962173398212802) (lf 927841586313281590) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 945864779774967878) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3441023) (lf 8117504222524730900500) (lf 1187857)) (node (lf 1089973376418857106) (lf 100063074762776) (lf 8560199080687033729084) (lf 1089973376418857106)) (node (lf 133605092925651) (lf 138546787516492) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 1098959680723648520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959660571) (lf 1135014319756378152) (lf 909834881834975268) (lf 3959660571)) (node (lf 12886417590) (lf 837755297698627612) (lf 12886417590) (lf 12886417590)) (node (lf 696345) (lf 882782499154460684) (lf 696345) (lf 696345)) (node (lf 139104127525053) (lf 891816085010481160) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 855771900466610318) (lf 1135026965952036954) (lf 882803388063301680) (lf 855771900466610318)) (node (lf 1153027620231119008) (lf 927833889731887144) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 134153237332004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 882782497342357516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751668233) (lf 3473755) (lf 990873288056373268) (lf 2751668233)) (node (lf 102816082649227) (lf 7896161305839299887120) (lf 8707908135768241799218) (lf 102816082649227)) (node (lf 44535388872717) (lf 1135009369000869946) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408012) (lf 990906280049344592) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 114358941237388) (lf 954852740864573456) (lf 801731996492808228) (lf 114358941237388)) (node (lf 7852204069) (lf 116553870311448) (lf 7674755369545411149892) (lf 7852204069)) (node (lf 51132995625029) (lf 963886876543598676) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 91262686642184) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 1135002774548742190) (lf 1044949469739221028) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 1134992876326453276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 81370236092436) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 936857579513495560) (lf 909407) (lf 909407))) (node (node (lf 417827) (lf 79172890460176) (lf 1062952873400696880) (lf 417827)) (node (lf 116561454579844) (lf 7084369475098456277038) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 107758515421232) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 7674755338759085572108) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 9297915697060171284496) (lf 1062970465587003440) (lf 6715398561535624495238)) (node (lf 581701) (lf 864786794020339758) (lf 581701) (lf 581701)) (node (lf 7047274535) (lf 1062954527366152242) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474236461066) (lf 3375473) (lf 8117396136133673811988) (lf 9887797112474236461066)) (node (lf 855780147877691534) (lf 954848888546885656) (lf 8117477220718175928376) (lf 855780147877691534)) (node (lf 131405666967695) (lf 9298113881832055013440) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991999184976) (lf 666609712007053320) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46731190542357) (lf 116561319460888) (lf 114354578391076) (lf 46731190542357)) (node (lf 100617327796375) (lf 119854821228568) (lf 8117504250012521594950) (lf 100617327796375)) (node (lf 117112149942421) (lf 6375735304) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250203) (lf 107756703318024) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730829) (lf 963877535526600768) (lf 7231925408891845099558) (lf 121508719730829)) (node (lf 16980091067) (lf 7822203205952626606120) (lf 16980091067) (lf 16980091067)) (node (lf 12839492372788973043788) (lf 990873288258060308) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17249050817) (lf 1099008059235991560) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1089541) (lf 3260741) (lf 747678904554389524) (lf 1089541)) (node (lf 31339370061861) (lf 819734305072136208) (lf 9002857882564526833714) (lf 31339370061861)) (node (lf 663561) (lf 837769591349788726) (lf 663561) (lf 663561)) (node (lf 108807751488355205487820840) (lf 1098981670956818492) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301723143) (lf 3187075) (lf 7748515297854340235284) (lf 5301723143)) (node (lf 11216124835161333678120) (lf 837765192095219736) (lf 7674728343549600366652) (lf 11216124835161333678120)) (node (lf 5436448785) (lf 981901273039798348) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 765693303332175880) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 107212853674012) (lf 891813885987192868) (lf 12282159251)) (node (lf 4362543129) (lf 7084333436405832597532) (lf 8707854109065387671632) (lf 4362543129)) (node (lf 135254360342726) (lf 134153237331976) (lf 135254360342726) (lf 135254360342726)) (node (lf 139105067180253) (lf 1062947375842476040) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778255) (lf 963883583041880142) (lf 9002812842170206535722) (lf 778255)) (node (lf 35738222010417) (lf 8043645199630836695080) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832771233) (lf 108858027065380) (lf 14832771233) (lf 14832771233)) (node (lf 3326221) (lf 828739301008506892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 7231871355800711905300) (lf 2617319431)) (node (lf 127555698237606) (lf 927820693310636048) (lf 8117477217419641045042) (lf 127555698237606)) (node (lf 8634058124478159274122) (lf 100063612108854) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1098987168514957382) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 107212047581200) (lf 8117513229723985657876) (lf 44531361882121)) (node (lf 3825623061) (lf 954865381221548056) (lf 9002956967253887303740) (lf 3825623061)) (node (lf 133605361377491) (lf 954876378753957966) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754132) (lf 97859890610184) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10537361555) (lf 878307492130979886) (lf 1062957271447273508) (lf 10537361555)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 909804096918732812) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 1044938474622779400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214797329) (lf 702640708586242064) (lf 1098976173398310960) (lf 2214797329)) (node (lf 614467) (lf 954855487496159272) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 882798991828877354) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 945832893065068556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 6789203541226405904404) (lf 5033271307)) (node (lf 15906201741) (lf 9298113855443775946768) (lf 7453331383668640809016) (lf 15906201741)) (node (lf 59929625468997) (lf 981886980865081402) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484325) (lf 1098992666073096272) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 981891930814890000) (lf 891803990382395428) (lf 1204243)) (node (lf 7852236821) (lf 8053686296) (lf 9002920942854914785348) (lf 7852236821)) (node (lf 46734814781461) (lf 1135023662652325972) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131113) (lf 891803990382395400) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127537679366701088780) (lf 954870335600754742) (lf 1098993765584617508) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 927827293198991388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820241098) (lf 81370236190740) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105583) (lf 1062958370958917640) (lf 2105583) (lf 2105583))) (node (node (lf 10773348921001831055364) (lf 6715317483540607893520) (lf 936856480001851440) (lf 10773348921001831055364)) (node (lf 1630279) (lf 8043600166933097791534) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 115455096930352) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 8560117989505461846028) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 9002920912068589207564) (lf 1335429)) (node (lf 8486322024707295297670) (lf 783705505100316688) (lf 1099008059235991600) (lf 8486322024707295297670)) (node (lf 7047094343) (lf 95665565302830) (lf 7047094343) (lf 7047094343)) (node (lf 15638257863) (lf 882810542673657912) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940491) (lf 3482023) (lf 7231970434992514236436) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 783718697226534936) (lf 8117504242315940200504) (lf 8781505959233624260750)) (node (lf 936862535504150670) (lf 981890279399964736) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279995991730552880) (lf 828739301008310280) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108525670547) (lf 13087146008) (lf 134148203610148) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 138546787581976) (lf 8707908146763358076998) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 107764957872136) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 120952453464072) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939724) (lf 105561169854499) (lf 7305793449980110340134) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 7084369471799921393704) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980353243) (lf 1062930883168428052) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 6789068428839538032652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 828743699055018004) (lf 4630585349)) (node (lf 57728185999397) (lf 7822257235954015617040) (lf 7748515314347014651954) (lf 57728185999397)) (node (lf 50033081294923) (lf 864791191529979958) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108541542568) (lf 936856481008582724) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745239183) (lf 3416479) (lf 9002893894868871446548) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 963865983540641816) (lf 8707746011679214305340) (lf 92487031319406406267060242)) (node (lf 14027440272) (lf 981902372551442508) (lf 14027440272) (lf 14027440272)) (node (lf 9224480056519836713138) (lf 846758097832804360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 837761900606865448) (lf 1098979471933243428) (lf 14429905047)) (node (lf 8120639513) (lf 783712104586002460) (lf 9003074071839315427408) (lf 8120639513)) (node (lf 1108003719927611542) (lf 105012755988492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719069) (lf 891813885987192840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319055) (lf 981901280086278228) (lf 8560172049193664806954) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 927833887450169384) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140752254009504) (lf 115461539381284) (lf 140752254009504) (lf 140752254009504)) (node (lf 3490065) (lf 936825693676011532) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 8707628896098669903892) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 79172354015248) (lf 8117504239017405317170) (lf 10994736874783047434250)) (node (lf 51132458688581) (lf 7822284280641524072506) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 990902981514461258) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907356971112272592904) (lf 878297594512916496) (lf 8560280123490093989908) (lf 82209907356971112272592904)) (node (lf 7852236851) (lf 105558217064472) (lf 9003056046445689634876) (lf 7852236851)) (node (lf 8929188018558074372242) (lf 963883578008715342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 108856349065224) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 963865988708352046) (lf 1062958370958917668) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 864776898415689756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 990868890211549196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 909834881834975240) (lf 1056887) (lf 1056887))) (node (node (lf 12953329821) (lf 837748699420622864) (lf 936849882931986480) (lf 12953329821)) (node (lf 1663171) (lf 963862687287787560) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 990885382885965866) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 6936777489418304241676) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11476770955) (lf 3162467) (lf 7453286327881157722132) (lf 11476770955)) (node (lf 15839084684) (lf 9298122862643030704144) (lf 9002857885863061717048) (lf 15839084684)) (node (lf 100344827939109294114947140) (lf 1135009369001230394) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 1098993765584724050) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 107212048367632) (lf 1062940778772611108) (lf 5570453523)) (node (lf 11363716799950966112276) (lf 113257214492696) (lf 9002947964452679057476) (lf 11363716799950966112276)) (node (lf 6241820693) (lf 9298140915524447191126) (lf 6241820693) (lf 6241820693)) (node (lf 113643749955258445950943288) (lf 1062940778772611080) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736230924) (lf 1135014320695902262) (lf 1062977062656868388) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 9298113862040845713436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1126020317460381850) (lf 828743701672427540) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056383) (lf 1062960569982205960) (lf 2056383) (lf 2056383))) (node (node (lf 56628003266567) (lf 7822122127965194256400) (lf 1062957271447273520) (lf 56628003266567)) (node (lf 56630687948871) (lf 7084387489496965791790) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 134153237332016) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 7674692288364302270476) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 9002947933666353479692) (lf 1335431)) (node (lf 22542605918217) (lf 783705507516235792) (lf 7674674294856513683506) (lf 22542605918217)) (node (lf 7047012361) (lf 954858786567913518) (lf 7047012361) (lf 7047012361)) (node (lf 16577781959) (lf 1044936275599810616) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246853) (lf 3277173) (lf 7748479269057321205780) (lf 10537246853)) (node (lf 35737416622097) (lf 927833887449874456) (lf 9002956965054864048184) (lf 35737416622097)) (node (lf 1712209) (lf 1135012667536113728) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 909804095508938760) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558702747794) (lf 756694358065217564) (lf 891810587452260388) (lf 116558702747794)) (node (lf 4362543159) (lf 756690504405811228) (lf 8560280153176907939914) (lf 4362543159)) (node (lf 1098999269653364884) (lf 111057050353672) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672658419804) (lf 828760191729549320) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270359) (lf 113262784528460) (lf 8560181054193896308774) (lf 270359)) (node (lf 516155) (lf 7084387486198430908456) (lf 516155) (lf 516155)) (node (lf 16980353237) (lf 12818186276) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 909808493555646484) (lf 2483200005)) (node (lf 57727649128457) (lf 9297996761853464100880) (lf 9002893911361545863218) (lf 57727649128457)) (node (lf 99740291233316286277107722) (lf 981884780365316150) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449976939) (lf 1062957271447494724) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 3539325) (lf 8560199058696801173524) (lf 11745222791)) (node (lf 133603213598867) (lf 864791188308672536) (lf 8560181066288524214332) (lf 133603213598867)) (node (lf 102158438002440724053245970) (lf 119854284357708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131109) (lf 936830091722391560) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 92369916395560) (lf 990895278289027108) (lf 3825410069)) (node (lf 66524279021593) (lf 819740899189112860) (lf 8707908158857985982556) (lf 66524279021593)) (node (lf 991319) (lf 76972189679628) (lf 991319) (lf 991319)) (node (lf 141304224522429) (lf 1044936275599491080) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564827) (lf 117660831318102) (lf 9003001993354556440618) (lf 1564827)) (node (lf 869299194305118368) (lf 92367030419496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942181) (lf 127556167467044) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 1098955282677268492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 891803995751956615) (lf 3211609) (lf 846758097833033748) (lf 891803995751956615)) (node (lf 11745452171) (lf 7896134284241535614992) (lf 8560235103986494619698) (lf 11745452171)) (node (lf 51132458688525) (lf 963872580610654266) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930661) (lf 1062960575552520266) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 82209907429036952849055752) (lf 864780748316999696) (lf 9003056024455457079316) (lf 82209907429036952849055752)) (node (lf 4094107685) (lf 105560632983576) (lf 8117459212916736180292) (lf 4094107685)) (node (lf 6241820755) (lf 9298140911126400680014) (lf 6241820755) (lf 6241820755)) (node (lf 7986667575) (lf 120952453365768) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 95668451278894) (lf 1062960569982205988) (lf 14698373275)) (node (lf 138001394393259) (lf 963856087936237596) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439131) (lf 1062926485121916940) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 1044942872669356040) (lf 1007727) (lf 1007727))) (node (node (lf 1581217) (lf 954842291477086224) (lf 1098979471933243440) (lf 1581217)) (node (lf 5167947781) (lf 92367030714408) (lf 5167947781) (lf 5167947781)) (node (lf 1925283) (lf 105015708942384) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 8560090967907697573900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476885643) (lf 3342691) (lf 8707664924895688933396) (lf 11476885643)) (node (lf 26941189349415) (lf 79172891181072) (lf 7748515317645549535288) (lf 26941189349415)) (node (lf 44535523139655) (lf 105560633081920) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 1062970465587028060) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 92369915805720) (lf 891806189405683748) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 116555749425176) (lf 8560280149878373056580) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 1135026961187274842) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 891806189405683720) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 963877535123947578) (lf 828753594659766310) (lf 121506572230797)) (node (lf 4362575901) (lf 9298122869240100470812) (lf 4362575901) (lf 4362575901)) (node (lf 51133398294557) (lf 891817739512496148) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058960071049406) (lf 1062963868517138440) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 88859811120682653817520134) (lf 702640714760290320) (lf 1044943972181000240) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 837765195719196718) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 860290894866645042) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 7453367388276404027404) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 9002893890470824935436) (lf 286725)) (node (lf 127005875314855) (lf 7822176171160722800656) (lf 990907372917112880) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 7896071250339426730030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008067021611204) (lf 990896933328093234) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 42333143965709) (lf 3309933) (lf 7453313349478921994260) (lf 42333143965709)) (node (lf 131403384971431) (lf 819740897712504856) (lf 8560181064089500958776) (lf 131403384971431)) (node (lf 114912858300559) (lf 7896161332227578953792) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695729) (lf 1099005860212703327) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161436819) (lf 10939367448) (lf 101158828245028) (lf 14161436819)) (node (lf 135802102669491) (lf 117655797940248) (lf 9003074065242245660740) (lf 135802102669491)) (node (lf 134705007206611) (lf 12818087944) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980598971) (lf 97859890708488) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386137229) (lf 107215269232704) (lf 1044926379994775590) (lf 103914386137229)) (node (lf 106115557187741) (lf 6862972514117985091624) (lf 106115557187741) (lf 106115557187741)) (node (lf 51132995575837) (lf 945860935041040404) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034753) (lf 1098999263142838280) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8707908114877520871436) (lf 1335443)) (node (lf 31338833174537) (lf 7822239221555506102288) (lf 7231970451485188653106) (lf 31338833174537)) (node (lf 565257) (lf 95665565597742) (lf 565257) (lf 565257)) (node (lf 66528037642281) (lf 936852082962071612) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301739535) (lf 3449251) (lf 7305793440084505690132) (lf 5301739535)) (node (lf 62125695639569) (lf 92367030124568) (lf 9003056044246666379320) (lf 62125695639569)) (node (lf 5436465169) (lf 113257751363660) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 1098955282677071880) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691192343) (lf 954870333855924252) (lf 1098976173398310948) (lf 3691192343)) (node (lf 66524816023607) (lf 9297915703657241051164) (lf 8560235120479169036368) (lf 66524816023607)) (node (lf 135804116164807) (lf 127550328922120) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245805) (lf 945853783786012680) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778267) (lf 119859854393420) (lf 828755793683021866) (lf 778267)) (node (lf 1564855) (lf 864783492532666408) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 107764957872164) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 747674506507878412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1098959680723779604) (lf 13221666949)) (node (lf 127555698237606) (lf 864770300809052176) (lf 9002902918560800620594) (lf 127555698237606)) (node (lf 981897982089117834) (lf 954863184077553718) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 990900776048754758) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 3473791) (lf 8560226080294565445652) (lf 26939175854093)) (node (lf 8929061901273685835922) (lf 100063611633688) (lf 9002920938456868274236) (lf 8929061901273685835922)) (node (lf 118211795902611) (lf 138546787582028) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 91262015537160) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 936856480001851428) (lf 6107144219)) (node (lf 12416630952) (lf 7822257242551085383708) (lf 12416630952) (lf 12416630952)) (node (lf 8120868889) (lf 891789698409218060) (lf 8120868889) (lf 8120868889)) (node (lf 9445872513900345131228) (lf 909830483788398600) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830105) (lf 10939727984) (lf 945853783786012720) (lf 2214830105)) (node (lf 1597507) (lf 927833890268758056) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 134148203995172) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 891789696731316236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 1044916484390125588) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 8043735258429244735504) (lf 9003056040948131495986) (lf 8633913991695749628042)) (node (lf 59929625501773) (lf 954865383100809274) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429788191944845590604) (lf 990906273606893648) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 936836693155233932) (lf 954870333050617872) (lf 828753594659684388) (lf 936836693155233932)) (node (lf 7852204053) (lf 117653516156952) (lf 8117477227315245695044) (lf 7852204053)) (node (lf 64327672045651) (lf 9298122900026426048596) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 828753594659684360) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 1135014320159031342) (lf 1062963868517138468) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 7822347314543632957468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 747678908379611156) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 945864778902454280) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368227) (lf 1134986279256260624) (lf 1098981670956531760) (lf 1368227)) (node (lf 125357547602052) (lf 819750794793762862) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 111063492804656) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 7453313345080875483148) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 8117477196528920117260) (lf 1106053)) (node (lf 8486322024707362447522) (lf 6715398548333900709904) (lf 1098999263142838320) (lf 8486322024707362447522)) (node (lf 7047012421) (lf 9298023799943902789678) (lf 7047012421) (lf 7047012421)) (node (lf 6912794663) (lf 1098976173398417458) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474035109892) (lf 3408241) (lf 8560117993903508357140) (lf 9887797112474035109892)) (node (lf 1071961176664260774) (lf 981870486713761816) (lf 8560199078488010473528) (lf 1071961176664260774)) (node (lf 113813078204559) (lf 8043744292016778559552) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184944) (lf 76968229961736) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5704458261) (lf 117658683621400) (lf 120952453464100) (lf 5704458261)) (node (lf 135801968418983) (lf 1135026961187029016) (lf 8560226107782356140102) (lf 135801968418983)) (node (lf 134704470319253) (lf 105015306240008) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250171) (lf 108856349163528) (lf 16846250171) (lf 16846250171))) (node (node (lf 6936696433977169445004) (lf 981891934036115520) (lf 9002812839971183280166) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 783718701655769128) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839352759550854397980) (lf 1044940126843371540) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105537) (lf 666609713080860684) (lf 2105537) (lf 2105537)))) (node (node (node (lf 872488965) (lf 3293509) (lf 765693303332306964) (lf 872488965)) (node (lf 26940786647049) (lf 9297978747454954586128) (lf 7305793456577180106802) (lf 26940786647049)) (node (lf 7047094281) (lf 864791189114060854) (lf 7047094281) (lf 7047094281)) (node (lf 15638249700) (lf 891820491177246788) (lf 15638249700) (lf 15638249700))) (node (node (lf 5301985295) (lf 3219847) (lf 8117450179329202356244) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 864786790262095896) (lf 7748515319844572790844) (lf 11216124826914795094032)) (node (lf 62127843418129) (lf 116555749425228) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315731) (lf 81367081844744) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 936849882931986468) (lf 14429642899)) (node (lf 8120705081) (lf 783712102170083356) (lf 9003002014245277368400) (lf 8120705081)) (node (lf 118211594469526) (lf 134148203995144) (lf 118211594469526) (lf 118211594469526)) (node (lf 139105067180221) (lf 1098976173398310920) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614215221262) (lf 113262784872526) (lf 9002839863767970807850) (lf 86441664369572614215221262)) (node (lf 96716463925156082222497824) (lf 864783494948585512) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 17181671632) (lf 111063492804644) (lf 17181671632) (lf 17181671632)) (node (lf 3375377) (lf 846753699786424332) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 6567806583544469602324) (lf 4764803079)) (node (lf 15570763945) (lf 954842291477512208) (lf 8560199075189475590194) (lf 15570763945)) (node (lf 44535388921925) (lf 1135007169977909302) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 936859785985917002) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 878287698908119056) (lf 8560235087493820203028) (lf 44533509398541)) (node (lf 7852204083) (lf 102262098051096) (lf 8560280145480326545468) (lf 7852204083)) (node (lf 133605092909203) (lf 9298113889528636407886) (lf 133605092909203) (lf 133605092909203)) (node (lf 134706416615636) (lf 101158828146696) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10537361547) (lf 95668450983982) (lf 1098986069003108388) (lf 10537361547)) (node (lf 94902964506261946789871642) (lf 864776895462899740) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278219) (lf 936825694683004940) (lf 51133398278219) (lf 51133398278219)) (node (lf 9335178535360133824700) (lf 1062952873400696840) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362346521) (lf 756683904919994384) (lf 846777889042399280) (lf 4362346521)) (node (lf 680003) (lf 954855488033030184) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 936842187357421610) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 990868890009862156) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033517067) (lf 3293533) (lf 6936777493816350752788) (lf 5033517067)) (node (lf 15906349197) (lf 8043744265628499492880) (lf 7674692312553558081592) (lf 15906349197)) (node (lf 51132458639373) (lf 981886981401952314) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554371817700) (lf 990907373118521426) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1543675923) (lf 89619862257680) (lf 936839987327189028) (lf 1543675923)) (node (lf 7852040213) (lf 138546787221528) (lf 8117504248913009967172) (lf 7852040213)) (node (lf 64327135158293) (lf 1135023662652391508) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131065) (lf 936839987327189000) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663781805736280084) (lf 100066497790006) (lf 1044956066809085988) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 7896161312436369653788) (lf 1548349) (lf 1548349)) (node (lf 990912328639266970) (lf 860285395295158292) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105535) (lf 1098987168514752520) (lf 2105535) (lf 2105535))) (node (node (lf 1368103) (lf 6862891436130552741904) (lf 945863679390810160) (lf 1368103)) (node (lf 5839118407) (lf 819750797209681966) (lf 5839118407) (lf 5839118407)) (node (lf 7852630117) (lf 120959097602096) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 8707691942095406694412) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 8117504218126684389388) (lf 1597573)) (node (lf 1384489) (lf 7822203192758487072784) (lf 6936804531906789441586) (lf 1384489)) (node (lf 5436399625) (lf 1135002771931103278) (lf 5436399625) (lf 5436399625)) (node (lf 15638257831) (lf 882806688410271800) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 3506545) (lf 7305757411287486660628) (lf 10537246859)) (node (lf 35737416622121) (lf 837761893560287256) (lf 8560226100085774745656) (lf 35737416622121)) (node (lf 1071971074416656526) (lf 981890279936835648) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111225898279994892218925104) (lf 846753699786227720) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108525670533) (lf 10939727896) (lf 828760191729549348) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 6420223628153316507676) (lf 9003056051943247773766) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 107758515421192) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366109) (lf 127550328537096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414155484147122316) (lf 105564055994432) (lf 7674728331454972461094) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 819747496258879528) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 1098983322371915796) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 6936642381429482881036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 846758097832935444) (lf 1409392645)) (node (lf 57727112224777) (lf 8043618164838932889616) (lf 8117450195821876772914) (lf 57727112224777)) (node (lf 99740291233317385855918146) (lf 864791192066850870) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638249640) (lf 945863680263340100) (lf 15638249640) (lf 15638249640))) (node (node (lf 13892722831) (lf 3441021) (lf 8560181044298291658772) (lf 13892722831)) (node (lf 102816619585683) (lf 95665028186136) (lf 9002893916859104002108) (lf 102816619585683)) (node (lf 1728595) (lf 117655261069388) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 882786895388639240) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 864783498371137576) (lf 882808885621522468) (lf 963870385950048390)) (node (lf 35737953443865) (lf 783712105122873372) (lf 9003002015344788996178) (lf 35737953443865)) (node (lf 712789) (lf 76972189581324) (lf 712789) (lf 712789)) (node (lf 141304224719037) (lf 909828284765110280) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 116561319755860) (lf 8560181056392919564330) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 954855485617045544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17181573280) (lf 115455096930340) (lf 17181573280) (lf 17181573280)) (node (lf 3522833) (lf 990868890009763852) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 9002776801278559600660) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 79172890886160) (lf 8560226096787239862322) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 864793390553235514) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429028706310520840) (lf 819744752043212816) (lf 8707854076080038838292) (lf 82209907429028706310520840)) (node (lf 3422855189) (lf 954868679756480536) (lf 9003074060844199149628) (lf 3422855189)) (node (lf 8929206032956583854226) (lf 9298122896727891165262) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147507) (lf 111055640756232) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111123) (lf 963877534318641198) (lf 1098987168514752548) (lf 14698111123)) (node (lf 103916399648939) (lf 9298023790048298139676) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 1044940126306500620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 936856480001851400) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 864770297587499024) (lf 990893079265738800) (lf 1319069)) (node (lf 1728707) (lf 981877085260431400) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1098971775352168490) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 7231925394598193938444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624254603) (lf 3228003) (lf 7674647256766074994708) (lf 13624254603)) (node (lf 129754989936780) (lf 981863891120898064) (lf 7305793459875714990136) (lf 129754989936780)) (node (lf 100344827939109294114947084) (lf 927847081589702720) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 1044956072647655516) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 1098969576328445988) (lf 10134659219)) (node (lf 1499191) (lf 113257751363608) (lf 8117513256112264724548) (lf 1499191)) (node (lf 7852433477) (lf 117655798153302) (lf 7852433477) (lf 7852433477)) (node (lf 2056315) (lf 1098969576328445960) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 878307492936286266) (lf 1099005860212703268) (lf 86322065875085)) (node (lf 4094124061) (lf 8043744272225569259548) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 860290892853379092) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1098989367538040840) (lf 2023663) (lf 2023663))) (node (node (lf 88858040197222780681601030) (lf 7895909104260166680592) (lf 1098986069003108400) (lf 88858040197222780681601030)) (node (lf 56630151012359) (lf 837765193303277614) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852564517) (lf 134148203995184) (lf 7852564517) (lf 7852564517)) (node (lf 3522863) (lf 7748479264659274694668) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 9002956940865608237068) (lf 1597575)) (node (lf 57727112241189) (lf 783705508053106704) (lf 8117396152626348228658) (lf 57727112241189)) (node (lf 663621) (lf 963865985285799982) (lf 663621) (lf 663621)) (node (lf 16577781927) (lf 1098983324787834936) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 3252619) (lf 8117414150532183326740) (lf 702640716170477700)) (node (lf 62126769446959) (lf 954855485616750616) (lf 8560280143281303289912) (lf 62126769446959)) (node (lf 5436465229) (lf 954876376337989708) (lf 5436465229) (lf 5436465229)) (node (lf 7986896979) (lf 936825693675814920) (lf 7986896979) (lf 7986896979))) (node (node (lf 116558232961156) (lf 783715955829489692) (lf 909824986230177828) (lf 116558232961156)) (node (lf 3825655849) (lf 7600815248872875294748) (lf 8707854105766852788298) (lf 3825655849)) (node (lf 1098995421161226388) (lf 114355585286152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672658419772) (lf 882803388063301640) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270351) (lf 116553870311459) (lf 8560226090190170095654) (lf 270351)) (node (lf 516151) (lf 7600896320263237877800) (lf 516151) (lf 516151)) (node (lf 14832803997) (lf 6375735332) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 7748299120674179547148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 936830091722522644) (lf 4630683653)) (node (lf 57728185999369) (lf 864770298393133072) (lf 7453376416366379712562) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 100063074943030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255283307) (lf 1098986074036666436) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706439) (lf 3359103) (lf 8707773011286746021908) (lf 13892706439)) (node (lf 837769598262853778) (lf 100060658843672) (lf 8707755018878469062716) (lf 837769598262853778)) (node (lf 102158438020455122562727954) (lf 119854821228620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 945837291111350280) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410057) (lf 107213658914856) (lf 1044938474622779428) (lf 3825410057)) (node (lf 106115288719529) (lf 819740901605031964) (lf 9003056064037875679324) (lf 106115288719529)) (node (lf 712729) (lf 860285394758287372) (lf 712729) (lf 712729)) (node (lf 139104664527069) (lf 1062950674377408520) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 117660831383638) (lf 9003074050948594499626) (lf 1237135)) (node (lf 1153027620231151800) (lf 1134999473396219944) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 127550328922148) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 9002758782482003574796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3277145) (lf 882786895388868628) (lf 22541666230281)) (node (lf 15772016811) (lf 8043708236831480463376) (lf 9002956961756329164850) (lf 15772016811)) (node (lf 59928551710733) (lf 981886979388571706) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1062960569982378058) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059469) (lf 878307490117713936) (lf 9003074038853966594068) (lf 114908697059469)) (node (lf 4094107669) (lf 105561169854488) (lf 8560181070686570725444) (lf 4094107669)) (node (lf 5704933445) (lf 113257751642190) (lf 5704933445) (lf 5704933445)) (node (lf 16577880279) (lf 127550328438792) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 107214061568046) (lf 1098989367538040868) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 981870486714155036) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139083) (lf 1098983321835044876) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 1062957271447273480) (lf 1007711) (lf 1007711))) (node (node (lf 303139) (lf 963849490866044944) (lf 882808885621522480) (lf 303139)) (node (lf 97926681115943859833552900) (lf 1134999473396514856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 101161445556272) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 8707664920497642422284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624369291) (lf 3211625) (lf 9002812830075578630164) (lf 13624369291)) (node (lf 61026184060967) (lf 1134986279256981520) (lf 8117450199120411656248) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 105561169952832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 1098999268176199772) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 95668450738200) (lf 909820588183601188) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 116556286296088) (lf 8707854102468317904964) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 138546787582064) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 909820588183601160) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521223348365) (lf 102265521111098) (lf 846767993437683750) (lf 88521223348365)) (node (lf 8389140541) (lf 981870488727535644) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605901) (lf 891794096455729172) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067577) (lf 1098992666072973320) (lf 8658067577) (lf 8658067577))) (node (node (lf 100617059377319) (lf 6420223621556246741008) (lf 990902974870536240) (lf 100617059377319)) (node (lf 118211393151111) (lf 837765196256067630) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 882810542271004722) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 7674728317161321299980) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 8560181039900245147660) (lf 90119)) (node (lf 100617059360903) (lf 756683909751963664) (lf 1098993765584617520) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 8043645202929371578414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 990889780932476978) (lf 1892455) (lf 1892455))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 7674674278363839266836) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 864776894657298456) (lf 9002902921859335503928) (lf 131403384971407)) (node (lf 131405666967751) (lf 954868681635692608) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722499121) (lf 1099008064269221996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 13086851096) (lf 103358119936036) (lf 1220629)) (node (lf 101717107859607) (lf 1135024762163740696) (lf 8560199086184591867974) (lf 101717107859607)) (node (lf 121510330785941) (lf 6375637000) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315739) (lf 101158828245000) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 927848738507571264) (lf 1098969576328527910) (lf 121506572181645)) (node (lf 139101174472891) (lf 7084333443002902364200) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 945837291984273428) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 1062977062656868360) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3178821) (lf 9003056020057410568204) (lf 1597587)) (node (lf 57728185999399) (lf 8043600150440423374864) (lf 8560136024794692288562) (lf 57728185999399)) (node (lf 7046995977) (lf 1135002771931398190) (lf 7046995977) (lf 7046995977)) (node (lf 7584161833) (lf 990895278490615868) (lf 7584161833) (lf 7584161833))) (node (node (lf 3154239499) (lf 3473785) (lf 7453367392674450538516) (lf 3154239499)) (node (lf 62126769446929) (lf 1134999473395925016) (lf 9003074058645175894072) (lf 62126769446929)) (node (lf 62127843434513) (lf 1135020364117164108) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 81366276538376) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 846777889042399268) (lf 5838675991)) (node (lf 66524279136281) (lf 6715398554930970476572) (lf 9002956978249003581520) (lf 66524279136281)) (node (lf 118211661586583) (lf 129749620613128) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 990889780730806280) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 188431) (lf 10939727948) (lf 6936777505910978658346) (lf 188431)) (node (lf 1564847) (lf 7822284270745919422504) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 107758515421220) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 765688905285795852) (lf 3244301) (lf 3244301)))) (node (node (node (lf 107762072780933) (lf 3408207) (lf 6789149498030877360148) (lf 107762072780933)) (node (lf 15570641062) (lf 864770301345923088) (lf 7674755359649806499890) (lf 15570641062)) (node (lf 1053955576127045770) (lf 954863184614424630) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1044943978019749958) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 3539327) (lf 8707800032884510294036) (lf 26939175854089)) (node (lf 4094107699) (lf 1135007169977434136) (lf 8560226102284798001212) (lf 4094107699)) (node (lf 133605361361107) (lf 7896161339924160348238) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135041812513980628) (lf 93461307228168) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959644179) (lf 837765199141748782) (lf 990899676335603748) (lf 3959644179)) (node (lf 105565532897448) (lf 837755300114546716) (lf 105565532897448) (lf 105565532897448)) (node (lf 991257) (lf 909804095509356556) (lf 991257) (lf 991257)) (node (lf 9445872513900345131196) (lf 936852081955274760) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214830097) (lf 13087211632) (lf 990889780730806320) (lf 2214830097)) (node (lf 565315) (lf 9298086847040151207976) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 860288695038050342) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 909804095509233676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138699) (lf 3178845) (lf 1062930883168043028) (lf 1138699)) (node (lf 12684976269) (lf 954842293356625936) (lf 9003074055346641010738) (lf 12684976269)) (node (lf 51132727140365) (lf 954865383637680186) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788193594314358860) (lf 1044949469739343952) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 114359947894926) (lf 963859940119330832) (lf 846767993437601828) (lf 114359947894926)) (node (lf 4093943829) (lf 119852807847960) (lf 8560199085085080240196) (lf 4093943829)) (node (lf 51132995624981) (lf 981901274516242516) (lf 51132995624981) (lf 51132995624981)) (node (lf 1112522164304265398) (lf 846767993437601800) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 51131384569869) (lf 878304194132918326) (lf 1098992666072973348) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8043708243428550230044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 765693306889125908) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 990900775847247880) (lf 2105595) (lf 2105595))) (node (node (lf 1400995) (lf 6198808649475800924176) (lf 891820483057057840) (lf 1400995)) (node (lf 1026937276495052932) (lf 7822239238048180518958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 111057050353712) (lf 7852597349) (lf 7852597349)) (node (lf 3424553) (lf 7674674273965792755724) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 8560199054298754662412) (lf 1138821)) (node (lf 8486285992611741450374) (lf 6862972500923845558288) (lf 1062977062656868400) (lf 8486285992611741450374)) (node (lf 4765294601) (lf 927837185985052718) (lf 4765294601) (lf 4765294601)) (node (lf 16040927463) (lf 1098983324385181746) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797112474236461060) (lf 3441009) (lf 8707691946493453205524) (lf 9887797112474236461060)) (node (lf 1071961176664260750) (lf 85769423388696) (lf 8707773031077955321912) (lf 1071961176664260750)) (node (lf 131405532717199) (lf 963875880890449984) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225344864161882050265136) (lf 76969035268104) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5704491029) (lf 117660831105048) (lf 127550328537124) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 8053981208) (lf 8560280150977884684358) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 105015708942344) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846119099) (lf 111055640854536) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117288054694580748428) (lf 105564055928896) (lf 8560118003799113007142) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 783718702192640040) (lf 12953559197) (lf 12953559197)) (node (lf 12839492372788570325020) (lf 1044916484390510612) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3162371) (lf 666609713886167052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 81367081975828) (lf 1409359877)) (node (lf 57727649128485) (lf 7084387473004291375120) (lf 7453367409167124955186) (lf 57727649128485)) (node (lf 860169) (lf 7822284278442500816950) (lf 860169) (lf 860169)) (node (lf 128108541542568) (lf 891820484734795844) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731956875) (lf 3375485) (lf 8560172037099036901396) (lf 9731956875)) (node (lf 1466419) (lf 95662612267032) (lf 8117450201319434911804) (lf 1466419)) (node (lf 7583965201) (lf 116556286296140) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 801722100888010760) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 783718705078321192) (lf 1044936275599491108) (lf 12282159239)) (node (lf 3825541145) (lf 7822203199355556839452) (lf 8707908152260916215888) (lf 3825541145)) (node (lf 135254360342678) (lf 860268902083624972) (lf 135254360342678) (lf 135254360342678)) (node (lf 139105067049149) (lf 846777889042399240) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319067) (lf 1135020368882270286) (lf 8117414162626811232298) (lf 1319067)) (node (lf 96718788228421268288241712) (lf 864783495485456424) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14765654176) (lf 111057050353700) (lf 14765654176) (lf 14765654176)) (node (lf 3408145) (lf 882782497342259212) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 6789167512429386874900) (lf 4765048839)) (node (lf 1400875) (lf 963849490866470928) (lf 9002920932959310135346) (lf 1400875)) (node (lf 59928820162635) (lf 1135007169977974838) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 936859779543466058) (lf 16040943787) (lf 16040943787))) (node (node (lf 26940249612297) (lf 756694357259911184) (lf 8707809040083765051412) (lf 26940249612297)) (node (lf 4094058533) (lf 102262634922008) (lf 8707854098070271393852) (lf 4094058533)) (node (lf 8929206034056162730178) (lf 8043744299713359953998) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 103358119837704) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550643867) (lf 107214061273134) (lf 909835981346619428) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 7822284264148849655836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072694859) (lf 945832893937762316) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 1098981670956531720) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346513) (lf 783705503086870544) (lf 882806686598234160) (lf 4362346513)) (node (lf 1614019) (lf 9298113868637915480104) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 945849386612178986) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 1044912086343614476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 7231925398996240449556) (lf 9597722763)) (node (lf 12617859212) (lf 963849492611383312) (lf 8560136028093227171896) (lf 12617859212)) (node (lf 59928551661581) (lf 102262635364410) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1044950569250971730) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 107212048302096) (lf 990883183660941348) (lf 3422724115)) (node (lf 11363464596172407341076) (lf 954876376337989656) (lf 8560226106682844512324) (lf 11363464596172407341076)) (node (lf 6241820741) (lf 981902374027870294) (lf 6241820741) (lf 6241820741)) (node (lf 8658034793) (lf 990883183660941320) (lf 8658034793) (lf 8658034793))) (node (node (lf 85837127663781805736280076) (lf 100066497855542) (lf 1062970465587003428) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 954848890426392604) (lf 4362575931) (lf 4362575931)) (node (lf 1126020867820241050) (lf 801722103908155412) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056439) (lf 990902974870536200) (lf 2056439) (lf 2056439))) (node (node (lf 30239724216359) (lf 7084252365015470014480) (lf 990899676335603760) (lf 30239724216359)) (node (lf 6912860231) (lf 819750797746552878) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 120952655151152) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 9002839847275296391180) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8560226075896518934540) (lf 1138823)) (node (lf 26940786663461) (lf 7895990169053459496976) (lf 7231952437086679138354) (lf 26940786663461)) (node (lf 860231) (lf 7896161322331974303790) (lf 860231) (lf 860231)) (node (lf 16040911047) (lf 909832140437930040) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940485) (lf 3539313) (lf 7453331363877431509012) (lf 9731940485)) (node (lf 26941189333009) (lf 864783491727163416) (lf 8707800052675719594040) (lf 26941189333009)) (node (lf 1071971074416623758) (lf 105561170247744) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1990771) (lf 882782497342062600) (lf 1990771) (lf 1990771))) (node (node (lf 85771907383428) (lf 13087211544) (lf 846774590507466788) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 6862945485923151052828) (lf 8560226109981379395658) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 108864469516296) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366077) (lf 129749620228104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615890572) (lf 107215269593152) (lf 8560172046994641551398) (lf 8117414157133615890572)) (node (lf 1135012671898730652) (lf 819747498674798632) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053766869) (lf 105014769303588) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 882786895388770324) (lf 2483134469)) (node (lf 31339370061833) (lf 837748703044780048) (lf 8560172053591711318066) (lf 31339370061833)) (node (lf 99739700883462732043010058) (lf 954863182198439990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638233256) (lf 990899676537126980) (lf 15638233256) (lf 15638233256))) (node (node (lf 11745222795) (lf 3473789) (lf 9002902902068126203924) (lf 11745222795)) (node (lf 133603213631667) (lf 95665565057048) (lf 7453376421863937851452) (lf 133603213631667)) (node (lf 102158438020456222141603906) (lf 117655797940300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 891794094777597960) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910037) (lf 878307491728326696) (lf 891816085010481188) (lf 1677910037)) (node (lf 66524816023593) (lf 9297942725255005323292) (lf 8707908153360427843666) (lf 66524816023593)) (node (lf 8120885333) (lf 747674510333100044) (lf 8120885333) (lf 8120885333)) (node (lf 141304224653533) (lf 936849882931986440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269911) (lf 1135023667417153620) (lf 9002920928561263624234) (lf 1269911)) (node (lf 106115557171361) (lf 981877083783921704) (lf 106115557171361) (lf 106115557171361)) (node (lf 843877) (lf 120959097602084) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 1044912086343516172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 801722100888240148) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 1134986279256686608) (lf 8707800049377184710706) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 864793391090106426) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1044946177043005514) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82209907429036952849072140) (lf 837759150552727568) (lf 9003001981259928535060) (lf 82209907429036952849072140)) (node (lf 7852154917) (lf 963875879145439256) (lf 7453376426261984362564) (lf 7852154917)) (node (lf 8929206034056095482002) (lf 981897975981359182) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 114354578292744) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 981880387217866798) (lf 990902974870536228) (lf 12550627467)) (node (lf 103916399648923) (lf 927827290380402716) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 1044912086343999500) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 945863679390810120) (lf 1056863) (lf 1056863))) (node (node (lf 12953329809) (lf 79169937670160) (lf 1044936275599491120) (lf 12953329809)) (node (lf 1613893) (lf 981877085797302312) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 105015306240048) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 7674647252368028483596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476787339) (lf 3260771) (lf 7748434233061047418900) (lf 11476787339)) (node (lf 15839232140) (lf 981863891657768976) (lf 7453367412465659838520) (lf 15839232140)) (node (lf 100344827939109294114897932) (lf 954868679756578880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943823) (lf 1044956066809110620) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 1135014318145765392) (lf 801734195516096548) (lf 10403094675)) (node (lf 31339772796967) (lf 963886874261880856) (lf 8707809066472044118084) (lf 31339772796967)) (node (lf 5704818709) (lf 1135024762163953750) (lf 5704818709) (lf 5704818709)) (node (lf 8389615731) (lf 828755793682972680) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186389) (lf 107214866579514) (lf 1099008059235991588) (lf 103914386186389)) (node (lf 8389107771) (lf 963856089681149980) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294605) (lf 882810540257738772) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023615) (lf 990906273405468680) (lf 2023615) (lf 2023615))) (node (node (lf 88859811120685952419553314) (lf 8043483056850111528976) (lf 936857579513495600) (lf 88859811120685952419553314)) (node (lf 56630687883271) (lf 7822257252446690033710) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778560549) (lf 860288695843356722) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 9002857861673805905932) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 8560280119092047478796) (lf 1204363)) (node (lf 31339370061863) (lf 9297942718657935556624) (lf 8560118010396182773810) (lf 31339370061863)) (node (lf 7047094341) (lf 963865985822670894) (lf 7047094341) (lf 7047094341)) (node (lf 15503777959) (lf 882808887433527356) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3375481) (lf 8560136008302017871892) (lf 1171471)) (node (lf 62125695688721) (lf 963862685005709336) (lf 8707854095871248138296) (lf 62125695688721)) (node (lf 62127843434573) (lf 963883575726948428) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 990868890009567240) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 936846584397053988) (lf 954848892909928580)) (node (lf 3825655833) (lf 7822176177757792567324) (lf 8707908148962381332554) (lf 3825655833)) (node (lf 1098999269653250196) (lf 115455096930312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658288700) (lf 891810587452260360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 116559171977292) (lf 8707908129171172032550) (lf 778273)) (node (lf 516143) (lf 7822257249148155150376) (lf 516143) (lf 516143)) (node (lf 16980353181) (lf 105015708942372) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 945837291111481364) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 7822284257551779889168) (lf 7748524321546269409330) (lf 89464347826477860678582280)) (node (lf 129207314800843) (lf 100063611813942) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 1098986069003329604) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892968591) (lf 3383707) (lf 9002920916466635718676) (lf 13892968591)) (node (lf 1089973376620322978) (lf 954863182198259736) (lf 7748542341442337062972) (lf 1089973376620322978)) (node (lf 102158438020456222074355730) (lf 1135026961187029068) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566549) (lf 1044916484389896200) (lf 8389566549) (lf 8389566549))) (node (node (lf 84626873552489231146975240) (lf 92369916461096) (lf 1098981670956531748) (lf 84626873552489231146975240)) (node (lf 105565532897448) (lf 819740902141902876) (lf 9003074078436385194076) (lf 105565532897448)) (node (lf 8120885273) (lf 860288693293219852) (lf 8120885273) (lf 8120885273)) (node (lf 139104664527037) (lf 1098979471933243400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564823) (lf 1135024766928781398) (lf 828760191729549360) (lf 1564823)) (node (lf 9445602264933595545760) (lf 7822347321140702724136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942183) (lf 129755190755364) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 828739301008605196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677860873) (lf 3359067) (lf 891794094777827348) (lf 1677860873)) (node (lf 12550758539) (lf 927820696129224720) (lf 8560280139982768406578) (lf 12550758539)) (node (lf 51132727140421) (lf 102262098198586) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788193594314408036) (lf 1098989367538212938) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114909770817677) (lf 107212048007184) (lf 765703198936973348) (lf 114909770817677)) (node (lf 7852236857) (lf 1135012667535654936) (lf 8707755023276515573828) (lf 7852236857)) (node (lf 7852433491) (lf 1135020364117508174) (lf 7852433491) (lf 7852433491)) (node (lf 16577880247) (lf 129749620129800) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 95668451344430) (lf 945870276460675108) (lf 1286173)) (node (lf 102816351084699) (lf 85769423781916) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 1098955282677751820) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 1098986069003108360) (lf 974959) (lf 974959))) (node (node (lf 319523) (lf 981863889643962384) (lf 990895278289027120) (lf 319523)) (node (lf 125908377182341) (lf 1134999473396580392) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 105015977410608) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 9002812825677532119052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624500363) (lf 3178861) (lf 6936804515414115024916) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1134986279257047056) (lf 8560172056890246201400) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 1135012667535753280) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 1098999263142862940) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 107214597963800) (lf 936842186350477348) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1135023662652096536) (lf 9003002007648207601732) (lf 93696104730989123407757334)) (node (lf 64327672045589) (lf 76972189384712) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 1044928579017981960) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638229) (lf 107214866939962) (lf 882796790993518630) (lf 103914654638229)) (node (lf 68723839311901) (lf 85769960947740) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398229021) (lf 909832138022010900) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067569) (lf 1098993765584617480) (lf 8658067569) (lf 8658067569))) (node (node (lf 96218610196615) (lf 6862945479326081286160) (lf 1062960569982206000) (lf 96218610196615)) (node (lf 1035945575865442498) (lf 9297996778346138517550) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443613413) (lf 891817741525762098) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 8117450174931155845132) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p35108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101a201c3d108050ffe1e883fe88030f44200444787a6111a224c3d3089113561ea84d4877b0e841de43bf87420efa1ddc3a107754d6e1e9935a8727074c1c953a583d24e929c4c3a527115126021936a8ccf079433343e7808a0f9aa23c5fb0d9151160738051041d1ef645287bca88703ec08f54418ba21b223f3c8a50fcd20264528808a87f053c0c6543d83a60f02a1dc051286e083a0acc159024150e63bd8289038550de05d80b7005150d62cd85b0a867418c8ef81611f9950c626f84f909ea42aaa17c1c906e250b60a1816ca85713b497a47cb904a1f2aa14c70506c9228e45288a2a84f1854317501388aa11bc8095425a166138497c5423a1ae4bfc2759334a8431da43b78744a83f0f541e7851c92ff25fc495541d829a02540c649419282245c02e88f2a8372ebc523805d15b95066575808513c5505e56e8371159d25fe4cb837112fd0d9e1d183668fe3205c3f8541581f61352a09c61d0c321deaa08c25906c9503e14f8c0a89a70f5407d84d2a81b1c141b3540b87aa134aa04c0a304fd501e2e181fb0f3e21ea1b4c3a306d150161d1870506d1500e3be86b90e3d0a461d38290a8030e840e983baa7ff0a349fec67d0cf217829fdc1e100d209521e1c78d0785403680693fb1ffe115481053fba01a4fec2299002a7f71164806d011201a11ac7fd53f9a7f23c1c0658fbea7f303340688e92a7ef416409c8f06a09f3bdc09c904ea7eb1dfc38f53718796190c9b893eea7e7116c22b92fca7e300e49f653ef83c201b412a53ed8bde0f72416c86f10591ede43787b6a7d717fc39f86c88f73205c3dc53e98b9e17443884b998c3e2e629f3c10f02d908263b987710ede082418b81bd05254f9625880b509294f8e1d0878d03b60efa9f0c78b0e954f7e3c681db07814f763bf86f90cba15f4390869127b722c4459888c87270e4c9ecc78b07814f5e3c083b0a7ab075c1e0474f813202543a7805100514f4e3f487d4a7a3076497153c98f1a4f229e7c13d027242029e6c06d04a51ff612d825d089103a645587fc81c703a40d980e2a7970a641518a10a793076c2da53c7a78e17d42f89304a78f452c2f6914ca78b08b411090e8a787442410d917ea7834f0497885f326654f062f685ef25e54efe08284d685fb0e7417e53bd86022e6215cc02926ca0ae418953bb80ea11123f9c8bf0fe51f0e45987c29117222c42253b38e021bfc2f0531983ae4b8e05980e6a303442c8c0821b1e21083e0f2820ea03301d42234b9983ca2e62805d00b25e24ecc971500ba016115c22a9018a0174c64237900aa7730e841e153b78346035a9dac1450aa94ece22e84551ff94d7e05f935ea76301d422444c78e0e131c2b753af9eaa3dec2378e9ca75b4eb4978846d20314eb623584711ff9405680a932b08de4bb29d5c04126ea00a29d4c6fd02920d429d3c59d0b610f9602283e4a74b1ac408282c0a74702cc0eb80e0832f1a843664195832a06bc0cb47a38fae22b43d153a18082045a9cfc0f9273b01040c28116a73722043ec5399846a07aa9cbc71508e219929cac02d08d2032c0445393845e07aa9c8c63f0cc14e3e3208660a71b1f8443f538b9052220644e8880a7131b940998312906f20dc4558826a70f20dc45587d4a70b17cc01e850107b94e0e357870f05854e0637281330a5d4dfe41b88ab0f494df602183e4a6f706cc0d882910eea0c52090c7030add046e090801102354dde1e993768ccf1854120830700aa0842331c6670b72198a9bcd375022d4dde32a807f088d4dd607b80f503854dce1e7860107c94d7e33f8494a6970f3c24083e50b8e111a147c3a7051d43f633f84988e9f05d40be8095038603d487e474d8e9a1d9c3a750fd83ca0274014817502fa4d2a3f2c1e926bd1e7e3cf87e4911722fc4454831915620da3c8c79110610f9e1e783e690fb190431f90fc8fd322ac3f44005800a000c320825290ab11648f747978f2e21523cac79510f94dc621c936f8f361fba9b6c665106e22ac43f47e3915a1f8a1f3c60307cd4dae1e785fd07c90f9e28a83e685170e9c145483d879e0f923cdc79b10794da63f188ad0fd51f8645587e08fdb22743f647b191261ec29b3c12d026200a29b2c12f025600a21e0c3a107814d8e051829b01b12e6602c82109727203c45f88ae87670e641d946d181f20b02365c6d10b921b2a18ec31d065a0c6c1948b98863b2e4c61a831d175d2e4e190833117252aee9b1936506660c8455d5365a6c630d418f8adca6c70cb418d832b15894d86344868725453dde2358f76a6bf03e435382c0a6bb4d7493e845725154d7622d846d24ed4d6e0a6815108914d5e9ab928f08de49da9abc45d08ae4a029a7c301068507ae0ee81eaa44707942e882b704253fde9119357269d3f4e7e98fad05ae3fda9abd357227e0b249155223a4460b7c16382db22494d469a882df05b6444a9acc76d0ece053c1b35357859a0b8c88b48d391a6264446e829f1295234e469895d053623ba9aad10705ae47029a7d34f2447488c16982e92229488e89982cf24454d4e14e82a7141d4d4688282e923b54d3e893921505ae49ca469c29d054e234a9a6c051269701540e15349853a0a9c50e534780860fa29a2c041023d4d0e26e84ef21953e369a19345005a00c47c65345a6863a9c01b8e8aa68700bc01a803b1d19) (ReplayFast.packedGroup 6 0x96c147551b83da093c146551783fa0a3414587752a2d54660fe82912a2f06f418a551589824e02a61c3832985544e12c9425817e5092a88c7ab105d092e310824aaa1f06e4073550d8c361012a85c1510b2a064aa84c0f90239541e0ec87890b6954162e385d70d9953e612f94f882d7042c0b55503876654060b794ff8f922082a7ec671014a4f12a65c65d299551de3c49476a987530c12c83c1035e06cca5f54fb8ee25212a7cc2b5005153de05994f583b2026407054578f12515aa79c153292953c612794bd828652f2a77c14b029a00a2a5ec37929794f660eb93d8a9db05440c954eb8c4e0184a0454e98296044c0c854e78ed21dbc3a552c188664b02a72c7890e0a1d2aa71cfcd1f86114c7e354e18f1216c2a6fc25904dd537622b91f2a9b71b743bd54d98866535e33a847ca9ab1aac3bd54d3a6b61262a60c14f29815346a68846d08b647a2a68d1ef08ae47f2a67c65304c9533638185930e95532e05186732789532612c948503725012a63c37f0f020ecaa62c70f06d1530e12c87670ed60da40dc9484a9830964a5fd4850ee20da2a5ec6fb06a552ee30183e8a9731e04a5bc3b3296b1c84a59c89b103552c605980e0a95f017c06c4695813e068c34a54ad80860f8aa41c787290552ae0d1948ea9531f7c41754a78fe61eb2a52c5930b61528e37e84330aa9195e12e8656a943025c071549f83fa090aa4ed3650629526e056847ea933126c2d654978e1e15caa4ac097012600a2a2ac67128a9524e2e482c0a923010404e548f8766516c06b548d84da038aa45c0b101cd5226339829d2905521e059948584b20a3aa41d45f2903513c348547f8cba1dfc2c481450df210cc39094650aa922ee39087cb8f9622eaa3ec1490dfa0d4a9dbd3b702dd51ee30a820ea8f318041f0547783aa167c2d954758c261242a39c1d50b6951c624d93c8a8df05442b8546d8ce211f2a35c61f080951a60a2858128cf1be42aa5465902e22e2a31d39b0cc951860ad870f0ae11d56085816c8d2b0d4c127828e8d1f1a543aa868ea8bf0724a2ec7870765516e3d98820a8b302cc14754578b3e50e2a2ac0a508f9514e4488692a8a311847e1544f9046225aa26c1d90b6150ee0ec85b48f7f1efc410543983aa16c2a12c67f051d09fe33a827ea82317f41f0540981b21ed434953ff8f621f1a9f9c7971055154e37c8552a7e308a488753ed87420f0a9ebc5750b611f4e3f887d2a79b1e643e853cb8bf218ba9e2c0d70d221ed63da8896a7871be443853b5814a03629d6c0b705154e5e08286b105854e4e44d87228e9f01043a7537b874e50e215cc3a505714dc61d393fea6c70794a1d5015a8625092463d3c5278523162f6939691874eb480a48c188ba4fca45fc46f27e122ce036937091630e7ca0448ad874e5042455c2a5279522961cc93d6913b0f1c9f648938c864f323fec3d30ff921c62d193b490df06d49bd48658bd64e4a1dac399076909560f0825484af078412b425383c2094a21ec3cb087920960e7936285ff0e7417f41fb83be07ea0fbc1df03ed07e60ef81f883eb077c0fa427f873e09fa21cc3cb08710bee1ce82fa85f30e7417c434f87360d3a140c39f050109460f082508567078c15943b187320ec21d7c399075d0eb61cc83ac87bb0f1c1ee44bb879a12ea1fcc3c907f112de1e684b6897f0f3425f44b9879a12e22a8c5a30aa115562d1855488fb169c23e47cf904a1f3a411c82510452036412880c8feb20943fa47b5904a1ed20d6c87103591f2643887c8908721c4421484b90e2212a40bc87110c91ece43887b28f7f21c43df400b902e002a3efc8170fbd1eae40b87aa8f3321bc3cc486d90de21b23d4c86f0f51215e43788569123224c448484991262122401c8a51005226e45988b090c322cc430481191662042400c8b3100121de45f88768f3b22fc3ce485f917e217a422c8bf1089203e45f880e900b22fc40248899112226a435c88910d52176444885c90d322744344839913a20e23fdc89d0ff51e9e44e87a690b722b442d47f9915a1fe2439c8ab10e51e3e455878e909f22ac4274765918a1d9245ec8c70ec921ee460876490f3230c3b24877917a1d922e1c8770b8521d643a85c290e721cc2e147d390f6170a3e8c8790b8506b63e881ac8f9f1f4c0d647cd8f9e06b23cec7cd0359002e3ce800a8f331e6400547938f26002a3c7c78f0015512e022851107d10d361cd834c86a30e6c1a8435387360d4a2a9c5a30aa511fe2d3847e886f0f2c21b443b879610ea21ac3cb086912f61e684bca68713dc9a15429874650a21e1c1db07854d1e1e79346a81b0e8ca06541587aa50529dec61f27794fbe32193eea7770f4c9dd53bf8d624efa9d8c3d327614e161e39384a74f07549d3538383d24e0a9d4c39b275140661e9901887cb0f3c1f2537d879e4df2146c3a705190a4e1d3829287c70f3c1f143e9879e0fa21f0c3cf07c1112e1e9844a888b0f4c222444387a6110a368c1e90da10c461d28310862b0e9418a4317874a0c5a267c3d5099d0dae1d1836a86cb0e8c1b2436387460d8a108c1e5042108360f2820c8427079410942bd83d20af2160c1e90581135e1ea84d689a30f54268420b83ca082a202c3d108090c3e1d2830e86270e9418942c583d20b1215fc1e9057d0b0e0f482c284cb079c132440787a2)) (q (ReplayFast.packedGroup 6 0x33d2aa9d5532aaa44bc11691d6aaab08ec11a9104aaa73c1c79d822f1d9954de1bc9536aa9f4d9c29847c791221f1a9d5c07303ce4eaaaa5c327024a552636c82feaa7354e495186ed268154e637586f1254d54863118bdea9970e6c37d867110ed14ce0998532a98b403446092e508de4c7207fc10301fe070aa57c4c10a55506e092812718714ede0e693b6a78b07542ce85aea76f0df43c092cf86560ec2910c7810df215f4a5b521d8746053c0e1521b829e0da28f1c17f26e944eeaa18ff6992b204440d4c35829e5032422c6a70d9915ee0a2857b27cd1ff60e3877f010a532a31ac6350b8a18da3e6c1c70f661f249db44c98cfe509405f82910ffa07fc10084050931131e05d8207052111d6260852e818b050c1cd81c708ea05a406280c90f9a1ef409f44758f8a1f043de879d018e04fa0aad54b02aa0af21e1c3c3108a10c463e865d08ea13242ba857d192a0544263870f0712478c0c9826b06d1131e1e18845086211d42648c7d0afa32542c18c890aea0544263865d0e2630d48f1819102264e0c9aa91e5190717fc3644c358afa32542c18c890aea1974256877f186a320c60580a30ce61a4444a87b315ba072ca574c57809607ea61acc5702a230d4aa582b106862aec8df4c838aea05444ca8997190644ec13682692a92063c1a4811503fa50dc145513b869212b44ca899703fa2b740e5913b0106099c146828b0cde027c9e2513b82a215d47e89549031e11b408a91f3286e142c14887710add320ea4f8baf15ba506c1978f06899331f425684c918ae0e2438991df0b3a1b2ca908c88899331f432e877f0df61c8445c88af116e205c40788910d2219c43398c8318165094aa78c950b2a482c13491de88eb0f0c422843118fa0a7c60584750afa32540a884c907120964a6244c98786211421884750aea31f42c18c890afa32542648c3502a20a7c60582a5175e19742568c572a960ac489d83431576485289dc343227546be33f9538a277315c0a88575293e30d4aa582b11576486c910899384d25094259447587862114218829f181631f432e84ad0efe264c0a7838904b2537c1b4942501061bd43878c830e42325421988b9108611d24c9c3c3108a10c414f8c0b054a31f432e84ad13261dfc62b86fb0e4222e445788171086203caa78c9502a2165490e8193259e020c135847708ea46bc89d85f7007e224c9e981eaa43b0f0c422843118fa197462b86fb053e302c3bf87211172205c457880f2a9e32542ca8151116a200c90e834306320a7c60582a5175e1c4c0fe8add09921b2c64486bf021a4cfc86b82f304d25534157828b037a0c5a264c4c90b6148761e18845086231f432e8c570df60a7c605877f0e4222e440b88af101e553c64a859502a20a945d7949f186a0ac4aa58abb2439552e9d2954b057d553e0a483532946093caa754fd8f1a16c2422c3c30862325a420c78d274d10c61c793de87870f0c63e8a47192e2d4c256865d010a16243bf81c71176315ca7e829f2aa6302c12c942519060294338947f192a1c3c0ad836b274a15cc218847508fa211442054fd948e2d4c0e38c970efe31f4042865d095a532c6058259284a53f4641555398fa1974042877f0b12071c45d8c57054a0a7c5d78c0b04b207f4a8b9425051a0a2c18c8c830ee219e40dc80b715ba51fc1b5844702123254157857102e616443e28c8910061afc179554fa84a320a1e1d54f078627ec52a95532aa228e2aa9c5890cba1dfc37d81430e4222e43e489e32a6b04240e2816c878755441e154198df21c8234ac29f0d210f0eaa7878d0d2a4f5c1e147bb90221eea1e1c78d0b620e841e183190efe1c4ca0c8b6116922cfc32e86fb05621c8445a88af1006203c9d48b7d0b221b2c5b886bf2a6950663bf81c72832197404288bb159e04240b987c911721c8439195290d7e1644633541995d630fc630810905621bec0a1835127ff54940b64695aa9e1e349eb86948f630b5c78c469587420f0c19e95530d2a0a946308b49159e12b404281c70212017406d93ff02e51a56152877f0df61ec45b08a91095a19740e5805d0e4222e445788b70f66203c44880d90d22028c337869516691ec615283a107860c643bf81c7028651c43d8941915d654de32e88ba8f63071c084805d02da1f143e387bd0f6254dc09f55538efe2eec5918ba3038e197404288baaa9f29ec5bf8cc12a9e31bcaa8c38327bd553e2c48085038e0e840a186fb02de1f143e087c70f7a203c3d883510562312c1e18319067a2c3c5ed810900ba04fc0d393c90936034a9c1c2c327061ac42b7554d8ede1b7c37284d30add552e357856eaa93052c089818eaa8f0ac49d4554585620d42406c1291019550e07c82bcaa8304cc298480d8b4a0e6c36d82b105fa203445e553f852207fc1038344aa7b50dc148456d87aa0f4c2b6553b8cde1a52a9cc0bf052154de0d380d8aa6b2dc4548811b021a41a417982a5053e2c8c59a951929862cfc1588b4889931dac3b38769054a0a7c5d78c0b03fa0a341488259037206f42b784c7062e132416155338032045aa98c7cf109954be0aa81c2aa5b1e342d9552b8ece1dac2b881b9092954a637d86f918d9546619e93b90ed21daca8c55278f9605baa92c7c91029548e33981ed116122ee0a186fb117605baa90c6bf23c9547e3e5871eaa3b) (q (ReplayFast.packedGroup 6 0xbb47d441fb8b92178c01580110f263eec75281fb05aa3f7a0fdcfbb05c207ec7f74d758962100a0fdc23505820bd41808fbd0c16012c0fd8d7503d51e4e07885c9005600441e6961722ee3e2c0ee823505c24a9c16a926705ce0b0416192d505ea0c041aa91a3237a182c025806903f61f8c3c956178b92178c0158011085e585c7705621880a3db2b0bc2d505ce3cb47a7961f05863bd41a58355043a585c781561f85c20b041808f3eac3b117421c55f786020b029b6c5c90b8a0044006936d21b6410475f95f7080a586e20c90b4ac2f19040f593d327f557de25a938105ae0b0483c536d896a4db420293812bee45d416a82c124c957de16c82ed058244829b6d36d22a20bb498a536d88323e241768edc9bfb138426f90da8a671b942994dfb8b8e171424084031bef005c2234da580d618fc22e936d0871364601b80311d2d362612f815706c536163b681b51a7a0b3c6a08d710b6135fe2fb803f03d535de10b81ea9aeb1f8c3eb4d7187460e840c496169adb155ca0a4d2f85ee34fa417d5f71a0220bc69782cf1ae934be6b682e71bf520be6bb8d7f2bee34046b884d91a5e586c136882e9a5f34f416a8d2e9ae33614b0e482fac3e17dc01f8d8907ba20bc3ef8df71ae235b26c4cdf71b1211ac6c84d779aee57da6bfd5f71afe35de6808dfd05aa35da6bfcda52bee34046bf8d2f1a020b5469e4d9588aa35626bfcd7f09de35fc27b8d892c3613d46ca4e018392540a6bfce011afe58766b682ed1c1d38066bf8d8585ae0b546ca4d7f8bee00fc6bf8d851ada586c6c4845307ba20bc3ef8d709b0b587416a826d1c1535fe6c28e0105aa35fa6c2cd8504da587e6c882d51c1536162fb803f2c3a35b46b887d50fba213c41683dd08d636240c587410b42152c2ab8d852b7303ccadc4d718bee00fc1d283a103d60b2410a83411ae15876b0d8df785aa17dc01f83a50742381423583dd105e1f7c0f582e1042a0d046fb561b87460e840c596178e820e5aadcc69f09793696afb8d011b4a37ec6bac2d51ae94e162ff86ce9b870b3c69e4db388aa18fc3324da5abee340417382cf1ad922a641188a89b431e141da4d9788d622726b0c5c70bae1b1a680cd012c2e34ccadc8db31b4a0e8c1d283a7057a550c15f80eb003e35842e886970bae172435382651b86365c6d0826d1b7e19049c283c71a1a077c3e8860b0c5a36ea9c2c4eb10ae20b425e93850a9611549d88dac9b43370c6b082eb1b4158663f081f8ac2f3404b0b85f31b49585e68083a3074a56b46e156158022007c04e4e3d87ba4e2c3304d019c7a583c68082ed1b5210946954d01884a3402b09c5f90c59584600f82bc9c7b583c1578d7705da38f2b07c3a3074a550ab06cd0d03da090aae8c5d7057d38b632088c49b8f4e6c3304d17853e1982689c29f054e2ab2686cdc71a1a345cae88e2d0832344a68bd5d1084a102c68b560b84ee09bc3258264ac131d0cada56078c861f4c9f756058b9e19b2b01c189023158063ca862aabff17fc36395fd8bae19b2afdc2a7053e300aafcc649203156862ff95a0abef0e941d08d9f9576367aafac5d10419384e1d283a115760d0c70955f38bae1b226cfc3431b3d57c61d183a5074e57be15f82bd0ba257b600c82129c7b0e8c1d28e3d2b5a37f2af5c11f072a1b3aaf4c07304c9579e0348088abcb11549c855e38b9e084a723c65500fe0992686cdc71a1a17f4ae895e3083210bc72355e39a2e105c69155e1854e0a7c60055df95d6575eaeb8c3eabbb00441f455db947a284c14e8a52abb3173c22355d7864637fe1938c7c9a1b371c686883c9b530e8c1d295ac8f471e8c0f54d7b8b4e02b40d64d0daba20e8c1d283a7001a004402282130ba218541628d0d1af636a416a8dfe9a1b34346c6841b1a01575623c80c3096534361d183a5058a106468282d51a19574e42b87dcaba30e941d395cf8c3e016410955cd8c924ec2ae5c5fd07c9572600b809cab8f1f543ee87d910621ea444084390112129c33055c5a9fe05b2ae1c06b0fba1ea404655c189024ddaadfc06d0c8610eaadec06b01194d1e3019346ab77151c29e8c90a68f143c9a355b987460e94adbc1050d620b12adac6490cd956ce440865eab631c4c33655af8bca1a1433055ad8d4e0afaad5c069011956a600f811cab4f19049fd47a78f4e1f62ad2c5fb0d99568e0c39344ab431cf4367559f8e860e5aacec7d70f2a1f6444085eb0d0a19842de862aab370e841d28342ab33184c20255978d3e03cc25d5595874a0e8455d55938a1a564607d811c9b8f0e941d083431576371aac7c71302be0e5aac6c6a52829562e1d283a1067d1a563398694ab130df4452558787361bec43b5585900a2062a47c787039e0a9ca4754a9a95207aaac1c1e703ca0a32a6ac6af29a9560636c82b106420beaabfc6fb0e4155f6843929905da44b2a8ec029286e5472abdc60326f955e636186c527f955de147829104ba08042f055758ce612bc14f8692aae7192c33654d7815a535aab8c15b0e1e15baab7c0af016200a2ab6d45b076955ae0a186fb06a155a61c59404aa5b076ca9655678dc60c5aab2c4b30b691b6e1c783c082531b6c09482feaac7202440955618b1222eaaafc81110f5557632e8a98aab72c4c45d8aceaab3483c7c3822d22e5555e118910e91770de445d55558a62) (ReplayFast.packedGroup 6 0x1d0c28d43f787e219b212bc2e90c123aca0f8c439008a00ac00886390bae07c407980f11d5e3a9c12b87d50fd20ba41618eb306960d549fd8eaa84af17d42eb82e305823ac41808ea903d607ce10b8eac83e343e421c854f0bae18e434c84d9008a00ac008800d079a07cc7538eb903ba17d403582570faa18dc17482e305860b047598eb106960d541808eab1d524fec0f596070fde07c43cc42578b9e18e41e6884f10e61e3c25d852107ee448a0f9d0f908720b6417685bb0d2e153c2e786390d320fc40158011079a3b7c76a8ecb0c9601ac76385c110b2215c3f8800b0f3e1f440f982e51d9907ce2eb863905860b041a5830104ae07cc762479f8b9e179c3168edc8b83136400685c109751a5e0ee81e11dbe192c76345bb8b760bac2eb801105da3b1c765879f1d9d16ee03481e1005617b42eb86390d321364008800d05da3b2c34b85ba8d3b20441a8454f801a0044015804507e213642a745c18a42148c2e046978b9e18e41e687ef0fda215c3cc8875097614841fb85c08a9f153c31bc63705ae0b6475346379d5e0bb4765454f8caa19242eb85cf0d320f3416182c10696153c7538edf1d8e03c417281e100d2569c76687ef0602215c3cc8ec50976013c29085c1880a3b4a2a7c6550c92173c31c81dd05da17d41718ec11d563ac4ad383010fd21fb475487d510ea07ac30582150c663afa21cc3f1008a00ac008800d1d863b842a78f8b0be210e43ea86368873011476180f11dc243e426c854f1f160b9c7a784391eea004400787e9109e0b5479685c10892152c25e869726d917062eb865505863c0c1a595a68a9f10e47ba8ee1008a3b0c07890f909b2004400786490892152c2a787e9109e12f4adc85c10d2e3cb41738f4f04d23c0c2ddd3fb06960b0a2a7d0f9001e10e47ba86490892152c77081dd008a3b0c07884d907e200ac008800d079a1f541738f4f04d2430c31b8f031f1216ec03484bd10b2002c34e862c8873153c7c5806b1dc207740228ec301e20fc40158011001a0f3416a82e705c23cb47a78f3f0872116c7c2874304d23c0c32187a51f1217ac86187d50fd24fec1a582c3057a1a5c18092d51de91e9633685cf2c2510e60078ee1008a3b0c16a8f2d05ce3d3c1708f3f0a9e3e2c03581dd01e243e426c83f1005600440068d29218618dc7c485b90b7610e469587a488730034008802b07e243e40228ec31dc2153c7c5800f05aa3cb41738f4f03ba0b8479f8d290c6e16ec2dc90c31f1201ac07884d9079a022421c883f1076002c3cb869d0976148429196208873030c035843908f212cc86f8f7c9a570f34418884f0f1e10e425d869d08f2148c2018f6c9a5301ac69587d50fba1fa441887a9011a02240af816301863e143a182691e06190c9fd8893087210ec1a5827908f2152c15e839702ba030418183b70385153e0228ec31dc20fc40158011001a17c4173854f1a5211743ea93cd10623eac7be4d298be218de86181eb1f12085431b469d8c2a184c77a804f1ed9153e22e863f0be201ac0ee8d291a5a0f343d287ab0f5220c444387dd0f2610ec3308665218607ac2a6854f0efe19c49fa8f89042a18c4457860710ee1a743e853cd80d618fcae3536d85860d2c1aa936ca72b184c201536dab4e3c0a96ac6430fd21e3c43981f31125454e2018ed2a29f0d54898c2d91d95448e2028eb6a1f7148c75b50f987e20f82875c7030ad5437e0668f18a18717ac0f582d505c2085410e8f2d1e7e3bd4180961f1f7b17441084fbb8c92111a7d6c65508910fc602180450056003c301860107be17f40fd84e107e13eae3c995d51bfb01ac22e808887e30fc46fe4fa5845a41921f8c3f109be3b0a1f8c5c70bc60fc47d284df217e111c20d90b7090210b48644fa59f4a137c86e4fa59f4a137c8224fa588ba18fc035823503d61f543ee87d910621ea4440879308764e54044808d0cca11e42a585790186057c38984b30b42430a1f8c4df1f4507ee008936d03f610bc1f8499d8faa07aa3cfc35505851e4e035863f2c390fc61e68ec11d4e3b0c745869907e11826161834b06aa569c75543f183ba17242f182d705d20b8c7578eb31d620b04161830106960d547548eab0c1619043e995a683f717242e385e30b8a00ac008800f001a03c40fd86990f260bb476f8e8d05d63b3c1f888590fe20b6476582c306960d54ad38ec687e30f3425d84bd0a42152c20284491da63b54304806b0c7e11744ce83f127991e4e2e485e30f261e7c176869901e2315c16c842d0b8e171488f8fab10a620e47d6845d223a111c2408fa49f5b10b488f85c50836446c2018dfb08f24474035863f08713eae25d8521080a3e9620d911a98af0b64891479f85da1e7c34c80f10b92171c2f185c505d6524c1618229047a106c1e68fa50fde215c25d84bd0a42152c202844918ad3e967d283012aa51e7e2e285e305da1a6407885c90b8e0f3417582e505820b0c3cf8859097612f4290854b080a112420d8c57869644ac89b9153229e0c041aa845d21d643ec4ce860b2c0d1e7e1a582f50fe21e7c62b8fa5060244c489395a706aa43e27d2c34b21e6569c873835521bd1e4e34c83cd1f4a1e4a7d4c30104213e9e382874698af182c62b4fa585da0bac17282c105863ee47d68fab05ea0c041aa8fa51f4e077c305822900961904a03479385b2)))) (q (q (ReplayFast.packedGroup 6 0x29eab45d397062d456e8a58fb908ae456ab44caa317b62f4629f8bd0ad0f5a1c215841d1da15a1e8a284251dad45be0ad836a8117022c8ad914b08a645bab42c059041d5a0e76282231db959be02a966ead0318dc770554b8f0a0734aa556658ee21dacb32567f9eda3e242068f5e87870f0c67e567d86ae0b0ab3dc9e50a8a29aab3cc68525e159de2a38aacaceb3ecc0648ed6a1c7105c769502ba0560b648715369917e046a0fcd36903f159be1838210a2cb4594343966ea2cb45cc3449164ace759cc768840b1da559ce20c8425228159c62438059080559be3429162acdb3b842079154aa97552cac283b0acd700bc76856698312046ab2fc7e91125229eb2f88a6811f023cb33c1bd01c159962cd8744acc7075c9dc515789064dda8a3c7a91bf9023e2e385c50ef2594c07095b901661a02045c08b228e11648a1408b88aa11ac8ab4003811e000c045566181660a2ab2fc8910d15597622b931eacb7596c196832b161d596e64b833315b5596635c8cc0acaf2eb45ed83391545595614286809f5f59548a1845d1f5d595623784551f61594e0d781b901c14c8e982932308ae40a2b28c0fd0581593e0e8818cac9b120c80c564b83a203823a7c1e50e9d1e8e01887a2aa3b560ca8e5577a7fa55daa9fc0bb2a7d0ae62ee82b89b0b34046c253fb8bda4fea128c45504a15676117959c8ffb12b43fe54898f0e5222b12c60f2c49536601b81ea9d5300e47544875807221d26d9c5ef1b6535ee1cf8d7aa98302b4a6c54a3871253020a4c1492945575609795d4a44700c49114d91807e3642ab5c3792ad5531e0e494c6aa170754a8548bf8f1250d21e3c3c7117d224e0f08892ab1b1434ac65649a37209ec8ce5647894202940e788a528b6034ab22d553045608e476e564380d259063208252ac7f155c22455418dca5502b1ec60f0c221dea36dc1d30db558ce2cc9632ac771b6417e5639871258de12c83f6ac6b01cc037828eac671304b18c1510add58be0ea85aeac5b0b841728ee0ac57174c2e5862cac53015c2005627836e06c40c756258c8a17e42f056238c2e100aaeec053038557561018314aaaf08dc11e95568813588c20495dd08365752204d62308123d542098f5aac475894aee96232ba958962048f50ac47577421692d8abab575497755dd88425772b10c60b03f1587eb0f82d505da4962b0fd0c905ae41d2b0ed61d05ae0b5485b561da0e20bb49225617ac2e49941769078ac2f0b5c16a90daac0f4b8416b922cabbb109c207930cabab10b420a92dc881310247bc840d1ec5102620f84091ed1466e213840f23351e8e10d87a300c93426686821b042e3422ae3d4d5058556e605a81c2921f07941e8861f27652436486890f0bc156c60e481cf039a272aab4c86910a5557e548810d16e154c6a98810f02122b52a98ca87021a2d3aa88c2b105e5540e1c893d8a9fb19dc2f054e383b653f2a68c76b0ee21d12a5bcf8509a152ae35395f6a953180c28783e8a9270964ab453efa7a64fbaa35c0f9023d07de13c81f6a8a70c0415f544b8c024df2a03c4df19c51b0637586c0a7f71c5436053f5803e047a9e6c01f022d4efe07c811690cb00dc432539987ba5444046536d90621e4a96ac60b009608a40fc52238bd64e628a9c5eb03d5453e3a086cea24754c423e50fb8d4e437e07c82c2a18718fc22c854d08693e162e495dc9d8f1804a254ea988ae0f7271ec6a7058534aea59871c9a5300fca5483dc90eb11b41ee48578d4e1b223f6c45b02c62d6a3e8d37d01c11e7e2e183b48d2f1bf4aaf95468c131e1c1d745c3a8a6207a2e0d4b30e3d16ee13d81f88a9f1cf428986ca897b0f549df448f8c92110a21cc589095a02140e3877f06fe0a9ca55950287ef1c3c0ad836887df1e0437c94b684a318fc2f78e3c83e75344a7141f180b251aa015c1f3008a3a9c21c90f903e20b9476682eb1d9e18dc0788d050d321364008800f001a12d428d802b1daa111c224854b0abe16642ae8597097a21643f883ef06960d54763806904a23b24a12827b1d8a0fd6180922305810fbe15e8397060a0c0c1db83b90386123c3bd402b808a3a9c1728ecd05d63b3c31b80f10d3200ac008800d079a01ac1f7885910a61e5c3f8883907ee3b7c2f6863f0f260fd40ef81e11d8a3b1c180914f05790fd623c800b07ea170a1fbc2691d8e07849f788931d920d2c13d82bd06023b121f7c0451d4e0bac767863701e21a6426c8011079a12ec1f785c10a463b142e886071da6077c161861306960d5476e8ec70bce581a1fac60707ea454a1f7c0451d4e03c426c84bb0b82148c30f8ed283e710e417681f284af013c0fc41f38872011431b8439008a07cc1718eb083e701140f883ef087217d434c90f909b20fc40158011001a07cc0f587d50fb61fa44278889097614842918eb7080a174430982571d7e3b0437595b10d8107ce10a83f71f5207ca1fbc5d105820c040f9c1f31d510fbe21c80450056003407980f11d5e0fbc3ea85f505c63ac40f582151d5a219410b8ebf1d5218547d443ef801e01140f880f101e63abc21c85f503ba1a6487c8011001a0f343f48831109e0ba475983f71d8218242e8854f08923ae431f879310e611e420183ef1d6d153e34c84d9008a00342a584b70a42101487d43f781e2011421c90f903e20ba475984b507ee) (ReplayFast.packedGroup 6 0x5edebd88423085e3d02bd8d2b1084a3d2abd7c38119355e0664c838116a15a56bc08591160b2c1429e85470a86338a582d69515fa14d45825781af0214f42a38cf919a62de465b8cf128fe33d2bc0d7b72f022a445758af5161651fc5895781af6214ecbc097af0cba2b92bdbcb030a762c3abccc4b12f75305e6428c172f325ba42a197b6af7b193c13257bb8ef21dc43b5824728265e8a047c76b011e50eabd9c5fb2e795eae2fe973c811f12c43b5808f2899599e30b83fe825f06c4b33405b816204bc02d408fae9a5e5cbdd96232a06023c55d95410b36321460b832b2f335ecc587408faeb25d34bcb97bb2c465e54a81808f0132091c126859b269e046c36696fcaf2b1714bca408faeb25d34bcb97bb2c4615d4a8187710ed61dd40ec859328ae166c04796e30d9a1d1c1b6838b190a305cbcc81c918da5eac0b687c310365d743c396e9161d5eeea8180b12e1a5b5400dc01b002e0034101936500b55c3630b970caf735e2c12357b799120a7460d57b5af322d4abd9cadd053a2adabd8c623248648dc2078f28af5f2b1c1588ad0961b2b1c568954716195eb6543838115bd5eaebcc96edadda043c57e57a98d7a1ae457f57a795d20a74557554fae66553abd2c987093a26125a5c36f06f60df45a5575383625d4ab98c6a72e615e760f3827299231a04bcb979c982f150429d8c17053a3382642cc850a763242bd1c6812f43193c139579f86f65d740b9d4ff02e55e7630c8246af3717e4b9e5799966a0a745bf57978ef21dc43b5963d2e7a5e562e3868098db05140a18c6caf2707241bd975d29fe05a2bc8c37b06de2d22bc7c37b06de2d1aba6c5d32e995e36bc6829d06f60df459b578d86f60df45c0578b8ef21dc43b5977eaf130dac1cb57878c9a111a038c07100de070abc2c10106ae0af2bc1c05308055e06b5486231f0d324629a8c88990b32442a08c84aeff504c109550f835e543abbec0fb022d5cc6b98851caef7188412357798a8a3062bbbcb932afd5dd629e8c1eaee72fc45f597578df216040a29756aee31514533576f8a8a321abb6c76b274d5dae29d8a9eaed30b5493157678db2229a512c54514495d9645796a52afd25a6481832712d15d8e1bd857aaec31cfc36750ed9dda08b487656718c2e59c2bafc01b08055d760e4837b07615d6e0f28242ae070494a8882b12e061ffabacc5d10bae1a02430c5a702921bf4430575782da1f2e3e59402aeab169c09280c4aea706f407357498ee21dd415b9749062d5d461ba80c48987130c297574f835e0f02b8dc5872e35229e3c186b90cba229c379574d8bb21a02ba5c14306ea4f9aba4c1b706d55d1e0f281e906215d1618b9743a72e4e02ba0d5870df60de4457871e90c3218443d573f8c1e18ba9ffd56b06f2050c9ff573d8c1e18b2a7ec33d2cc519ee33d94fcae77433c26e90b0ae7355e4b3257378c460f648575585ab0a58ea7d1c10f010a3e8ab9ac52f0a5604c4201573387aa0f44295573183d20f5435885e0ae5f0cf4a8c81fd10dd5876b0e9680ae5b45442079148ae57079c0f29660ae531d043655727898614aab92c4c327015916b2282372aa55c8e06081c2ae4322bca0156e38a625b8c295571f8d7a3312b8ec10d163d5c6e38f97198f9605b2b8bc6fb069d5c5640482fcae27466c8cb5711845e085c778570f8efa4edc1be86b927255c36b388246ae1708ec110822d21e15c262a28a3e88ef160c1ec8476ae0f042c0b846978b461a5ab82c31904995c0e402880f05f209ec1a7570182660c5ab7fc22d20815bf6b7a915508365a02b7dc109021a2dbab7cc12701891a5e1ce8696adef07f4122561d847608b4b0e56f5ac2e5876b0e96f122e95bceb0f9167207a0b6488f56818c6e5a02b78c2d905da4482b77cedd05ae3ca2b76c1092abd5bae0d7856eadd3151c2a18ce8adcf0744adc56e586860912b71c12d09a95b868a4822d1eb55b6eb6d823b045e3b5ab6fc1b7062d5b76092963aadb7458c1168f789143226c450561dac2e41028aad61d22a95b662c98570adaf091c0fe96d5868609328a0c42708364502b69ced7228a109c8b156d1807e0f72b67c4b128755b3608081c2a5bf105c96f5393a726206ab65d3571fda3f8c22a8fe4ad93091cb63c1fd06855b162058f62ad8718341fc56c188aa2272b5fc15b02a61352989c41926253dae7b584171f0d58660998314ab6758643ea5009a04a400c2069008910f56cc3ec400590fe221c3f487df000a07aab5ed65f0fa9095e3068256a61b106498656bba63e409422b9300acfb0404b3e56b98ff21f5c0f556b783920dfc45256b583b20382b59c86110355ac607f84d4abcf00dcaf387a78f4e07aab57cec105aa3caab56d26305aa4362b55d6a91ed6102c7ae56a9884a106496f56a3821204fa31bc6371d860b5479656a1ad463afa9c3c76b0b6110ee9c3843a90bf1f0442f814882e305c40cc81728e471ae43bf87c50f92228c45c94030e461d64b5056a7807607aab52c57529c55a8e16a8f289fbb0b5c7ee56a18d0a1bcab4fc40301760a2ab4ed68500b219fcb11569bad360ccc19089d0ad3728ac18f89e2a6c34d8494b868525295a6619d8adaad2f0154108421f846e087c76256958a76150457b5693a5463cf42139280ad230b648165155a2aa40e416c911aad1f1644a71568d8786)) (q (ReplayFast.packedGroup 6 0x50bc2ba97eb13f62856099808f11a654dc3b587752a82130c2d68617090e5fd4bd149f79a26503c1c589f70716503c14e88d1300e27ee2a28a1493ef236cc03970893d7023c6899801281e06a4bb389eb13f25bb42a2810914ce5d5c29f8a752a2a29024f5d8010eea21e408483812eae14fc520813313d6290c2a28475147d27aeb878c8e90f35fb44f74697901e53c21e1d353145d06a6a9b808f0cde51bc1b697d307060e444f583c30d2e5f341ce86d9064221e45478acd16220ac437d877d035121e614f8a8315562ae415886fb2ad6538c40785752e411a5e0e5869710f22cf462681090d725d5c624968f02361b2c6228fa3187921e60e5829f164e2f845f881090666050cbb9968f17ce161c39193e68d2f19bc1ce83270db21a5c4fb8b81168e1df415886fb2dba201c404881110f206941a849f7839604244f68c710a8a5d5c632968f18d527b60848125064e27b234bc6d90cde1e0c14f89f716521514597968f0d2e2cc24fbc29f064e072c4fb854502125d5ca7185750e4605b40a18bf70b222fe24fbc125064e2ffc08489ed8562050cba896dd0eba1a7634e880687875f241e18bef18950f0e1d489ed053e076c1e149ed824a0c7c5fe8b3518520ac4084956b2ea2204c3b0971493d719bcb4d89fb13d627844e889cb13a627943c1839d0db20ac437d81a9aad6204c408880910f606a4b1d49eb93f627b44f58a2d038a0424bab8a272d1e28924f6c9fb2d3627b44fc8a1b146e5c0c53e49ed8cde27ec36c969b0f061514a718a2b146627cc4f685910d2e27da519c575038a0424391975702da050c5198591146928e632e957e94571b64b3d8a3b0b221a5c53c49fbaf9228ac4fd8a3914fe604e0e293ff82124ffab87c65d053a5c3c2c489e8aeef5ddca5e546f811e4f7ca378d12b02306c42d8546f811e4f7c2a3940e97c7166c3a44a2197c628825aac37506ee2d52938d5e904e149ae2ca946ea4d349a4938845524d5603e1c09756b01b0cf4126579f82125e7abf9c24d060e091a039c07304e105ce0e28109070216240b993b6991f323c5095537811e1daca9b86db1a26503cc068545274e57ecbf98c86b01b54dc047876b30131b6c6899809281d602e0c59438b01315149d397ceb00b1dc43b5859b0e961d24361853f2fea6014602580791a61dc43b5859b0e961d24361853f2fea2904c02c6172a81600eafd97b9af72321ac00c1cd038a27babefcc0d0536309abdcc29b18315a36153829f2fbd54dea9b808f27da0cf4b4695c92f715ff60e297bb82125eeabe7d7fd147d54de04797cf2a6d5ffe94a86eb25315ff6533829d14295fee322866caa6f503ca9b97f987224f7aa9bd40f07525f2404197f903964f7c0ed836d07060f0c14f94e30aea54dabfcc9fb14fe071408493ed27be0cf41c18a2b14724ffe15894e30aea4ffabfbd07f242a0b548935767aece2922bfac64517db19ac2f04be397c60a9c5f64bef853e2fbab46d68d27da5f4abf9c2a705365de2bf8d61527415fbebae97ed853a27a2bf5c53f2f8d5fa608284d4afcf164c3a257e59e7e103c94157e3afc6291c19989d4afc70cac19689e297c72f8c61957d996a22cae14f8b2a981b326414f8c0cad87013cb614a2194425f645144be3853e2f8abf0c1af0b655f7e2a28c02afbb1e143c18a44afb723b414e88da97db0a6c5f657d9853a2832bebcc11053631eabeac98f053e2522b46c76b2d1a1b6cbe95767943e0a7453e568d86321884041808f0cde5f4c1d4833d27be076ca7193c906da0e0c1c8857509365f54b4697c92ece2b345888a8f02861bec0e387cb02dd5d9e14f8aaf15725d9c554568d8aea023cbeb85472d195f5e0e5829f0a8e54de59a8bfd185254dc60957d58936188433797d52f9227844eb89d12ece2792b81c6b92e055f56bea854714f55f562a389fb147229fc52a81c52a6f1dfca9b57d3811e5f46a0797cf8a8e344abe3cc051483290450b4c8f853a28f2602cc05053e0a6c6474c05980a0a9c60e4a4194820a74537540faf8e503c64b829b1849503e9a4940eaf8f5f1c53d57cd95860a7c55457c9961e2adc14f89e29a275f2468989d5053a273abe5ca452eba27e2be4cadb13c20a6c55a57c7a692291aa79c271078201cc0d794f2af8b03ec28b57c3a72e43ec28c57c18026008404e55c9801a5722542ca87064a2a12bdfc969064a23fabddc2b127fd5ed62069154932f265c1918970af5f540c336570382121becb8157ad8bfe19b2bd0c7792d9b03f4b664ad78a762b5a072c1d9016a12c407257998f0e0ec2648d3810685305e3c283b0811f023c32287790ed6305c9ea81d704da594c09795b91921305e04786450ed61dd4a26943b09625d64bca86810cda185c2c9859b2dc6305a17cc12505f15e3e32e933eaf1b0a74609578188ae42c262bcc5720855d36ba686890d0a3deaba6cf790d0e3e1ab86c6a705815bb6bc69780ad2b02d4249555faf1e31541ba8b50a9fb5bb4aaf507b85ae41eaa79c77104ce0d9cbde408f8ed650ec04794f326fa12c4bca54f389625e84648408f811e12c4bcb408f8ed65134bcc84b12e1a5d6404980970132023c3b5877529e64f54a7e838306da0afc64896950bb6553aa79d74d01321dc4bd6839704ce3244123824d0bb64d3c1a1836b040653cabd6d7b72f1a5eb42a397af2f69) (q (ReplayFast.packedGroup 6 0x18b2bf7c5d10c595d7e2ea975e81a7073c069945b07615fa62e89782ae2b5c548f7920d0a02418abefc4a7291d5f765e6862317955f6602283e2afab0df43c085c1276d1a76328844283370a8c33884a30d2506660cd81990d39068640e88191012203c0d082fcafa75d0c9c4568b826655049c0964d2d1552063c39481075d18c63098630af9b08b4b4257cb8c7e56ba2aac4330ce21dfc32e857d0df21a2c44a8817109615540d1c1a308f903be07880ef24655f260b1816720b55c9e300866ca33f2e3c14e8bae8ffb0a7c3fe464f8c9e467ab3dc5f72cf546160c39184a7271e249c94c658cb23192b6ec1cb3001130e36e84c2adb31c0cb6c569d864e5b72a4dc6dd2e4d19d633a949aad0b17c4a6c56198dca5862b26c61f2d0930d6326964c871b0e3461a51238b4e448a3d2c5f90f4953ae25794ea8c331864b4e57bf890e588abb7c2a3053a2e22a18d1d9239e11bc7df500ba01650c42308469089e3fea879d0f32f7e5dbc63e57bf866e0cec5694fe7af7e3f9c23084691fc53f9e7f3846f24f15efe94b928108c63fb2bdcc44f24ed5de60ec85b2aee711b422f8fe6aee31bb43789210aedf0cd457553f18ab605723f3d3f109ea13dc834423f847e1f9c40e576d8c9a110aa18d43108a2118c9745431a00611348084bf3839a2fca80ad015286213dcbabc4dd21a15c8614a8c108f7f1efc1d65719836e15ba414c86910515316a629044ae2b5c5483484fb20b95c5627f84fd23e9306614a82a3183145f6883821d22f95a0e30c820c97e72fcc5ff47d38c861f4c44950e7ad06439ab4dcaa3152e0a745495655ad362ffa49bc9371759467e30c9654a1e33c5c11a91109de73bcc8cf917304363e1a779d0f11dbe087477950f1846a43c2b88c617090e1a025f9d44f17e55c3eb4d945cae173a4c2138fe2ae13475c8e784271e0d5c0e27d83dcadf3109c207931499d318a43138ce8addb18a43138b0ead37513c348568d89c213cc99a50cb89f213c426f90ca82b305647dd5683ae165c44b41552997162e9c14e8bcaa31f17cc8ba50f395322eec19c8ba4a1e343cc11491729dc7420484884e921113b161188ee2844f43c48c78edd1d8a089c766518fa31e08cc10c8ef0a31f54a479d50f1a31e08f4112823121e1463e8c790e5045244ba8c7c2350436463ab3dc5ef0bd245caafdc5eb0be217dc98055378c32083aa94c21d1dc95496a92850109d64a6aa92d28309da49eaa8ac6990d363c92a62c4eb22d54fc68fa84f920b9461602085072885439e8c28f1521ce3b228c2d18527e243828c2c235043646128c8cf1504663b22873c235043a3b8a773d0e71e963b3c10e8ee6a1cf464489e822921cd464610d8235232151bea37842b083a3c2aa37cf11084a47aa4aec60f279524f614c8aac926f2e841b88b20926324c449b89910532252a49bc2a3052a2572498c93d12620a7449b47a380961e8aa32c4a317654f9e93c8f37084e4a529c9c59b0b654d4e314862719814ce685784211d7d474626e84f51efd4036806930509be4bda806c4dd09ea4ce27d1c6b12fd1323e01d8eb498d717d4af34c658bde4f1a62ad1cf23a2103c7834c49989247ec20591f09893105c21191e6988b2a1478a842523e12a1621784231e15170e3c385c328bd290e5428a42981b03fc2684a8586722a12603c6230d25265e3ba86172e6a599a4b4c969132d301686584e921592ffe3c383b497f30c9419c8abc92d35efc19c89688d231e1c3484bf79d424004207900697e71e1c3464bf1a89e51725f7c25b012609ca5f3c1050a392f8612c814f07120da20a4c57d029129e637d814314f12e0612c838b04e12cc6041826e965f126ca1d4b29aa5231b453cd7190e41290e59f8323152129060e681c9152128d608b8518932f265c48b49f786fa27dcbae4a338bfe215a516c375275254942bd4a2b9e7e03247f74a278c9a120c221469d8d3a58ea512d63b034306841a84a15afbe0a9c60645978b2e1d12460d00d298a2304238846d25d127ee2ca943882931e041b9814928ca55fa4fbc589272527ae7f380c91e6d23b6364851c91b7079c13743c3a72e14ca0d4ce4704e5023e1e1808f0ed606a436d8d13281e236c2a293a72f71236e3b586db281e5db4b4643c3811e1dacc0481a983520f0c43cc33d27d90f0e047940f1a2623b44fb976f078606a443c89f72fb223b40478d1302125f54a07833311a660144f5836d07165f1c46d8c5493ef23b40478d13281e0f0c0d488790536256c29f8c052ef227ae2cd8a1491db023c689940f078606a443c82a7053e5f64b46808f1a260424bea940f0666234cc02859b06da0e2c50a8bf32f8e236e2d296f890f3023c68983c30396503c0d4953710f25f7cb7686b911b65f6408497570a7e324c602951502361b2c6438fa318f5236e0e5829b1666042429f85452eae301460c9515184121e6689940f03960a9c14f8c0d2fb21ae41c081090a7e5d5c6028c072a2a046c36595fb1f4630023aac5870ea90f0e0478d13281e06a4bee89eb2fc60f0cbe589f910421f24bb8808f281e344c522853f148204244768879146e50bc2ba8a1490f323b41c598068787023c689940f07865c2404781a91a2627ac1e188db281e166c50a97ea8787023c0d489eb13ee0f0c43c8d1302125f8ca0797dd2fde0a7441088d10f92) (ReplayFast.packedGroup 6 0x33441f084952e7a628a0d2c9f509361c2c2da81b5036606c466485ad0b2250ec0d2987d099612ac4d0899f092d132e47288e3092f125c52c87750cf6132c2974a598e0e1dec24a86dd087e17824faccc909361c2c2d685912876169c4fa8a59095632724fad8691992126c38585ad0b2650ec2d38a5b095627d252dc5ad0b26169c65249f594c21adc52f470bb0ee126c66481a50ed262842c884750cef06c42d744978ba217541fd8496834b3324c3e98690b4e169424d89f5034a1dac3c48cd319f233d465b84ad0cba29c40ec93e50b5e155cada8591280e39c20d2c49b0b4e1694a1d8a5b1992126c2d68591287616940d298951951069624d85b5036633242d685910b2651cca1d93c930fa61a42d28cd507c2526c9af84950cee19b4be381a50e16461471841a5834a067c2d28c7916b62b941bf94c729fe1d5266ac49b199216b42c9943b0b4a29cc2558cb893eb3324c3e98690b4e169424d989113ea1adc67085ad0b6a164c0d98cd519a21252670d86913ea1adcc488cc930fa169c2d2878919aa32e467b93e519a360aca4d49f5893633242d385a513ea331c2c885af03b2296e6688a5b095a327a4faccc930fa169424d8ce10b224dfc2d6962f0b5e54ac0ec95b513ea293c2578cb493eb12ac2d28a7314de27d432e85891cf533862d28ca909523382c48ccc930d2169424d876b0b5a50ec2c98591313a625467bc6b7312e12b467b588389f2363ac15c4d907d2011427898830aae13e426f8d86a96b13c4c41549b89ea13c426f8e370aae38d29e6c00f27991106260949b295e14b43b786e1036e4d9c2f084410ae5125e33d8491092e10fc0de98610bc14d6e208841d1c5d33266648ce78b4a168c67784a919653326c15935b085261f4c34849b19ce1364664989307f618b4c484ce7b056126c9e4935b0eba169c2d1819f0eae629c29781b10b5e15d4673859d315a32045b38af119b2336c66b8ca106720dfc32e94b5076162b6c53849b26b614bc0d885b50ed606f4c3e85a3315662cc9be80e499cf168c67384a91955629e24d8769315d6296a7f83b0b057126c2d1878931594dfe3c4982a9993169c2d1937f036206cc2988775092e332466c854515e14dfe2da87690ed61e24298937f314d4d6e9ad98a50b46126cc58876b315607642d78503316761f42d385a3093662a43168613092e32842548cd6b15310a4c5458b1893662be2d198ada87662aa9adc5a3093661a4c52935b315762ac53a84a914a162ae25584af19754d6ea1d81d90ed61db43c485af01fe629c2d084d109aa4f9424b85d70a4e4d6c0e158a9883a38e2c53c5a70b46624c66458a5b14a169c2d184a9095e328405a8a50b14b169c2d18cd7197602d42558a74b14713d471c589189b26242c50d87d07c1525e0ad9496afc31e24bf0589f895a3382c4eccb719721adc65458938b4e168cc4957e18b265f84b6c5185889e38ea385c45f09d2118c22685011caa352c6c091851ca11c1e383870b0bc15e36bc68cc0b13702d424b5899808a0fa2c4bca730d6e29c2c4ac4ab14c54fd63ef9684994f003c9fa4ca5994e1adc652589399b21adc66d58919cde0f842748e38b11f010c03a809cb11b13c471b588b886e058c41d988990d61632c43c3e50a35621627c8d02b10713e46c558818c921782ae9d5d330f161fe2d385a300da190c21e587db0ee17f4214842b1a4961ee3c485ac90cf10d44339874891b1234bc14da58d7e369221bc5a70b4610daa0ac507282935b62838d6cb0eb168cc3a58798b46169434c84b6aad3168c2d2869909ca61e4ab484b6b0f3168c38a84e50b1561de20e842b1a294fce2d185a509d21a649f9889cb0eb1c542c553f3a7e612da21ac5a70b4618fc21a443780d610dac39c1630b1961c62d185a501e212e2c37c43710cf20c4433586d8c020f92c35c5112fb161a62158d2c877b1e2c1de4d778bee35dac33c7d524451f4e0f087d2abfb17fcafe93eab0cb1b4c3ba82ff03da0a427d6c07f1f59617e02c9866ae5b4d3410951b1b0be0bb416b906e9fb346c48d9841b1df13ed67da82d71fb14506c3291412e59619e30f8402b0cb3b74768840d1da5618e2058f68b0c31b84298585fa06e0b6488c585d8b9e171c319585ba9aa0afac2cc40b1e19615eb40841922a9615607f851cb0a70c243bd58519e3e102c78e584fb09e26dc35e89c8b09f1afc35c89b4b09b4ddcc228446b0970174b405849a41647f422e8fcc8d531ab4354877ab08f32c435c8caeb08b02dc14758438a0651e2b5cd6b90555610630a8210b07f07140e389d691432284a01583d8efa1beca5e8b930e3d60ee35186a10ef560e61209426b06f47d42128f18b06b044c08a943684ff02b413f5833895e1e1c41287b52ae92fb63348becaadb073cab6583186da4f7ac17c6e52d1560b60ec878d277160ae2cd85aca6ff06f424b4dfd9bfa4dfc3c95829839e0174150956daada0362c13c2a717fd5a46b4890f6b04b149c02b8404b04717f41f449fd93fa2e34503829b1759600e90684ef23e95f3ec0197ceb043186c3bd581fac7a18b2c0ed8050c695f9630a8242970f5f9494349fd970e0a9c14e89fc970f2e1c14f8a00b03707c4148867f2ccd60665d78a09054e2f6ac0bc1cf2e1d60560298400b013073c1d94c078f06301ac03c8a10e39601612198018c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x55fc04188af101e53c41375417854e129cb8752c1961e0e34a398b128d4719fc57a8b0f27be2b741c68b130ee219bc5f08acf28e62bac1b9849f0d460a9c4f180992a1605260a48b0a8d474f74b878b0b039e16540a8819313c50e369ef8add0cfe2bd43b8876b122e2454a0b859f28ee1d2c3a495790bfe2bf49fe86a30d4e0e34567836f16162bac51385772581505e9ef867f15ea19e454894170b26166c585844315d62bf4219951f0236043c84b551f86f62b72a0bd3df152219f43b8876b122e24543a587492fea55e457586a715fa1614456811b282e043c84e434f849e0d3aa4dcb0f0eea540c56e82a306f65e6455d8aa5063207f4a8b8311049e09641578acf02860d32a4ccb0f28e71974575540782661b949c48317033b07f41a440db9626162454840d581aa067406d47cf873a04943e753e19a1a34141108d9aa6671e040a285811c014bde05297de90ab115442a518f828e2bf2565c75906a1051e9ef843115160e441c18aff15961ae40a186fb06da1df42188a8b028e276c0e3918f092a02145714af78e0a4f8255fc3910779051ec168af72a062bfc57e843115160cf455f8381028e4bda57bcafb27da2a749998ab105322bf4339950315fe1df48c7843115165ea41c086cb068a47946fa838315965d0436986d72d162bda999cafd2a062bfc3be918f2666093c2188a8b01665094b30828f29861ae4577866f15960e042d381472e822afc36b8af727cb617caa0535b85b2444a51cc77f14714cce999950315fd4cce2188a8b26660de497b533395f64ccc8c7877f2aa22b2cabf865d15c54cce2188a8b115e203ca5e92f7aaa22b2a8c7c43115161624571518586ee051a445c88b298145ee05f91478d525ac210cc21904363c1a762cec522f541de63e854715a53b8ea928ee29f1f3e3c814900508c2406a810d8470d7e5c7a4c1c985130600a2483c907120a00a2801c32d06562baa7e0c46708ca400a7c7cf8f08c611bc9994f8fa60a11a49794e4d8c9211226ffcad31bfe30b26c2cd851a65371e23184571c9930066e38ba518020a6463d4dc7aede5c845dc4d2b8baa1734316445f88c2117a67bccd52f39339e8d8923b05aa42ca2f4c5e9231d3396309961299c717e4c2e866c99c30cdcb4c4cdb961e0cd464b4cd999b214dc2a28b0699b3339429f8afe8c5f17542e6862e99ab176c2e6866c99a717642e5866c99a317142024c8d8b9e171c3164c31aa825934b0c4b67865a0df435c82f295b303240444ac18be2371cb424a77a28e1f72532c481088d117e1eb88c308c6117c8104a5dae7613dc27092f6944b2fb43a346658c8219920b2d7c91f1e05947e044e9944a41f42749076944b1404275925c8fff1804ada47b7808602720fcc7b70b7216dc0fc82528f6f07ac17887d50b7a1fa412942f1ab6607aa0cccaa302122c820a3c32105621b6437d877d0d7228943ff889f115e544417886f30e3e1c7427985e50332204cab58351028e18a401d81eb0fba1edc2a3811083331ae437d877d05620c8451288af0e3e15d436c889f0de61ffc17881a10332229417a880905f65a7410e8a5d03da1884a7196e494bb538c54b419986420ac40cc4a25900a203c5124a59ac9a02fcc2f476182a207542ca81908327074404c819289973a4475282d71d1910fe30983fe834b069424d9877087e1d8433b86030b5e06bc26586a50a121b1a3b0d877034a10fc2c8899e887f61dc0d2843f0e17143c4cf443f8b4e10fc2d1849b279232040d286b50eba067c3ab85af2c5e16b40ec8af116ce1e2452e8cd919ae336c153833906fe0ed43858d2a8cef1e242c985ac899715bc3b385ac892f164c0904495aa4e1c7a21fc677092a1e343c485a50ec2125c21f8cb518f232e4265859119a232a2265c1a50d6a1d740cf87570b4a126cb178ae516b60ce41bf870b1a56305a21fc677092a1e243b381a5093629942c8952b0b5e10fc0d797ad0ade142452c44978ec219dc24a878909961dac0d285a5093633d467c8cb7095a197453881d927ca16bc2ab85912b42125c6714677892a1da40d2849b14ca339c33b987694cb12543c484cb034a61f436343bb83ae0eea52fc5fb0c591d8624a878909961da40d2849b30fa1b1c33b935b31520fec31646778a12143c33b852e8e17069435a8761033e1d5c341868714bd0c963858339064a2b02385cad9064e30c2265c4cb19ce12540d286a50b9217443b4849b0a5e18b40d885af0e16267cc54470b8ba2172431681a50a1e62a2265c49509361d9c0d286a5099615bc0d785ae89970694265850f30ed125e24b8e7107ce13846c944cb892a069439986ca892b526424a84cb0b22339a265c4950e16169424d84cb2876298a265c5a50e161254c4f8ca8892b1254a4c870b095612bc65680c30b461644c554495a932168c24d84950b2250ec53b854713bd125638581a50b46126c2da943b036206cc0da8a65092a132a580c5a30b4a323419c8b0099a315145724cc98b4a2d6a351c6a30d4a58c2652c15b0e1e0d9a530c32b2f3d297e1da88a90de5296652c8e3708c239ea52dc5872a3e1d5252cc45f08ca38ea4fac5fb0d8d267e30183e091c70f4c2ff98808e1761f426c83e130ed125e71d84dd09de39c42ab8e7a892b180c2fd98a8834b126cc34987d0852332438585ad0b6a16440d989f5034a) (ReplayFast.packedGroup 6 0x5a143ea87910a460fe23f1c46f009a41c4916923723862c2c13d87eb0fc6095c10a8634879311bc0269071245a0134237845d245e4ddc8d48069009e0f240ef83f120de00d491b8471246a470c585827b0fde1fac3cc87e301de095c2ab821530ba110a838c04d08de48dc23492311c2611c491a845d245e12049ca801700ae11142af85ab03850fc6237804d246e11a4918845d245e0fc4838922d09024e5400b8444a0e701e42428444a0e311bc02684191e391fc658591c287e301342378471246a0fc434ec595023515762e885c90c5912de2ae869c87e311bc0268f1d08de013423892350a0e48cc289923b0d321364234923108ba48bc20c922d2b82120430991a9272a617c1ff801723161484222854b096e21648e187f1161507ee20c922c809b11c422e804d20e20fc420c81fa87e30fc475783e50a2217f492f5071882e07ee026846908ba11c40fd907103c2494cc359074a0e341c4c35924083f7492cc35907283c337ec240883d001a003caec8402809b1174234804d001e0784083883d0c0650d48aa8dfb2de507860fd82ed03c107ee20c8eca83c307ec0f0850f1e4f10647964a658c0620f20f0c47108323c9a026c1fb08d211742388a650b9e491c02685032496494c87b925a809b29942e7845d223e013492481e1247e43dea2d934a83c31064923404da48e29942e385cf03f61174238804d107a003420c81e108061204925850f249d0786920850f2489013692380f114ca07ec26c803508ba1a64176945d223a446c32a90f703c201a4026545d8b8e173c41e911d28b7003497bc4810805447e0fd846908e2494c287925905da447a026c3cd009a148c00588590975491e0fd847114ca171c79385030a1e3c94015883c94cb07ec2388a65248e3c9c2818f24a48f29940fd92f70a0611c422e8469248e49242238481083248fa97bc47108ba11a453292472496111c240925a94cb11a422e847114ca492c929844709023c9c92dc419248129960fd850f020e11a4b7981fb0a1e496c41e802b0832117497b82ed249e299492252f7a23a299488d525b88d2117430185fd24b6493c92c92651bf64bda92dc5fd08d21174176911d223e37ec92d5435a23a0bb49275417a4ca4bde20b9244a4b7448420b911a83f707ec928c01107c507eea0b925125ee041c32c808328220f844cf83e303f610bc92d5251a86a494497b845d1e425044217924ca86b4bdc238842f2822497aa0bd25108ba11c427c84e1282e50d4790899f249d50d64cf9260a82f267c92e52518b920f82923d253248e58fc92852f788ba11c41f852298d4a3c862ab84d487e30f841f185c71e4e3c8400783f12c7e3c9290ac5fb0bfa48ea836c2d705d20bb48364c95992a0b54173922a992b428c167907c8f83516c06a46978b1222ec0b786590f821a5c138416f82860de40b743c387864e22524ca4914160a9c5d84a4985460a945244b418a1e5ca2585c27b2c852bd65a58b55168129062fc866c90eb13ec43a49fb8312567a390c5572b1905261c883c081b727ec520814913f6036c9ec8add290e2b3c1b789fb02922c3c06d93d915ba521c5678915122e1c8433580b3051e192c14882a3154a08042f081fd158a0e9c1a18abb056248543c494d493f72c3c06d89e3054e5fe456e4721961e036c0a4872113f62bd44f182a7054a2b74552839329865cbc55f839115222b3c56282bf07820dd4158922903661a141488241244d2bd63908b0f01b60524059829114824f6456e82a3154a07f4a438ac5159e09dc1a18abb057e0264bc882b12429290606d9503029202cc14880db161e290455281fd158a0db4147824f15ba1e1ca438395159e2aec54882b12eba050c64a834c93f71e2406d472181b61e2406d86ff161e05241d3872113c60a9c56e839130761d1a390c149074e036c37f983b0e8e036c5878a41154a1bfc0a485d10b9218b44fd83a70ef65b541b6814901660a3c127829101b60e4cb31838715222b3c0a1872094830a8c1c88adc93f705241d386df0ef51c8618c81ed0da60c2456282b1069a558c17d438d8ba2172431940db81b6526458940db81b6278c5898b0f0efe0a9c1528add154a4f7c1c1838f2e5e0db45678a91158a0ac4ab5880f2ec9036e589814901660a3c1278b0f071a4f7c56e948715d62b3c1b994f501b50e360a480b3051e076413394b081b72c4c54880db297a2e4c51c41498cde19fc57a8b0f071a0db40a48add03b60e0c1c8838f159e2c4c5488aeb0df61dfc24f80db0cba1c8445788b7101e2244ab5868b05622b14a8c8627154905261c6836d161e19fc57a866f0f0e05244f182a7094e073c05292f73012505c410884b08fa11745754149871a0524589839516162904548814916262bac0ec838d0ed60e2c56789fb286a2bf2585ca4115220524589838d06da2c3c3e087c3101e206ca4d945c93f71614ba54149871a0db4587867f15ea19bc575865d093e052455282a3065252020a4c149152229045854149961e19fc57a8aeb0cba1dc43b58be1159e27ec0a44b0b961e19fc57a8aeb0cba1c4c0598787071a0db433c87710b1251fc58592c10106099c80c955b0516525c0ad836b03fa4e92960c1d929611a8e2e4866c871b2c3c33f8af527be2b743c3838d16261a8c5488a4106fe4b04575858928fe2c2cb1b8acf2ab6)) (q (ReplayFast.packedGroup 6 0x18cca0f85dd0b961b241ea984f2eae26d20a3c36d002a009c08b88e5028e24942a288f8828f613c2ee85cb0d92530c0a389790a8a24020a3c5dd004e530c161814707e643ac48c43f382860714084907d056225ac4b986fb0efa211a0a3c5dd004e530c161956304f20f441ea8533028e33640e281430df61df4423853f1361051e1e7863307a245542ee85cb0bb20f142e983d307aa24644848147121a161c08784e9298a0fccc1e90d1217e1a7c2fb87d291cb17742e586c9002a009c08b941e91c3099ca2c413f827e540c09f88df8f1207642d8859b119726242a189028e37164c6a3416b82d6240a2aad45719a604fc38d856d131a26644c89563130e0f3c1e883d3130a197421985552612103497447c5879e0f4c46089848e370264465413f8e36404409f84310f8923661c2943c919b41b464a48cb871e0e4c66982768f8b177401385cb079e00541ea892b11f2045c2a289250b3623b23dec2d51e3504fe38d9011119615d42ee8027002a057c0e388cd2986236409f82c3022e1ef43e2896706ee04240a186fb02da1f2445c940312e11f162ee85cb07a20f54299972f0d921f1402e89410a7e24e23e2c01502be009c08b85dd05865a023dec5dd0b9625ccb9789430d92612a09fc8d92986232cab180270bba0bd4162815f027e26bc4c085a7125904fe09281c70aea237c1c08109063e04fc0b8808512ed04fe3e287bd00be04fa46fc1c70aea5eea46cd4c3119615d4480814312320de437d81c702be177401385cb002a0b0c08b89170d921df435c9681092a03243c89112919b5fe438d48cba7be0db4477878d2ac6238436d94c30722233446c88f7028651b43bf88df11ca211c0e288ca91bf164446f947f11d551b61e983d50dea1bec37e88f711d61e2c1c8974f0ae543ae8c288fea04717742e583cf07aa1b2428b5011a9c61c6a7dacfb52045351e1e983d521d5262e1c88276925b0ac44968027002a246408b812502120c7cba8905691770f3c1e89311081e4bf2423c10f0d7e5c6a38dd563130a23744c38991004600541e983d52b3e1c6ca2b8923013a211c4c687030b2615aa423c8dd010a19c425380a507a20f4c1ea8433028a351c89189030246049c296898a8e3726144c38991079e0f4c4cc8cd30efe1974423856d0e36263421992e8908f261446e8023002a0f4c1ea8923013a162404288bb202225d421995788e37264432e877f11ba261c25380a507a615b44c686f9086615f4a36931d108e167444d898909ea1c6a2b6c5950ad956ce44a87b301a9567e0e58902aac719fcab15579a92e2632ab1c3d107a602fc24c555b836e06c40c8529da53a109c79c456d82a215b287ec0bf21f950f69ac943c9343115c4d0515b9c7a4e5c08081208d5b1ab42674fafa95a5f640c74a599f5e456a19dca59051d0cde19d833715bd4b2694c916705b64b22a95d14d25060b848595527adea108c319551faa3e0ba464a551faa3e41141699030aa3f0b441759124aa3346bcb118290a9e31cdc395877aa9370de4bbb549989023eeaa1fc6a909a9467e1c4943e9ff75a6c2a38ffaa2872e3c2a38a929ff7467c5ed4fb186b609ca72dc46f08ae396a329c6531f6200e48a14653806e00fc7fd435b8ca60d6c13254778846384a8d8c46d08ae394a319d1b10c65191e49d892f053a24d2322c6450c8e1deaa39c0712e455176549829f139949262e296049933492415282a313a90a8653e82a1193128fe1518a3e951f5bec0878a8ea497492c551545b830e58ba643d1af2f0e321aa1ac5c72be54d2e4fc829b16654a263cc925b820a4e02929c4552511321e9bb828c986730cc18f8c86a49727841508adaa493273454b82a71545452eafd967b229617948a44689871e5002343c6870d1259e2343d2ef0d0e4c02923d40f2fd6344a643c31b15b5291ec0c8c87054a0a8c5234c8794f60a8464b4a6794ce321c5e55241a35e4dda643c2a1190d48fe15282a7174d48ce1c08c58a45b2e3c14f8a08a4531b941a252158ee20a327d3c78b1f4d46a693d84df250530ce561832b1865465e85984f12159462e27b84f521b944bebeb8a52a24309ec3209621000e094a88fc461089e4b9a60cd0af09f24c0a601cc1918060a64643511b8a2659a287cc06b011143a682082d12241291652290e904464522522c22f042e465a1f8c5d707e122ae45590f9052e0a5452250f994360a8460450f7816a02bc2235075a25e1bac89950718d4a238a039c07304ed2b568c78ad499cf1cf4bd647f181660a423f1d0f907c5155624f85548d2b12b434a468d8e364f6c34647998dca5c023c8d1cb05aa41a2319cce7229918362ab8fa287e309749b8404d8a0a48a201ac04d08de470c1f8918b006a183443291188c1b00d42378469009a48c422e922f0faa1fa458591a92b820f221f8c03508ba11bc026922f08d248c40ef83c9882e48b20efc48130bd00d6026846f006a462c1f8906f246e077c120911905c2485a0efc04d08de00d48c5923707e218548378633242a0bb488c40ef9f5a50942224035809a11bc1f8906f006a11a49188471246a117491781df079201e42429073088e4ddc2ab85cf235203bc919978300d20f34916804f0f321fbc3f843c988de0134838922d009e0f243f191a908ba48bc23892350caa01fcb1f923308f218348e19119042e) (q (ReplayFast.packedGroup 6 0x26c41bd810f202a15341ec909287e746a427a84dd25350f1613b8273070609920f1c787053a1a4a005c0a9001502ae1e783d108464b7a054c53b0a7a245a005c00b004e00740118015120e151c4d4400b8bba172c1e783d5001602a466980ab11f2244c48c859d0cba242c363900c815702ac2a385348157334c2ee85cb079e0f5426c85450d8e272429189c68153515c2cd88f90a862492005c49507e60abc2a8854303c612541f982af0aa2150cb99876907a20f5429681b10b6a048c4658575015202ac0e2849b073a0f141e783d30866194c00588631092535c2a389c912c2271ca3f837f027d15460af83d12e661dd41e983d50a5a06f424c81b70ede15cc465839d0da615d401383cf002a245c488890912261e0c338886112020d9c1b6947f1232166c3a0890b023240520f1c59b0a8e26d2055c3d107aa14b40db83d32e661dbc2b98547138102a61e897330eea0f4c1ea852d037a12642a389ac801705140f188710aa21d6c07995972246216405480ab0015167e45d85350a8e23e42ce890a8a6b26d42ce892a892b125429a454d937626c42ee80270b960f3c00a83d52bd61d044df8cd30cba297224ac54d0b3e26f44df877d06da15d42ce8591124e268c4dc86f9028a1a5447481c7010a1ae424a4695934626fc1e783d31376334ca3f900b096226aa2cfc3cf07aa1d0434a851c8a9b15342cd89be8a9b167449383f3055e268c38989bd0bba172c1e783d30d920e0435c8fd3256a115c962447b86fe54d4a7f93b687e715341f9847b124e15b62ce8535936217742e585d90ba6150c48645238cba403223dc3f308f614f429a890a88f7167429e88f887e70fcc29d83f30a9a17742e585d90ba611ec4df859b13621514486447b879e0f441e98713134626ec669865d2c56188c980965d20110fce2a689bd07e6245c29c89b487e70fcc2b6859b06f604fc06b878d139226a44b093d5138e1ff447943f38ada009c00e8023002a167c46e88df08ae239423d851307e60f441ea852291cb057c46f88e51342167a291d0950a46426a472c027002a0f5426c88e509ba047c84d48e5879e0f5427084f7255911ee1e783d50a3a057c23d48df879e0f441ea92ad0a464aa246ec3d107aa3fc42918ff491a75714c04459f87a20f4c1ea92b70a464afa2a6c56d07a20f4c1ea85332e6614b436987690ede1dd409181b7036206f42b984990a9a232c17e880b100a20644698917138226b446e892b038a05146bd8961027e5adc2cf89c891bb245c2ce85431369234e2b6973307a20f5429681b107a606dc3b78573004e00542cf88d311ba168408e818c91bb16742a388f891a75ccc3b483d107aa14b40d886d30a66153409188cb05fa201440c880b036e0f4c3b78573037a1dd446983d107a61264013801d0046005448389a5133607140a288df1af6253a2cfc59b0b3d234eb99876907a20f5429681b10b6a126c36985330a9a048c46582fd100a2064405884b102e06f41e98775093206dc3b785730aea2374488891911a6242246ec3d107a612641ea8573038a237c46e88e52d6e4f7c06b48e5935e53044e148df827e5adc60b8371290a260246ec96512a22564469c4332785232e1e883d50a6623fc2a389708a9b0c642a6459f8b3e22ee2a18541122d167e4da8547121515b62ba83cf07a20f4c1ea836d0ada167c29997330a5a1dbc0db86950ae622ec3a0851d12d626d448589b32d3a202c3e49457124a0514a9a48bb8bba172c1e783d50d9214744b589b5121626cc4db984f2d3a1be43be871f1136201a2cfc56d0b3e26c429e890a8fa7086c10b8f0482db07240a2816c8f8b1be43c0871e8f5f17742e585d90ba624344dc89bf0df25f5238dc06b0c8609522cfc5dd0b961a542cf941e8d2b062423d459f8e821b222b6c4d9004e0f3c00a83d50ada580c80a456d89b217742e5914e8aab053c1b1454d877e25a2274c5f71a5111ee0138015022d0fce084890683e74fbc0f5416b8a3a1d0428c41478ede1d1a06bc1471332237c0a3899901ae008c00a94570139035e46e81471332035c0b5859f07e505ae09f88d3079e0f4c0b540d7828e266438d898d027e234c1e983d501ae3f1c2a68fca82d707cc4c240d781ae04fc4698fcc81af051c4cc871b131a04fc46989911296237405185750b3e166c4c28923131212b40e3814501ae1ebc3e1816a87e726140428922828f051c49183f30b3a232a1f9c9850e260fcc4c88cd30cba1f14041849b028e248c2b6898d0afa04fc4a583d3263a10cc4c384b113222374469877f0d2a22ecad943f3828e248c2b6898d130a15f40ea871307a20f4c2d9876b1322334c248865d2622261c995847b2639051e4c2813f12960f441e983d5028e0de44ba949709d2261c4c887fd07e62372274c98d130a162409f894b08f210cc9e1886310925e94a604147930a264409f894b07a20f4c3fe88dd028e261c1f9c4b12d29051e09f894b0cba19cc3bf858907a60f54a3f849f131a525c4ba8a39117222dc42588910cea105c345413f8aaa04fc0a383d507a60fcca4b898d124626641c09563130e009c00e8023002a2644a3f898287e7155409f8147124626641c08397027e15540a38999079e0f444c28cd31322197495e840b2565051e9ef8015004e045c2ee94c30586051c4958917021217742e586c9079e) (ReplayFast.packedGroup 6 0x240a3d7c7af02922404490802712520a7416a9106829307a40f388ed28521ebc48f878906de052449047af91b61eba472c0250026045a46dcd2b1222243447c88ed0f1207a40f39429004e09e446d82710106196448989330c8e24d449d88e502861e1c24d8e010aea5de2489c1e5048d244648688f911da07a40f3942903ca091c49983711269243610a81e50c5d242e01382950532263a484c7892999241e41083ac9207009c0f281e720b6414413d904891ff126c9e248fd804e07a40f281e7234e470413d918891ef069471248f3807256aa476c1e711ed18be31790e6908f050c42348eb83a653b2468c84b0ce90e4e0418392916b135c28d47fd8c46170a3e1c7672871176e1b9980888f70cd4c144027804e0e56b95958303ca46bc0f3828b03661dacab243938cb25e720adc7c310360eb2013c15b004e515c48e402791da056c1c98027128d0e4e0f481e7071650a2013c02712920dec0e4895b0f0e241c1d888210f9250bc0a197930106057c01285cd0042176c009894d010a11b422d88d101ca111c41e8117214d0b16381874882b70b14013894912c60e4c48e837f072a208440c87c9101e11ec4ab815b128e0e5cab587fd020e0b64475447b804e25240a2858108f623f23fec02712920dfc0e4814302d2020c46d4393920e258c1c989470df6009c4a4837312b61e1c3fe88b51036226c67b826d030a02644a688d10cba0a9c38e911105da419a45ac963004e2524ac481cf11a2026467b47fd804e25240f387fd116a56223fec9090726251c37d802712920dcc3c3881b11361ff438e42c5858a155245ac1cf11a2026413745558bbe17343644395804e25249db88fc872707a40f383890aa90b164ad82c5123a22d41c5873f128e050c013894907261e1c47e839501065e7245ac2c5123a07a40f39429128e050c4ad8393004e25243c3826f010623f41cac0271292072408481690f86206c96742c592b60e4c01389490f0e0e5416288d1054e602440f8891116a009c4a482a703ca079c1388659129a12b4bbd868e916b009c4a4895b11a20a9c3c39809103e22440f281e7125e09c48be86590d1e12b44a642c5872a0b121c9c027129207a40f3836d28520dbc4a342c58132236a013c1db058a009c4b142c5920e23fc4a2839311e60b144a385df03d2173438986fb120624740e9838f12b61dfc484871d116a22bc401880f05625444aa3922b06a2041c4ab86cf028216640c849098cba2532483c8ff128a0c7c47e490391fa071447f8945058a4ffc4a3490183ce23e4be0826e91ff23f40f481e50f32254c29f895e91e723cc1c9c2c5128e0dd41bb839312c523e60f3950311ef335413848f391e61ff44b148f391e60e4e1c9891c91e723f43fe896302be00940098109022e23cc1c8903491e707a41c8906c91df2b2c17e47fd8d72257a162c1e903ce0b1448e87fd11db042447e48eb83d2325489f47fd83d2079c162838328520d8c0d781b911da258c3fe891d070223aa476c3a100264de2475c5df0b9a1b2485147fd923a0e040f48025002623f408b810920da40d20adc15b0ff923a60ec88be91cb24d4497893b1266246c1b8948891bf237c26e84e12101237e84484f724f523760ea859d031d232e920966091770ad41b548b18cfe5e1a455c18710c301d4a4845c18f0217041d7484990c2212420e96c491170df45b14871a6aa4792431d5151e5a1a7c7bf486190923d442088f5490931064215842525b1209627a84df25e9205e27884ef09b64be20b2c16528651ff60f481e70e1e0daa3d7d7c111b51e7e45589fc8d2b0df41bd8b728ca73f1c8f4846f23fd1776533923f147e28122ecd5b10759174e3c3879e8b973264925459f895a127c4ec457380be55b22b6c6332f6a5bd22a8ceeb1de21034774454dae26466c20d91928a6b19cc44586908a6708647624523904a529c4584495884e46d2219c62325cd0f569ae8fe887a7482c42a91fc87a34c8c80992eb08ba40120a4c1db02910f3e816904d05ae4152162c3850aa9068e12782af2e2d04fe15294ea8233212c40b849f0866068ca3340d783da09fa055c3392d6d00561bc942c80170f441ea80150a5a06c4005973301531da42d840278f160522011d343215a138497a4015801617742e585d90ba602a4486801528ae408c2a640158016009c1e7801507aa28d405489270bb2174c2e585dd121a002c01383cf002a0f544d8811902164d0c856801d89b642aa005c00b015202aa005c00b02be167a005c00b01ae5ccc3b48023002a02749ea83d107aa14b429981bd0eea1774013801d079e58ac09f9485058a5edc4bf854711f21544483413fac560f441ea8533003a174c10996e52c560f3c09f40d787a20f54b9987750a66002c00e8023079e174c00a80d7013a099ca2c82132c56091c09fc9311889035eb99876f07a60f541e8852d036e15cc00585dd004e172c1e783910d924e8428e85a0815715b424a813f12aa035c0058575004600549e4878d1346027424d950327aa26ec66989bf06da0e0c3bf865d0ce625ec055957f27b61a2a24ac00b0bba172c2ec85d3121a148c0c384950a6a15362a189b08a6b15d42cc941f0d6a1eba291c523092a26fa291c9270bb2174c2e585dd121a073400580830aea1e0453044959346002c01383cf07aa515c2cd89272b46)))) (q (q (ReplayFast.packedGroup 6 0x275c51e88e514453896a2c876b2cc51c3638685e09c0703fca054e018e761dea6d8c9bf1b6137a6bc090bc9b9b3e5c7d084551f3136c61938c2c9b07360c27e84ff2505360e93e8501254135ee27d908a9aef13dc27c84f325fd353630b84028dc71b8c8578ebf081e42d2371c6e3084e103475b46e39d6a106c85246df8dc61b7c2f046518ca21dea5fbcbf71a8f10bc20b8e989a53192c2f046b381fe1aca68ec01f02692d568f1817f02ee2d52684c72d0e721dea294c0570a51335666a86f10dda4b4a24ac9572c5110567ec8415092a3bea20ac40d081e3bfa209c4151e96104c7a344159a124aec20a92c69a13104c6844d17ad523daa209c413085a3d0a684c41b257133deb858fea99ab49cc375926e99a74ddc8054c9983da3434a6a830d0c8a178264ac1ed1a1a070c4ac972c98af06e40d98190980b5b4c6028ed1085a4522602c41f08423b720bdc18302f6070a5f6c9f720792d5609a81c2959749cc176907e85770aec2f04a79845e08b47a54a778e6260ea533d13d084e3b3a530c3012b9d2976172913e929f03e401447918f22253a4f9c9f3021a043c4e549f393b604244f94a4392b61d1251fc6710b8528d617082e52225289631f8d1693fb05740e149f785c20b948b349ed862a1844316479185da1e42436c86d11091e9e06680370f4e271a4e4c9570a59271e01b90f8887718fc21d4707a9aa0b022b3c567122115c63838570938b1dec3a283a3072d055e0ab8153005114a6294950c938717e4ada49c18a12267a4dfc323067230fa4ded44b01c52686339829f180d233646689a12069098e1318157297d18c62fc863093770d549cb49b98b2202a423a49b58f1252924d9c5250ab2156c3bd89ab2f7d18662fb96d0820b041435895f68257559c09584d68677186419d964c934f144cad149958a5e04b408e44e3932a138c86884fb2155138e27184e52165265660290d6931f01ec0e1496f83920cacb51496d838625ec9bc46c7afde1b1a49dc3192aae59148c848ed83920dc4c52942e82b707241bd815b11d924d60ba9378922f26ac2014915a7364e42486c38f069123ee10d81ea91eb1444b3448f1801a54ca473c01f09ad236e3118627164523668018c7d06662b4a46bc3a30f121c1430b48d58cfe0e9c8bd48cf98ae0bb483d48c9865a1ae432e89168c5f5934aa045df931e04b429645d58bf6215a2e6c47123e50e4e176906a8043079401083930c5e233a1c9c0210baa1734478839303d207941a1879911ce14fc464439382920cf446a8393072223d21c9c39303d2009400991850d72235c88988d9136917562e6802111e2052446d833d11aa0e441c188f5230a235a2e6c02111e20e4c46483330baa4fb446d40218bbe00844b785cd10f20794317893e8b9b008448a89c5121a009c051899506561e1c02f956d095a269a010c5cd004224341c9834911f60ccc2ea48fb83ca18bc47d490d8bbe009c46d829f052e25b443c893a8bbf177c010c14900420e4467b402182920084009838f0139177e17a839311b62aec1a185d583d215568ed910505ae46fa1c9c5df0b9a1554486893b119e0e4c49a4555936615522e6c5cd03ca175431682468aa716042a945df8936177c2e686cd26fe1b223d8cec90f623c12203c799080d0e4e01380a3053e19cc0a4836d072526de834905705ae40ba4dac1170f210e4ec0b8393291d26ce1c881489363103cb4049af8ce6174a4d6c5ff2ec126ae02b95dc935302143e646098efe1ae4196871d296618224d2d2c308b24b324d1d5cd089219443a549a1a27e0b6488b499b817a00a2423c6fb108d26663a086a52d7e50322a9c1450aa65accb5b4991819200c453b97cc931f14acaa086dd05810d761ae8396931b1c0c3a341198afa19c408c49898efe1974a0c49878b2216c40d88474930b011407d850b0239185e30b98208017002c5f64983801654f21f8c00b07e126060058a248e0f002c3834441801611024bfc00b306925ee00594ee92f3002ca4e4977801653e200dc00b003519ee005867a92eb002cb9c4973801658924b8c00b2a3925ae005956e92d3002cabb496780164eaa4b2c00b27f9258e005949492c3002c9b1495f80164dc23a7c00b0e9d256e00593b292b3002c9b2495780164d9a014c00b0051178600585e091df207440c8809101e23ba4aad37701de5db4c224953850a09ca4a8d3910cc64bac38a92e4929f4d6c881491183761dea485c5c91221176e3c085da904b13c441241e38ce6078a323c90b0c8d25361c594c892970db4a8f494986fe4cca22fc49b08bd086610b82188b2f1c0c2cb4947807e35da15cc5df057122ee0a988ba928b34249f048758be621d22f4c5f70bd1250e0e79826928306946c14939834a37a2499c1a51c6524c60d28d1c925f0694733492d834a3992495c1a51c0524a60d28dcc924f06946d84925834a3532491c1a51cd124860d28e4e923f0694730491d834a39aa48dc00b04f2009ca1b491986f229e248bc78113ed244e1ba89ec92231744b9849038752290a3aac1c50ea924060e68a60800b17c400242b98dbe0ae247ec4f92d1923e61b78b5491db0724bb148e58646552a112c53321c244141128ec891b7009c46d829b053e263a46dd7db004d1ebe91c80351fa905260a4945711d905260a488db0f5e23f246dc14911ca) (q (ReplayFast.packedGroup 6 0x44063c486ca927b0a8c49e4fe5ad2244021ead35d07aa4dbc2298fe4992f325c9b350a7a1c249d26f4cbbb053233026e6cdcd1bd2117423790a6a07709cc9cd827685b340ec8ae82d922393c86b1f85d71e41159e2b39146a4175c343539167820203f48b382be9fa34f7c1a44a35946a441482c82ed23b53f0e9a98bb90c462eea670c64d089127f61d083b7070627f22e6cce11f8617348f74ce199c211ac2368fd099c3482c2378fcc8ca7338432953ab89de13dc8314651a8ba2a8a326c64d0ca141a6a328bb8a05f50d4bd64a35946a40bc1719068a2fb07448cf50e1a2fa43841958333175d4e6e12c839697cf03e45f35371a58a0b0a4dbc2ed24211e463c889b6a6df4d747f15275a4ea49fc2059284a4eb105c2119274a5d312a424e8bc2992f18a49748c96a6cf4ba45d653658eb652e277fc3a51dfd4d8e6438ca499c33384a6e8fd099c3115422e8fc299b7595c6708cdaa6b72eec2a38a98a3b347648e9868323ad300e6019528994b3eb46528e46809b14c4295812d00994cce32597aca6234c44c01532b8c962902988c4f509e247ba5b9cb4516e60dcc5a751f1836a06328bfd17f23e1236e46d8b7f0c522c82916d31124594c8ebb891d70dd6476a98ed31d05320a9450f531d94fa0a5c6135311a6220a641528a1ca623309414b8a7aa45b48b45ed530992ca0a4297cc7052c154bd614b82a518214ba63138623175d45fe8bf821d22111a8e2eb86a2a5cb147c28e859109ad4b7e3ba8316a44f489c17382cf20f1489e91382d5213d4936832910f05aa4722423d159249a0b5485d47a791264dbcadf45238bd608bcb5c445188a21e9a1bbc377108d127e24f8522934312bc4d04495aebe125295ec5f10cc926662828998931315f44c44983ab06260a1f8c5c707e1066e3c3819a9217175c4854969872a25a24afc39512bd4136357904c84c702dc1315297894e51528cdc5570a06171c224801f0b92135252dc1ed2335234e0e388d28d1b1dfc3464535838a296a291c29d0a690a6e14d85228337189c0cd497783d225da929d17d2579465e1349424889b0b9c174909084c30984230925284c34a3c226929682a7054c130502d89de40b26bbcd77232d40b627a902ca3eb47d488482ed20b927de4fb957c972b0c7c5ca5009838a4022967c1432a6929e653c8ecf047644f2901c3132e8e256283dd07b03ca0c3a8f5c273258a09927e4c35f04e139962738e6525f1118e2318fd128a23f22231c46323d611bc901446388d2118c8f952cd9e6e08b489652c584e60d5413b52bfa6ee09ca95ecbcd174e0ce454e52b999160e045a752b780b6258a959d34f048d25e6ba3897882d70e2c9cb816aa55b0ccc644529d865a0cac57e5293a8920932945c41924e949ee158814311dd48ce8bd923308ce3f8a856d0ad15d549ce1c58264a4b711549454261829209841b44d5998fa1ae463f4d519aa211ac2368d589aa339e42378d50a497054c7b5523f9e6211bc79e5233a2f649f2915c15312c50aee3be86b90de5098613082bb06cd23e647c9232a3fb573c123495792ae14ba8c1c98d02b944368868e9b08aa3a8a886c46f08ae3dca03dc07b04c93bbe7778f132306086c8864501a8461404a1584e2a3f3384c8d8882ea387522c9ca51c1a53a49f2730ce610ef546fe0f68d0d2a1e4d323c8c1070f214396bd082bc9dcb08648828ecd0442439248ad1410dc60b9cbdb453388aa245210cc533043208b41158ee4a09b0d6415f444580fa1112777d04d1dde085c76d51b583920ed28d4d83b2b4908f63b8874a846746a4119913d04623d2a119c233047a3b3a8d4d26f224e08d479743af8f0a0eba8d3cf4b082e3d0a8cdcd0d282518be317879886cb0da40a9870706c936166c2882ea3270e944ac80290386040418b5191885e3c320f7c1ef04fd24ee49d9552a3133c4c20d91f8a2fb0cbc194833115b945eebb9929308c63fa28b7d10923ea0b5c8e151678746070a8aac8c71e15453e82084e722d944fe9f3913f085a108493f513f9e62107c79d5123a6ea6152888c44f201d43e68ee84251e1143be00b820aa1d74f943cc50e1952e0cb455250d7954e0ccc5ef50d1a3c23c2421391dca193441c8f082351e1142fec308212a15b2bb45649185157942ae4b5964aa14b00f48174bf9abbe36c45fc8ad29b6336c4aeb4bed827604f475649f797da27dc17190c8a137109420c96068c6718cc2129680a0f71b7c189506d837a199c148506b80be279a833c05f1411415eb408425289218ca82ac6df062d4146292877aa047408c121504d845a08848774acd821a043c5414ac395862c445879185159931962f985f718ca45da386c5fb0e52607a384c36b0e121c32824c51d202a463a816cd7721ad26c68aa89b10c65408e30a972ca0270a141215011a4b64e22806c425085649e2387c70f22dd347600b8d1ca0130424c075003836a07040704ff5b01a084a547d6fb151e2bea7f8c42f2de93fae7b5807102b93f660e8818e9fa71dbc1ac83169f97504cb964fa1abda0b02700c72f1c013dae06f80dd03853bfe36f877a9df71dbc1ac83129de301441084eeb9532042458d4ec5a266445416c90329cd726ac2004e6985060c5a733d4130421177e9d285de9ccb13f4271450189c61404a114e61a9b61b842f04e4fa4720b548584e3394aa) (ReplayFast.packedGroup 6 0x19a43c484b3235e19fc05f820112d2256c53b87491cc2164c2645521a15243142138ebaaa3f51b4c2f85c52d3d461e7af82d71e39086e889918704363c62a8ec789136a1c0c0da963caa2b06d42d851938036464a5b6cb6d15154dbe2a2936eaa1b14dc4ee542982fa50a2110c221042e3b5aa7cc5f90e4a1cc4c0f54efaf8a147aa75ceff068549069208e46a1cb439c18094ea880f23c486f8406851357bcc2d828921c953b61d0833d2e5a091aa75d61d0f21246e48d828aa9bb0a144b85051854a4142a6dd46d2c9947f619e91fca9af133c80a505196660a5c59046a98d524142a66c23b045e3b42a64cafb13b60a9c56a54c599fa326c1538a7e98ef0a9c63b54c1af5a192c13754bf93922c12a32c1d901c202c4a3254b9a35e1fc425953ada6ee4eb2a59d4251f5a43f2095c5d1097a04aaa53c033007a3a9aa52c8f1042542aeb2990ab2c9d124624892faa93b5b241a4540b822a502aa4bc09b0051525618095eea91f4e8496dd7f101ea03dc7b54c538686023c77f44cd84da052402c89630c3e07c4266800a969f07c49c095ce962f0dbc58b449398a60dd45a74491a5b6106c7ac40bd8926124405e9536a9174d341839722a8db5094c2f895f2fd20a2a6c4cd89285547b60fe8246831b06cc0c644db89b647b2a33c247069142ae089811521555196924820ea2175b6c8859201046a3c42a2ed42f023a256407c8316a86f14f465b41fb884a07ea488d4371222108c5a5c42f1ea92446a1b92ef084a3de21b0c303060a0d8448881c29337549c3cc899a843b08741748f890436468210ec2e9046a087477a4af59ebe10b498148f995ea2d2c47c5455ac9a082cb41805109311ac63588516933723c420246818d021dea05cc0b91335514632297110ef5513e5a6837518a1123e99892f3084e3df20acc159091d510652d800a9a47384c21284231a4550f661782e9228150de215841d08523d6aa19c2e705d242caa17c00f2b511a0652d8680a82b12a42558a06a66b1844a785051a82a15648289334a85b182c1785225829219ac4ad8748a43744d491282d725691abeaa186d10d5e486a1b0c1c306c23f92a15c959062d1ab638186aca6c717a42fa85eb26053ea600c8fa8a66b1aa426952ffaa422f72412c8250b0e16145de4825964a160c58d4817902e20925ffd36317fd209641292ff09ba4cd287acee122ea08a487a541f9dc20b4c76540d5810a03529b1d44f0d1d4d0e3b385b0a53f4104175917486cb0d947a8c2bf2eb2616a1b2c36906ca06e4bac8f5096db2db45b852818ede1dd43bb8e60a2cf459c16051cd8c2e1782623c45708de4c7a556cc0b06662ab2617d67f2df24b8420d930286430c84196831b188d0c866178321191131a6634801700324d0a6fec0c91bf93f868e68f2f01923f8293bc9ab0386245c05c8028931f01dc4c7523f81f2571a57ecafd065a2b526fbc3ff0802173c6fb5091a1223a842118e96a123109421790009f7f473c7df846d23a93fb62a1854115d5360e03f93629af7061ca484b399b0642046bd9090920748fc749432792062ce4543832716a53fa6a0f8fe908da11bc94f4fe99fda11ac7f4525ba50249dc235925aa853044c0ba89ab00514a06940929f08a64a3aa11c6c30d8a178293ec4251e7549de93e845924ed507e940927d08e23f8aa0ccf3f05da3ac2a09c6a9099d27d6c1d89f4a5171094242d21722520b5c94140c1890a030281fd03f25163cc211bc22b046e3b5aa05c11312e1221e44381ea84c3098494097b924f14ffe1f39322a7f300640ae53f79e0e10948e752338c0248ca9f3c6032466538a9a8cae9094f275c2538ae097db2fb49fb51ffa3ae10bc78351e588a647fa814d0290a8615045525029a052463a5b6c53f16d9474ec2f93e6a053151c5e64f51ad9a0b02772c42f1ea135de3098498844b4d446bb902923c9087e8858f110462474a10cc2251dca086410f49eba7f227ac8e95353a6a6420427c9282a7fb58f42f053f18bfa509a9f7c6df06294f9eb0c83ff2c52186c18a53e58cfe02fc14953e1802220f29eac77b0c2e1b9a9e1c01700324fc44d5415d802e05749a653b38dbe0c429cdd4611f454d4e27a84f721214d0e0ae89aaa5fb4dd49a252b9839a2ffa936c2e924d948e69a6947aa20f141c88352338a1e0f828bdd10703e1449e0318f06a20f4e045cc852b0a5a1874b4b503f884a102c799502d859a440a565cacb224d40a617191069fcb5b341614d77a6a24732645d23322f649e234ac69525710f3e16a922480470f3c7f282d505da46aa00ed343004613cc00e4b73a05a35da1b8c37116e6322c1bc8c529f83495416a916298d34d4c20248c39f3e0b547ed445f9186117c7e0437196e60dfc1b88c689fff298c4ed853f14d13f067e092fd08d23ffa802c4df09f240fa7eacfd505ae40127eed30505ae48e27dcd0291fba3ee29b7c53919e94c9e27c9326a46b4bfc16b9234a233043c0868a8886af0c0c1ab81c29297252c17482cf2475252e8a682d3223123364a588cc9117222c63f83811699222e1bd888aa6cf489c89e5353a7d2185a90fc7310e4a3bfa8aec18102f2070a88ec5c528812cb616197592b8d24f6596829916bd0a56b4d893d156a0a5456d47198e3245c24b6c1e5060e25b2732c2d7243d14063a0827689c7140427184ff1cc9))) (q (ReplayFast.packedGroup 6 0x3a625d0d1a7085e2e1620c92ba93ff2e845c2829f13fd45560c297f09ea700844ac948b062d231e8aa88c71da2085c7744e97a99a5b824abcf5d1ea6117474b44c5803e13144ab45dfaa82177a90dc1fd235d479e756932d1e31252e4a5921a9b131bac6c448e791ce1122383d1e70e0d473632291cc822f05dc08b5217ab622a1a193c163064d08de94182d7242d087e10f8237259924662c48918aa670e4439f8748aa2b4f241a454efa8ae046aa76c1b3117d53ae52d821282a7007c0a98264a9bb2b4c5749441854e275a9bdc6fb0df23172984c1130e9d4b2675880c91f254a06117823b1d4d329e653944302423932890c6c30e4a1cc4a204935837624d2111c223224144ee89d844c97c71e245f1517d872a4c227f5c09922f93e9e1c38fa687e30e541f8494f83d2253a694c1e71a51326606f8fea8e1b1cd43864c9583ca32524d1c1e919311b1e2fd86c6926b06bc49a407580ea268a304c37d0c1126060a48980a14711349df8ff6977f11343688ff697272e4cab544d7822a044c014414b8322052c0a884d6893f2e2c5da8bc917962efc24f8ba6a08b0b0415f810128091b9e373937a858b1e242c982c485a70b4c8814acb83fa58624b2c965051d297626382070eea25e23a7c1ed1a1a1d3a226c44d21462b2c52e903495970b7c16e9044889b2b2c226913305d640ca89cc769250144b689692c905be0b8c89c546da8da5ffaa60c93b284e0862936c117003e480a896d2c924da44b2a36c6ed0de24cc2851c2e105b60b8c851430f86220c3ca32c76930211aa628386a8a8ab29541538cc0a89b5b3415e543d87ca0f842ce81948b3f1d6ca4044a78b3e129a802d00522d6138482253eb885210ac7a54081829a02029d6c9a910414e6e9cd9396a65b0bb476452cb94ae31fc1538cc29d4b3a3474582ed1d492cae1538b2aa41b4cb4375932894932e6487e945493274134bc28fca817b4d7cb2680bc8aa75bd4b79842d2d0112d625a85528e930d240438a490c020f843a48c8d26fe29023a4ca49191a29040438601107a003cbcd83e12896090401094b90b361e244c98748a0bf138427c92ca97bb3ab4832841b20bd29261a48a49048d1a6e34c869b23892926b648c1f06860c04be88790854329241508bdca0c751e404344eda40a418c276920ca6c70a9c5a6531d83fe537297cc1ff12e1492ec2f935f169d36268878cf585ae472260fd86d010d272607d89c895af25dc1b3876f1b112ace55995bb15ae2b72559cab30a8e14f460f829d19e92ace559853b156e0a745874ab395660a7458145e9a6c617a48a685e72291464e8d7919286b30c141ac877aa47b424c17692b4a45f360c13751e787460af248dc25b1235464e9d688b09ec30e0c15f435d872e0e8c1ae4e6ba15e0b5491b4af5ab9a09ba3a4d2f90e91264e334866b0e5a53aa043c0870ada33940438c448aa356e4735412b8746492a043c08715ea2444043c0870aa21e9409585f904da400c38dc72d0e72607a2a8c0870f4a04aca818149010e17e4c1c86350c5a184c30885510126025c06f80dd23260d0a2a8d79b0bf218b4308900329e215363c4944c899b437c3cc40878256021c266826d03ae0e8409796532b724e8c13495030752030c38d9465249240bc8738917185e450420a85f51b2207ac3ec87fb055209ec2a685508e374e8cb2981d70c8f4924a7644cda7be021e1a4864704d23d84136812b099a0854123934f17ee105403491411b22030c8178c2f26c607ac3ea87dd0fd21ea4043815f072e0d2c387871b05ae5ad48398993247a103c9174f618692191c095826d1ec1019601880649dff547cae74647869204ac32380dd01be025c04984cd249252740a48247192a091c04c81492f6e0d0c47c82032455243e21292e68c8f0d2426697b723ce5304a1e44cd899a04ac1a1954111d22c12266c6690cd61334134872d0e72547c48781e5048e191a266c349263a3bfc095826f048e13345a7531d869209ac8f3c12b1ec3091c072985e9dff19ac09580b328da09acb5a456d8ada1094c2c456d9e1610648f3412b8ada3234520856d0bf218b409586112f3634263a187392a2a34222b6c56d1221314e9fc820e9337103478f49939ec23dc42068f528adb266c622899318a604ac351856d245a4fac61786b917234c745c88bdd053e282a2b6cc530d464924095899b188a264c12393eb185e3bfc1c1838f067a525410988f10ad93bfea0786b91429266e4c98eff2c9a266a1aec1c306ba1dea4cdc99b29c654da4cdc12b0966122462986a32492264c2d58c451a461e7c2188383205e3f944cd83449dff264c8fe95349327264c0954c53825609a4335866907221cb439c84b3284a00846228c530f3d243eb88890f1dfe091c1a0412baa6604ac57ac5f90c5a184c424412baa6618d409587a52a65205e28b94ef09ad04ae334953327be17e4010862d2f36184c40b812b2ce6132687c82e9306d04aea9993df0cd213240954817a43e0d0a095c5f90c5a1844309979b0f120904a8e812b29f2339ca8a412b86860e94aa0812b29e2145c40b97ce891f123c57a841f08423e22a9bc79f1889285650a9766aa6754cc9ef9535afa23112487d7112b9e243c77f551fa84a547aa99c9112a663f4205dd81b017602fc2005533a7be54a625996c7235d13261d380210cd6) (q (ReplayFast.packedGroup 6 0x4e8c0078023131650d41e24feb808a021a7e9c041008a396a7b6c3a10d96008a72dc087015d3656009802502392fc61d083a50639078e14e8bf103c5352672d8d951a913c8e2fa85f7250538668e784e9220935ee8e7910523aa476c27d84e89a7f34fc2368e18887f10fc2a397a715a508f63b5823c9933184c97b4c898b2213044c385b10ede5baa617c3fb0a612fde211842530c515462a88f1495af47247828235220526c6644854715a92546a5990ef089122eea488d7b287117a62f48417085e3db238dcf6523f63b72340c3092ac5191e8d7867f30a517a698a84191f11154609c906486cf0614a47405b878a0d0a011c02306ce572c043805a815f0e3c13b405b86ce016c2a8964b015e0744a58827704e60e244d8455186ce008c02d88f1279a572c07292c1272a32348f58ed286cf016c1b380e28923166c3a643678046307c02d827700460d9c08d838f0686016cb29812f03a256e4a7a82470612081434044138a8e50da1b3c02300b6594c09781d9038602bc05892c101ca136410a824704e63ec4327985f26ee0d9c21987890b52104a219c77b06125dfa209c5e90186230468b9141185e2fdc6c881eb09d21f743ec84910f52220438a89c712a210cc6624367808a253c95d405b8046026402d836700824efc12086472ea6154418b876928750d9e011864700b60264123811b00824efca8781d927be3344a1d939330be1d9c1b388f90825191e02d81490046010406e80df291e24d40e1809112b215469ef8342887f5e3463e435f883210bc983405b80460614a47805b077250ea02dc185273e4e8407b826700b6046a03dd5371e464954213923080b70764a1d93930ece5e22011c0230aa2191a011c55104ee15449ef8023289207640118c8d0aba15440a48241012e021c138834300b6543c07392e301622b5caf4405b8126025c4ac8cd103b203747b5807b02560d7c4b18799087e016a03dc07b1fca4b7c3f845518aa2008c45d85f90e3522ee2a88023117609cc1c581d925821e2407080af1f6209942e3981e8aa3008c45d87a50aa2075c9d180e1191a55b22a8c02311761e9413985512c9653dc7f580af136332341324551804622ec3d2812f04820e5c96283432ace18b42fe92c50f3204bc0ec8551136122ee011855d11760cf41c182bf20ad22ee01182411a56076404c8093012e0d0c4ac88bb072e541c45f89b52512326245dccd103b2024c04b895904ce09047e988bb12c625ac02d83570f3210fa657ccaf0a8e2b8a668c1d9016a12c4073415da18a4cc417691628047008c0ae80e28fef334441e415d81320572396d23d226905760ae80232a0d05760ae93df25661cb239cc5c50b923e820aec72d0046091c9a7830103ae4c640ae472d919a008ca8782670e5a0cf41cb836b0ece50ea396c02327920d0a384c601010d1ace76e813920811a06bc185311609156e18091668047008c2ad864783b2021ca25937328f252c4137800f0c960994b93861d8e0a2f8a2adc0230962076413680872ca652c4123947911ba156ca8186468ab70794043860104d20d0c9a7820506121c241cb87390e5a19a43404023848e008c02c861f1ae90b661338efe82bb0ee44c94023aafe0cf40eb82470046594c9d180e104ee4d347d883b92efd008eabf93df01ba55fc19e81d7048e0e0ca2680230c0a0b640eb8093012e026412381e529c6187400c934d02ba16442ad94be8c3b03740f28963042603fc891861d0a562c1216cc26703ca07fc470945912d2258c3ba86b2804755fc0eb80dd067a0e0ca26809701320ea412384b1295a20f42e285c72032008c10980192d1e0572011c267042a09e43c880c305521fdc3fc87e90fae5a04b7a80232446224c16c51fb883245428c8d1fb082e4642470c77111c155fe95982470962617cb7e4ff19fe25a02aabd55720b955f674880351e554a269448b04aaf3193487b55778ed61dc43a350ed86aa5132110c22121d955be3ac86f2aadb02bc1e250f58be2518cb42502b8e0a1e243a34229ad025bd411a8229205643d29eac6170809443621284231db93ec60578fb09eaf137c7ab509b8aba5692769d67321363b4a4abd10d12ad4f1e18095f52bed33a667497dca047408c12650dd8e4a1cc49ea48cf919e499c8bb82d521b9319663293c6aad7079402c8028a9075e54b9f407d80fa111a8c1c67129053e9e7d39182aacb02eca5955638c9e1deaaabd065084e3ab2a0fd41f059e0ba4796555392225664424554b8ada566462243cf879e44d2a9ec46b09d154dea9b8f29083e3c72a9bc42d084248da9b3cf7d1dae0b5c79151c3a3862122691cd231ed62442769d673230e102c76952e78e52447221fc1f1087e091a388c25d0e21489e93a914105c630ba874cc3d230a317a2afd22721d24d9a222c55f0889311e623845d25cd3b46768842f229154d60438272852707c414993e52ccd154680196530aa11b063609001204a11ac80f46c18d824c04236933a8d8311c423792fa8bcf179c36054cd845a4562966c5eb0bce17948bb525f9e563b7c16b8f8aa3f73c5420c91fa9da7497c76952bba5764cb420c92cca4c74d0416b9262a65b5bbc7c452cda2a24c5416b9242a577105c2178f6524bf3c7c16b8f6ca34f45b499e82d724bd438e96295d123d53d9621790e29d33105c2178f650056) (ReplayFast.packedGroup 6 0x7640f3896b12ee51ac0a99023202a085c24f50b380460cfa83ed563048534a62618d28964b4efc5d8837b16493cb6384866c80cb0194796826b200653e2796d32b00cb09a42ff864b04d6038c801806526661c94398945707c2065c08d877b122a4b04b8840659e5a0934134826b2ca604bc2ff864b0cda09ac2ff864b03ce1b0c89080651fbf02cc8be4f2d8bfe192c0f380872f5e5eb41f0912128cd383e2fc973d0bf260041d3961329720a4430881b31c1d186e297852d0c36100a4b7d3cd129d1efe0e6837b0f7e25ba793d44b010d3c6e78a80cb2401107e75f841f1d693b0e21584291e293a1e74387870f02330a743cc7b0efe31fa70ec2ed2605384613b927304e5383e3c494f10b6538366528e0f2165329670685fd194a10647614e0d9c1a3b0a21dc45d00d65a1421d863f08ba48f42c090f49c1f10947614e0d885e436a6c1c279169d35de16480009a1f1204afc4ca5a16e3006309862c97c722fc0ed874896a3117498b4af58bf25e6c3169335249101460f68d0d2b92014402a817a944b06e40d9818e915b3eb457a429383e24f94c0a829290ef5cf46bb862c8f43573c85f479588d6479226dc4ef09b5195e33c865686bb2d4459589ee868f576caf0912e837f566c1a383a3074a44ec0da876d030a06fc3bc81c10eee0e842d8835d117e59a238fce1d010e3a1a37bc1ed04890d1e37b83a507420d1c37b83e71c2610945f88d0e8def0e941d083432c191b56af182648d5f50ac18b8097025d18ae01c9398822f053c357836281ef03dc08b43bf8f160efa2dfcf3f05ae3c6a2ddc02304990efe0eb83be86c353541b045b78b9e171490f911c8a670424b8e44bf89821644ab84497a9f622b211fc063039a1e1c313823f07690bc6a27837b06de2d0a13ed8870a2d095e208842b1e19085e49d861504310196335945702924fbc03293cd0236582ca0687050fca2f8a032c26f00ca32947d693a5092d019655f90e10cd618d410b806518025c2210bc83d07c2003c008960b281a1c14b868be280cb0f54673844c800f2194375959c80033cb492c91cb2ada4634892821700ca499c000924f000e1f544a3968524763f7ca2481e1282d001e000924f04fa449403292670be255b48c682170fd21f844278257248a0784ae08481247646ac01f86412c86094c7ef800700124eec178854b1bee16fc29084bf24ba155c93084ef2a79000613e806524ce55b48c685331fbe000422a923b289249942db87d50fc24b5479645b780ca499c00084552476116493091250be255b48c682172d4e61ac83e40018a663f7c13e912500ca499c2f8956d231a085c2db894703d648ec000944924ca5f2c9c696208b6f14cc7ef806524ce1f6444097cb2a6e4992299c06524ce4494ab6918d042e00dcb4287d50fba20c43d48faa84fb449403292670be255b48c6821704fa3f7c01a96850fba1f643d488810a66493c51289c68a6755b48c6827b23565704793924484fb55b48c6827b235609f492782671b0509f603292670b6e4994342956d231a182c13e91250be2085c0ee8e111c1a0f2c31f8533247616ec3ea87d90fae21cc44087952f96197c31584590dee1df436a926110ee61ac457907d05ce1c7a2ddd12524463cb2299c5f10a66251a2dbcf2d289248ec2db840f248916de892956d231a512491d89470fb222043ee882d007e09ec8d5827900ca499c2f895c1249e579422a96c1053e1e8c2db80df01ba1364707809925fa043483e45b7abb6099c9ef4065aada463403285b704f609ac8d545b7aada46342dd91250b6e48ec4a387d50fc2085c12b92450c62021c12145bb8b6e55fc91d45b7a89601967ef958329ae48ecc36956d231a3cb40259125042e41f409c87a300ca16dc46687a10fc216ec13491aaab070324796556daada3cb2abfc42324c955b6ab6842f24c955b6796956d08324912ab6cf2d2ada49662159258aadb1854a6b923b239654dc7ef8f2d224a078492789912c26499aab1c6152c2554dea6b94492475535e2128f2ca97f07c49c48efea867155c7d64ac1ad0a2b043eb85bd2c0146de320863f236d4ff69fe8f8908463d7a9fec425085e4c0a9dfc38106fa2c62956cce1003e50fa3e0c2a70f82250a32bc7010cad2ab6556832d06562ada94ecafd253a4ab2855c14921554e4e1418270828f1da40a353698bba150c2e551f1837647c2983c7330e4e60ec9fe52f78f0a1bca96fd6e329ad1cb6a19872ca5af061c13b528980be280a443c5f1110d32ce2d285a3196520a641483dca47b00dcae194d8a0eb41d437886ed22e945e61d0840726f1440e2d5851e86c30d848b34fa98b9217147d495f682ab4e94ab881548fa7440c3e99178a3f72c148c0d7430f311336b9284cc844308848c04ff9ad56255c20c842525ae11747fc45598ab2451a8e4c4b30b5d450628994e2876b0a8c19a83b4a1df12c4c4d4fd3830e523a7d8d381068924d606e89351ed5348e9ef8fd3010e101c0eb83a107720e3c9bc81b9037a02d47d883672386348a7d8c38f0742075c9bc93cd11e24efc05a80b307423ec41e28d4d30ba4aec88d94e29fa740a428894e2965b515c9b44407a1de3fac7e983a10082594c0eb812f2b7203849d18011001e540c13b8273078a3ec4a1a834507720e0c2e785d730ba1a045968407257543be7f583a10082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c8fc87430f491c7e2fc871f2c12381238fc5f90ef21db41d28707003e3934b0481548353384c1d183a7035235222fbc4511ad217dc6d48df305da366a2fbcdd705aa366a2c3cd7f1b3511466b881bf08a234e42c38df10bee384c23684571bda37943a189c28bef35c422885871be209a46e481bf1a72384c6cd85f7128a00e40f587dd0f5223cc0af960f1bae0e8c1d083970eee0b24043873f1af5161e7098d7108a2366c2fb8945037e34e401c81eb0fb2220408383a3074e0e8423785871b92391c6f2923d2b1e36ca2c3c5f7007207ac3ee882d078e11bc3ec88810f521f543f495e70b0e23ca228c4510aea06fc801960f1c260e941d383a114421f1c2368d51010e1c7a3e3c1bf0ee7400c1d083a7068d1c7e6868d2f1a79114622881bf2006583c7098d0d074a0e9c1d08a210f8e1dcc237888505ee1c7c16b8db70eee36fa442d60f1c161ddc70247c79a7a34cc16b8d5c8ee71144b0787730eee36dc73e82d71c091dde1d183a113f51dce7098451128a06fc1d183a7074231943b98189072e09cc3898e470eee36fc6d68db300d622143d48ad91a091dde27484d92cd11dce3b983a30ef21db43bb83a7074227146db815f247a09cc7238e5288a325140df8e131a1a0e8c1d3911b0f8e00e46c28db7128e17dc3ea87dd0fd220c43d48d8d1b3e39e45858dd11c8e394c2288fab1cc5367e1d183a104d21cfc6e8839702be23ca6c6c5fb1aa246c439f95b49b0b384c3e38945074a0e842368d8509d2367a6c2c4ef1c2535c67098d851b1a38246b88e7508da36ec4a28e8389de13a2704cdbb1d063634b0782d71c1136366dd8d8d1f6e3a0c6d482d51c113ede6dd82ed1b1936163328d548f8f3614332c1bf105d161e0e3846f271e590cad388f30cca161c3bf80150f8e55d27d2c78723693e7e04c96531fb13d467c1842f26753c86030806313ad3a861c88348994b120480c4c4788ba4e425a8c557144e4ab220fd52126725484216841e95b300b456c4a45a5d241a24d3c2bd2f0a3d4407e95b8934b1d44ab7490f8f7241946b48af48f7310bc75647a38bc2256c322874a8acf047c23885670f461c2c98747a3805e047c234856708e2078438593288acf047c017847108d21ee43d18567121e61ac987490f83c261ac99447b9a662078498a47a388d200bc176916303c245422b3d0c503c242d208fc11f1f6d0d5e8cd850307d2003c0088f20823f0d5c80b8465203e047c2b382ed1f3d159e1ab901708ca61ac80f4357805e07840f9d00708323a82017c56708aa117402b9001025600bc0f9986b1f3d07ce176811f8e16409a02bc56708aa113c02b92ef1c2604ac01785f1023e4c0c3d190af00760b9c16a82e1256248dc93f82670d4e46cc0f980df01ba3f941ab916683e71a9c0c596151c7a57dc1a58a4503e51e8e0c392db134d047e2b3845500ae00bc08f82ed215d047e2b38455089e015c977802f1c260ba41b392b080af159c227812b268e015c998802f295a144417690c480af04ac01785f100ae4d1cc35811f19491ace96d9344823f4d1c7c4813905c24a949be85c9020e4d1c7c4811f0186037c06e87a32c2e156c8d0411f8b92041c9a38e8300860b9cb0b92d30316585404e82c1058601bc2d5835681e301cc04e4057823e00bc2f8812b01e21ee49be94ad0b92136428190cd1d7e015c29093810d661a643ea884f2b2e12ec83c80eb0581015e9be85c51b1a015a3dcc12b01e23afc09580f12c351ace0188fa503d503c602180f08257159c22c802f089e4ca422a92fb08ba407c73a812b07ce4cf41b382e9134904ae2b3845908ba407c22a92fb025655ec99e412b8ace1164869811f85da00be017856708b245b2017c56708aa00bc8a44111836e06c40de96cd0606501415e402f8ace113c8b18edd0ace11747db8043005e03c628881bf030e4b6c08f402f8ace410422e8fb7268e243c2e285c922ea1acc20c91512de24d1c8ba94ad0a0645a434c80f109f236ec01780570a424e0425d88590f7204440af82c1057e5944095961480af010c3fb83ff00ae014c0bd8cd12b91243e22e937d1f6d159e2b3900f08e24c6c32c8c47121e14441f39669264244bc8ac490f8cb2159c8078c4708e24c6c85d91590e162d422b3cf71121e159c98b911f21764564a5685152642395c1b3912f85d24b0a88fd1592af62d4617693208acf447c24d856716a252b2888c50329592d46227911f08ca4c6c9a393210a2242ec17691588acf159c23491108acf2d4480b41bb8376159a892d2e3288910ee2f8843a9fa706fc7e943b5839a0ed2890c1c12af1131600884c4a1eb07948904967837e259a201c78908052bde1c38af6985f1b846174965842217440f285c512ca082a4b6c3a512d9436e1d2948a93fb0e3c4fe50bf842a530285bd1fd0499429e02094289b2b3654a2e4567835e159a522ca4522fd414610a9050936b4df4a1e4289abe20a224bbc1bf291d1d96912874c8e0717fc90f449f84ee011c13744038e065f9a1cec39d0efa1b643b24153808a142ca214065838a071c0e489d4808f192c023866d0e122904126826b01ca076407080b12492100cb93826927be429a023c64b03b209aca589003025e263c13280e12ca6039413480650cb2515c33589b5117e1c14a0683e1010e054c08d804682a73e8c1f080b127be) (ReplayFast.packedGroup 6 0x550c09282b11bf203123bcc081087e1de412c82f111b23f823bcc415087e19e6a1295170b3212cc4f542f7a9ba02042b78109082a10fc0a68679068e0bc412c82f72a2e4114353844c8cf30534a6e80810ade042420a843f06da0e2c628867904ce090c0fe8599259119e6a6e8109082a10fca12951718ea1664baa8c2c829b5374040856f021210540a682428adf2d7c9b189f0829b105421f81fd0b3207b4040888b259605347198eb129ba105410a80c91f260934819944909d24f3a0a6c4d90c9d020621f94f728ae1a249658081029a15bc3bc864f8d7e21da2b7c43f29ee1a24a6e810d0ef2053604693c528ae10fca7b8689082a05340fe856f071242b40f6836d1c66166404081d50966017ca1280bf1d6243b43de8ecc8adf10fc20a814d03fe02041ca819583aa1674a0e94e9292e06520a6c2430829020620a8243082a10fca7b8081029a07f40f6868928ae193c1b6818511b238cc365856e8c9f193c141811704e257fc89d464fa90a1b2c89d4599986637fc4df94408adf4084515414d8cfe193c33c945729ee0934520895322aa09c2040c08d082a10fc0fe81ff072a25fca0584d7022a4c24a5187710cfe193c0a6808112aa16642b796332b262d5489d48f3803e246a3bcc779195923861cb8a4104ed1de663b8a4c8d6f12bc2518a4a8d034be44c14415882a18d4b22935a882b0d2420a808d087e23cc9d181d7016624f41a2839515d2540ca7a80970126081c6618b5f12b200a4804952f1975105635b893d0c4a23cca818414840f075ca9f82070ed6598413383c0882b023421f88f32746075c98c83450d6e09e43c693df19a20d9c470863521ce617c3bb90e5060e1a0481786cb286a55ec038955909b2111c74b8779007a5b04413965f082923ce49e86b7128e275cbfc8945086223ca4a3c6b7068a0a944a397f91985251e574893d0e2614fc65a81330862076c5af9009115a26e465d494594ae0a9466146b786922a6449e97f908622ef435b8b1a927b18d45dd893d14aa0a94660493d977610fc0598cc101b60a8ca7a8c7d16c24c649d1897702123f0c3bb48f393e222b4804968f14a11ade456900913f510fe21f86b711e6294c97a8bb9127a330c9f693df19820cf41c190e8927b5fe421f48f3887e23cc49e97f9182924f647986b714260a945c4843f127a55445fa493da7da304c19e918517c923ce35b843f053e0a6450188f307060e445188a5727da0cf452a9185144523ce9ef843e8d6f23cc21f950310f21adc5b148798132270a35bc43f0d6e23cc9ef8b6107062d0c8c2887916751ade47986b7087e251449e838f215523ce4a388f31442289e2a38c129443251c47985471bd127eeb478bb6928f10fca818947305a55444e2c33d2159251e21f86b70a8e20bea818cc5305a554419e8c61187e5ff42c0968f19791ade4178947087e1adc4e1c38f093d251e21f882f01321ade5448b5916c2540c5b186b702361b2c0868e0c928b026449ec93d163520be41788ac91e72ba45578299153122b60af811b110a1b2c8108e0c910b057c084911915c521de3658e0c905f540c21f47d18a8e31f23e3c011056a480a3dcc4811bed1de6a668f708eef5bfc75f47738bfe07943538a330bc21c943988a5a8edb1ee4832471f89ea13dc7064665967a46145bf44978e7a1e92233c4670832102c7a04467a55210947a1434788ce427c24b909328923e547599035068e428433297cd20b51996332842b2131199624b90930fba1ea43ea8831068e428481a8037083242540f08fab212d17de3758e0c8b6f1fa43f08222892f109475943a3a6da1f5216eceb305ba119c84f85fd26fa127a1a3ceb305ba0e8c1a3909888cf10bc75943a388563aca1a3d44b0c023acc82d9035045a3e5406493df0746127c1378a032ae60d1c7079529049911463248cd121ee57e4b5a43a387463aca1d3c593144d0e8e16e8601289609bcab982dd289609bc3258601107a00447ca83e102920e9c84e846708b60e8c84c9097284643d43619157245e16dc16043a785ba0e96300859b07c10e8e16e944b1f2a116c84b82c511590b762129092836b04240da42c785b60b1c16e903086d30964147828b03fe1dc4a6f922b06d10e862c086f91036226ca014363871640aa17bc25906c606e424b41c180ae45ca0dfd02f0e9106d6195907e835314e467c408d9a1a07b4046959b0485019603296dd242d02361d381a907421e7c1d383a1035202341d181c1036a400c3e88295037e024c2e38265128a06a468683a72b16151c5f88b8f04f6413a0d4d5952b36376a046d4771c260e8c1d381a9011a114417b8d5508ae0e9472b458786ea28ba228c45105ee400c04681a91c260e8c0e083a704de09dc72385f91b8e21dc259445185ee11446808dc31a65114617b81a9011a384c1d183a71a82115c71083a59c8e09ba046c08d0ee60bde0418664811b0bdc0d48dc9074e0e8c7238de51c260e940df8d39007201ac228815f011a1ea43ee8e13128a161a228cddf07460e8417843a59bbe0e8c1d082f123e2020c41742f785ee093c0d48b31105d0bde12781a9037e09ba0d4c4510bee06a441780830ee506a62fb84511ae220bc04190031c26115c68683a5074e0e840d485f90eda1c7c51082f71a7e582470b476d8106021c0d4471f905e020c0d48e1308da)) (q (ReplayFast.packedGroup 6 0x1dd40f6812915ca0bbc06d86d907420bfc573812308e90bbe4428ae30d7e15ec179867915cd049e0da87d1024e05a604081b5082a10fc1b6815505e1049e19181cd010206d405b8e87087e0ec440c880f024e598412782590a8e2d8466294bd18c1049e191843f010202cc09281b5016e3a1c0e683b1103a2024c328415072a07b40ff88e505f204a45b082af196e22b418f8c61098a0964a4389630ee2594c1b540b7816e06d421f841501020684389816905ea0bc421f8a8916be2d345a181cd137e0494bcc82b1103a2064404880f05f20bf40f68759069e598205bc1b5087e105404081a105e2049c0fe96610fe2232c46c824f008e1dd405b8a8916be2d345a181cd2f322064407947d16ba5b64201859322b65b7a093c43f082a02040d08c2b024e2cea040c1b50ade020405bc71302d1020604082ef036a15bc20a843f03fa0fc4a6e888b021247b405b88e1072e58549d0834685df06d41a1426382d22d8a05bc43f02d21c4c13181b50102105405b834304b207f4ba49447048d02de0da8169087e1c4c12c8081037e0d3414580b705de5244139434d836a10fc20a96c701010bbe0da82ef036a383408494dc85df1c4c6ac86b92cb20a9c52a4263836a020421f8259082a092eb63828c82d310fc12582ef02d20e2c13194df013a02040218087170105a617781b502d2314451882a718bd0bbe1258169082a10fc0d08c610a8e2b22125c1b502d2105421f888b18c609649659661049607f4620424b887e09640da8c7f06360724a43966119863a1c576877103da5e64084881d10120be4157836b0282594c041979283430e2c0aa416984960684093c47d024e151c61f4127836a23641a58415087e07f40629181286e04243c2853f11da32d42ba82a70a9a293a062c415087e07f408481c5036a236410a839504f231f40628a3d055259843f887f9049e096c3ba87d706d20dd40a1834d1026205440187c905e60bbc0b486bb29b1031620a843f243631d42d381fd02120dd41a580c50246049c63c86e52e8911f60da8ad3036a0bec46c83750286105421f8395157a036c0fe8c171032203ca6e96610fe2093c12d8775069a0da615786ae834306d417a831f05f6068418d8dfe85f7072456941a1836a0c7c14382b106ea050c21f827906d20bec5698a550db258ec60b95810342069c410881903da1d6c37e884b101e46bc528834d1496093c3d3847d051a126c8c997e085f7050c1ba81b5063e0da4158843f04f2133441088191096203c1a6954706a2093c3d38759284a0bec0f6828d0516464c0dc8599054e246a2ccd6d9197513361ba81b5063e10fc2668c1701b513360da8ad286d30ac40da8807100a204440c83510ea20ec4569431f85620dd40a18415042a07140848125063e23bc1b4880706222044062875d06a10da6b1d82fd18fa1d4cbae431185620dd40a1880b100e1f24400881102d254441778c6b06990a1e1588375028610fc5698ae903920c6cbcc881d10322024407834d06a2093c3ac966103da0bea125c1b5198a31fc0e4834b072e0dd420a843f0f0a0cb41d8881d1012092c62081fd15da22b4084853f068e133465c424b86960bd4158969d215906d620a843f2e5e530c0da9503215a0a1c12585471989092ea818369115a42b41888c2b04963182188c82f230a0c421b4cb3b16c22d0c8c28b62850f21e40dac415087e5cbca6193df071e0e440da828714ae318c6628c4112262d8a143c415087e5cbc1438c3f167622b4188d0092d1e30ea143c24b18c2604c5b0424ba30a2d0c45690092d1e31720dad3df072210fc20a94c32e5e42b20aac0b3072a0da20a6d4b12026025c340409faa2e07f480987f081034fb4040814d147902060da815501020e2c965838900ca027c2cc836d082a0a9cbcc8a23103a228c7198a5503da1b6412582ba836b05345294081813e02040da409f811a10fc04f8775082a07f4a8b886f0622096414396f70aba3f9204fc415087e527c0aa836d29ba10fc2cc809f0ef2515c965887714a628f45118a31039a1ef4bcc48778ef2515c965809f0b3205541b694dd039621dc1538c2d18a2461463e491ba52e31d243bc43f18f630f462f95890f7b0ac440e88191012203c17c951b2e2d1de604f81b58b3205541b694dd0ade04240da8779054e30f462f812502860ac406288ef0eae5d723bccc2d18a2244c63e41b58ade01942cc815506da53745298a3d036a288c518927b2f31027e2cc815506da537421f825907125214a12828d00ca15bc04f81ed029a294c51e81b51446292c1cc97990b4e207441081ad1012051417c8a510cf30abc3874155829a055217bc1fd2a2e096c4bc41b5882a10fc092812714462b2c5274155a9ba28f41958a530f0e02042b7837b2eba06d440c97f1101e09bc20a843f049e09645188143069a0ac4a4f8a22829b02042b794dd05ee0cac1bd814d036a5fc47f0414d810215bc17b837b29ba0cac153810900ca105421f814d04b2317c121814303fa30f409282b1018a23bc3ab83b0829b02042b782f706f6537419582a7073204240328415087e5094a8b8ca3187a169c0528125018a317c1c58e87029a5d7408d8821035a051465d870f0b22055217bc081082a10fc17b97f10cf2020417b97f10ef20db4a6e856f0212105421f825918a2090c0fe8599185a) (q (ReplayFast.packedGroup 6 0x1fc6b36914c8d2b512c043907c8cfb417c1a344cf857a3e1415f448ba96e133a1cdc39b1022122c25945dd9c1a000427082d522d5168692387908b0f2fdc2c345339ff214ca2c3c5870832105c7ad45879dca4b72299c0810ad90f6e25f8400876b160cbc743718b0e27ba013cc030bba09e401342dd810e09da128d64d21cd08fe35a9420840f12fc9ca41a3804e306c2d0802799a2009a0aac2a3047d009e04f8027040e055424d93d082ab02ccb5a808329ea4f440aa82a303462a2c577862706f628fa0d1c787076a207c44881a3120205ce2ba854c82ab52b405994f502362bec5b796fb195a0cd4031837b1d623ad416e808707b6099c760828f04a230d475c409f816653d4013820727a23344960849b0106027c57d8b6f19d605cc656409f87521a54151815515fe2b8c32e809e82ab1e1c1da881f1122068c0aa819b199a162464e41a383362d920aac7871201009e013820717162f2c54e80b30f0e53d458f92c1176a020c0aa8bcf034316244804155a7a202cca7a92c10346020c0aa8b1f17961e1c54e853305ba0cacbc9838b02862e7a0aac37b163d027e545918315dd009e4d382070752009c1b6815529ee0dc404f81a10cfa07f489d467d81661fc414580472aed06861d4909b2dad027e04f8342829b23040404027934e53dc0138207134e046c04f814d0d960ea404f83430166076494e81a103fe0e4c3a989632581068605987f120260a2a04fc09f03fa1fc433e91ed14be008a0a6c0b307520d0c0a680470cd60a3cb9e824c829b02cc65781d90342232c1a1811b253a2fbc0a6828f04e209cc45894ad24b65ca41c9414d83b20974809814d00220f8c4d5826712124ec493449ab81ca6134b6549a7983616862a38ab0840f081c56a854718350c7e3bf9560840f26c405981d7004e03841038e2504ce0eea103c1d701660384049809729ee540c7b68345040e25644b1831f0b42538a4c9c0230c69263e1ba92ce8ef702ccc2f951f0fe2546412c877b132d261e38282f892b7085431a90e689ff17c4a3181ea89db0814101895b0865139627684ff20c2139470648fd91fa432c70643939d8a0e4c706898385aa00021c9c2d707250d460a1835092f30c0482644ff89da139c27f9206811b02345a84947811a42ca088c08d02211e8e04687a2928b02344d3493d811a5b9a2ddc08d0b7524d604694f89237023457a4917811a263a2acc08d0ab1244e046930691e7023449a4367811a0d9a011c08d004523be046899291db02349ea4361811a0d82323c08d0c8d10ce046843291cb023486e48e1811a408a465c08d28990d660468358915b02348e6488b811a3d4a43dc08d18a521de04690a68d5302343544365811a0d92437c08d28a120be046923e90230234a09480b811a31a2403c08d2351200604689f482f702340bd47d7811a49da3e8c08d24711ef60468fe48f4f02349fc477b811a4f0a3bcc08d19c11d5604691228ea70234b664751811a380a386c08d22b91936046864c8dfb02348a346d7811a398235dc08d1c011ace046870c8d5f02347b54679811a3532322c08d1f95185e0468e668b33023453b457b811a26ca2b7c08d269913360468916897f02344d544b5811a185a23ec08d28e511d60468644887f0234a1f4415811a53c21cdc08d18190e5604695c686d70234c0f4071811a01c21b4c08d30750d3e046972c869b0234adc431f811a54ba18dc08d2c790c4604691e281ff023407f42ff811a4de217ec08d26e90be6046877a838702340e14287885e4c32131c47509825c62087c10f0d7a38320dac2e31c1906b6046898f04c9068e04686b282d3042415883112d3902060da808120ed04a6007801f0d01020621f81b5010253dca2a854729b9049e00788f2818b17aca1640b7871202ae12c8270810304a40938169036a02dc743843f018a068c1cd8287038a050c0408c2d188230fca0d8c390df602ac2d286d7104220640d69587101e54ea040c129036a020405b8169024e03140d18287038a3a1c20a843f243607f43f8866f04c6203c408881905f231f41d88319013d0be61cd82ef18fe31d463c86fb0b4e1b5c43d42ef8672305a131c081087e10540fe9661049e068c0da80b702d2049c09480c5050e52f413142879d0e105421f8b5f169a2d8c59d8b6116b6073490d8339182e169436b8b57299620620d1c0c50252020420a843f034607f4b30825918c214fc62d41a3818a04a40938c3f0a7e30e2062c129024e02dc04081b5082a10fc17c80c503460964b3081fd167630fc4569009097e30ea0d1c287082a10fc5a18c5118c230acb5b81fd0f322074157880302122d9a062c2f9036a04a4143812702d2020405b8e87082a10fc0628b4d039a0ec459d881903fa1e6440781a32cc1031617c81b502520a1c093816901020bbc06242f9816e098a062c129024e06d40628c2c85df050c20a843f2d6e208440c87c9101e1d54a5e824f284a5164b3087750ed619f40fe8c37130e30ec25a9734850f105421f8319159636c2094c127010206d405b8e87082a10fc5448ae915a62af45768399243607f4570966101b6169c338824f04b22b2437d94bd101e204440c887b2d6e1b5c18c8acb15c9049e0b48081036a02dc743843f024e2a245698aed05f60c6cbae8287103a2084564880310121f2412c94872cc2) (ReplayFast.packedGroup 6 0x26142dc84c103c2391420c8d2089830e8c4f8802b0012169438a8471137221ac44182ed1c5a36647d68403098120ce1ab8503282239642178d1a8dc3214433083a313e200243708e5130f2214c43489b91caa61ac2dc46e190a219841d189f10012078441986e110da078442d885890db50443f18e6f1442347a42dd4af0ed2322242cc02b08060e8c4f8808300124afc2d284b110b2216c5278a730cba29ba42dc763033e06ac3ab85a510b632e46548cb50e2a164409f8e6d1b72574cb42485b810a2dec32e8b7690b316540ea93432c611b862d385a30b4a1b846598ccf096233bc536865d010a33cca2b8b748dc33eb40f085a70b461b8457885a303c2216c04184b110b261ac29681b715f22b9c4ef88dd010a2a3242cc7630b46067c0d587571cda36e4c3c8b0913be216409f93f490b711c457346e18dc2373c42d8e2d10da26e2370d87910b21f7c296852b03621da437085b130d6243c6b18d7d05c65a145158d73042a59bc6b2490f85da36ac20c8d0690b739b4c358d870272347a419c8330f2e21acc3c89b9121e39b4176986b1b0d130665884c1197121460048da713e20e8c3308e31106a214471a84711c6e020ca19802b04e52146c3c885910a21f7c42d9685042a267437586351c7126762d2854900c63452330c3a3001227c422e88350b4e1e4c41d879730f220c443f883f0fbe1eac22e863f0bda1d8c0cf81ab0eae26744fd89c72d0a04fc33049fb9b6a140ca088dbd085e341a4cec45d0b4e1e4c41d886b30ea1e5cc3c8e6d1b72169c3c9883f0f56117401b82ed2b7a362c0a9c15f02a50e8e00484d913ea0e8c27a94b52fb238da1d1c4d913e200244ce84f5074661ac4fd8e311ada175ca17963e93f7169c2f68da48747136427a84f90b4e35e4a0883571ac6620c6c098850746488a4cec9fb09ea2672518c46f27e527ee26c986b09f227ea517c0811bd528ae2d385a52d85288e22e846f1c61288620d8e4293f71f8c6c349f589e200222c5c06b0b4e168c22d986f0b1527c60158d27005627c471d802b085e3a042fe800907ca37041768d928a17142cc4c49f1805627be2128d26937311c4c3a49399bfa378a487cdaf1b720d5c6da48758b4e168c2d28c9f1942130464e48358102378a3d2c0811271192e49289330be613d40b3458b8b46116cc3944439056058cc4443f7810235aa027c5a31a36348422d988a805700242c5804f088600ac32481e126e6003c7dd8e4d002651e430085a508a227c42c895b529c60b148cb97c68057013c00483f730da00ac698860785da34d2015c04f001261b401585b99b020bb46d7402b809e00242c5947926e6020422d85b90056347c2818d208b73020422d986d28f213642dc86070a06362c1768db88c0f361c1768db48b7301ac2d385a330f2216442987df107261fc21e85b90c0e358c11694d88c0f0bac1768da304d23662221c60107ca0fe64a082ed124d013e2c583f7009e181c4978081123626fa0b3c457086e20dc754404f87f2059c043804f0846386a027c3f9009e162c040845708da059c48780090c0e39dc72c8dbd0c921e943ea884f30f239bc2ab84430902102c724460788460fe604388750011059e2c585f9009e021c00483f92f3618b43098611010219b448d8abf28ae34240b3846d081639120b3ce151c6e387c37683ab02ce2d4a1fcc58b009e021c00486490c960fe470a8e311b9661fc41f87df0f4a369a1fcc58b01021924027845708163394720404f937233941fb89b91a8635142fc85a70b4a18d431682150c0e185469b804f07f227bc41a49f1a27252ba4f7c7df1afe34d24dcc3f71372350a4f5c42f1a29270e2118e76937f2494496846d126526e62118d569367108c72c490f810e243a4d8ce1f05d2369a4cec4df1c69243e00484f510eb38541718da68f4b17d411594d88b170fdc2c580088c1b1834495458b9a7636742c588751bde11b43d2458b8b1637bc43ac90f05c6021c6ee458b8b161e966f1860107ca0bb46b5458b8b4621d427d8827105613a4427886b05c60b5cc3c858b1bba37646f587130f4a0414873491d8c9243dcb5a490f9d8e0bb448743f7801209b44ce826d04d606941fb944b010e44b4a25808704da12cc9ef94250f3e1a5e83e824c87ef24744d885bb01020264136826b0106169c2d1819f0eae12c4a2580872c8a2f0458e83f7058a2e7434b8bc6936309b42d385a32892021c1dd8cd11362320466b82a30d2a2f024d8c26d058a1a54671499d9b3a0ba46f0491d801209b449382e911ed00260048e89133a357c1358dd51b8a24740048e89133a357c6fa944b1c7e34b4116840f1afe392c3ea8d0f106261fc72f499d9362397c69689b31c7e267469680091d122474a4c8481002e4e542138e84936726c472f891d03c2392c20c8d2c9363002474489b91c7e61b4a3c8e0d09b237144d8845b1cfe610c739987105ce214c715883904d226ca4dcc457136126cec3f8dd4801300246e2499d881e392a004c0091c7e1094696443588aa10d225cc22d03d5002669680310be226cc6af94491d0a08d44ce891d28923a142d385a30b4a20c4427841b1c96078472f94ad0c7e10d421e84d908b2002473f84b90a0639ca4d9cd2d1366106472549b39a5a24740f08e5f132237d24d8c0811be926ae90e87bc91633cf479b84691d25)))) (q (q (ReplayFast.packedGroup 6 0x2402789410a9e04aa0b3c50d0d4a26b2095c00307ae26fc3d2404f8056000c01c85a30256248c237804f125a13f42218d9682a71034001404f800613dc004804f123e141401580030256248c23785ef0b46059c4908557195504ae004804f123e1a9409585052b4104ae015800307ae168c4df892d09fa058c278858c809f00ac001800909d661c43cb882b078e248c2ff804f0e7a1e9422b95b51241013e00184eb30e2214c43483d70056168c4df9873125900b66dc858b1b5d000e00183a3005a00249f383e70c0604ac015800307c2143c26c89c1009e054c9c0831b085e348468183271a210c6e73b8d8f064e386a027c02d00124f9c1f38603025600ac00183e10a1e13644e085a30b4a50e40c796270ed214bc0278cf11602386a095c02b005a000c0048603107a003c1f0850f09b227041f3831b28ae50e40c79627278a1da4297902f286a013c659844902563a0218dc3a300124f9c30183e10a1e13644e083e71922054e2d2804f1a4a39dc6c784190fda39243dc8e58809f10bc20b8d031a321ee40274003805a4dac00780090c060f8428789c10006054c3168c8d0c2a1124ab8924104e5054e49a87fe80070024016802b0636054c6f380031cba1cfc131cc8d2e4d000e00483e71b021c2c72a816308e2346c06480030f521f74be68dae82a700241f381531ad61c2c1318d8a82a700242d3870b02a61364284858b1cda61c442988390f2661fc73d82691ba50c6e004802d0c060f9c015870b07c2136418d84c10b16116c1fb44c19b02388c1738dae863736e46c582e71c4d00b600489eb1c7217ec0168e37126600ac18d883508e2130471d431b805600b46f18e371c62098e22d808080d71d9c131402d805600242d385a3005a38ec2ff873d063638c403586a319ce021c31c8e15087a20ec42e84971c721bc436780090b4a13642898549027635e218dc009027f1cf42ff95b4805b00ac09f8d15005a10bc71c402d926600b47188445096e16ac2d4841906361334717402d8b4e00b449c413f805604fc49984811c5e179e20c8d14827f38c45118da70b4e1e4c418887f107e1f7c3d58763033e06ac3ab85f12d0a271c09f9390888332ac2a18ae6831f16540a881d5031d0fa622083e88b7311c404044c18c9256d467387250e7e1cc40a4831b20e2238c0ac84830b3100ae004802b1a6213041f38d4286cf192449a8a40805716e41b384d90012169c28785091aa6353cc388853107200ac6a590c31ab633fc2178d5707f324d488e9612805700ac49243678b72054e4cf8008805707846a2841919fd00260a98367005634c430380088057054c01583671ab617b4004860d1a9e1a641fc84d90a2261e46a9884f0e2a22642f395cb1aad0fe6bec85ec86cf0d9c2f6944900120fe42178d8f05da36f21fcc00906ce340c1768d0686cf0fe42f6944900121b846de82e906ce38a2370c5ed28921b8421780090d3217b40158d251a4e137c3759879109e2264c3593fb1a411b862f6898507f217b4a24802b0012347c7388e6f0836390c0f0986b2fb2394473684d9106518364c285ed801217b430686e13119183630686e1884a20a2306c009005638ec2f68e37106638c40a98d430c1a1b84430818513611b8600486e11af120a64148d14906711644334829801213d42f68d210056349c0048829007e341a306c5ed0c1a345401588328c1b18341fc8153084a350c6bc80df01ba0104a7a82fe905317cc414483788d60202419cd0b106e0202414c46b105261d2306c1070bda0fe42d38b730a3e20cc30648379a4211ac69348338962151c665460d8b4e12c457745ed8bda18344198d791fa60fe2419c60d00121b861768da68cc310942058d251a3212043098445099918361fc860d084a346c2118d2508163464325c481193211142d584be8c1b10940158d2708aa020468545ed82a616e62608d42886b10d441b96c08983109467f43f98982054c49280090b7224cc1fc94ac8b73109449844c1801200ac491892d13ea1304499846b30ea13c6435882b0c32249a260c153124a4df42fe83a3925e10bc498415387460024015892302a624b449384c1123e13c44dc886b11060ba471682d711ee24a44dd892a82a70e8c004802b1246249c0a980830c962484260891f05da250416b85070c19054e260891f06ae248449385a70f2620fc3d5845d0982247c01b82ed2b7a054c4a044c1898224cc2dc892d0bda0fe628883f88bdb16e4496892705da0ba44a0966911ed16e62389568898300e451843a3801227c4260803908de4fcc1d18a2e87bb169c2d18ca10816120472143a38746130400489f108de16e41ee86610bda059c2128d1a8cc3168c2ab887519561204283840b1af90f7601c85ed08de0f74415886b1372209c3f48db905d20b5c7138e07272e26ec1a595a71ba516e600489f10746130401c85ed08de0f74415886b13720bb46dc800913e20e8c26085b90e2e00e42f6846f07ba20ac43589b902ce19840408de68cc3168c2ab8cbb084602040d287630eba168c3ab8693111a226ca018cbc8b7300e42f6846f07ba0bb4415886b1372168c2dc8db90aae32ac2cd8cbe8b7317b417681671b5d130637088510cc20e8c4f88009106626142608d631b1626e4435888305d238b416b83471ace26ec6b744c18012198442886e11066) (ReplayFast.packedGroup 6 0x148425d80eb009915ce0938c868ac7158c846456b86f641fa2b2c4252101158e2ad845d08de11a48429081210e078420b90828ab7020482c455793221064842908303c20204234908685a70ba4169454f8a9e06d4a0c454f9d9a58b47534549a0160202295d44925891426940877689ef334c04044f392a2292219cd7d315750cde19b8aa706722ec2278c0631e2913ae544854716c108fe369868f0de6196411f44d3a3e621548f444c192ca439a25bc953011d0bf6bd581d90962183c3b597b30982026425b82fd30be134ca41877b0b61134e0118242896f1a549e542fd8982024c04b80dd2f660764258860f0eea13ac69586350aba5e5caa7824304f207fc26982fd096d13aebd9899289a7076426981a30eaa4b92269c4d90ea24052260c1d9096252c4bcb44b792c652c4bd14497aaf6161a241d3ab09e64172222c445084a108c7c34445a60210bc7ae4443a21a3b420f9cd4703e511062178e8e886f2aec93a4435885e255a209c41315d614ec572440d9fda32ba205c27704e60e240c48e470299100672784252d5d07ee0fd985082631ee464c8481001a006409884450b561f5a1fbcb4f10910f769bb8270878f00c464743598e0e0d641ca41b585c206d21cecabb207d0dd6b65808086e311bc2744367808255041099635139200a21b2cfe9010238621b0c5f32e050c9e59597ec864b0db418681e92abe0a941518370861b02ac3cf41e983d22c641ba8b9a83d30dec58b40b182d64f6405885fb02234d3ca3340b183b205ac35381e9064e02c439e87310e4a011c186836502220c1445683250b661abc24f4325860207a408092b72ca502c60b586a701621ef490583031f92070a058c6a7064e05ac9ec81e901620c944b1827106864d3c1a482b5191a091a193cfdf0166156a192c16b093d0c6e9c592bc861b07a433d80b506c10ad600f82b504c90696182830d048505ae0b5838b2b5905ae18d816b0d8a2c120b5c1a50d4e1b341c590fb02d50c6e9c0838b272d09d69f082c2835f116c2388f7283572a441968a86834b1a9c1c582c300222992001c0030739067e00187ce832f000c3ce4167800622f20b1c7350e520be20b0c161214a44220b0c03f007641720acc08f0865054e4a79202825750944aa40c185061b5203cc0790ade091a03cd6d72fe6070c03c80c082431e441808a34809f6014126402d8c361002015c361119900262fd83690bc1000e01580030012013c69240038846000a015c02d1a3200262128003805a000c004802b2af638ba015c02b1a2a00ac2178e39009f00242fd8c00809b2d3cb1a956a807300c447d402d8816179c015c0090c064df4001c02d009e00ac2d5800308461982015c04d000600ac2128d02805700ac001812b08de013c01c84b1024100e601c804d00060f5c2d38c9d10ea1462090c02b000604ac2378039005a013c25984810242054c65741218056000c095846f29c641dc040804d0b4a32cc65a818f02422d6a0a9d4e320ee02040d285a303561d5caa0806b15ce30ec52883230ae504ae001812b064e270c004802d0c9209d4a1c8039000600ac2d185a508da058c5ac8b5d00d62d6a095c02d000600241b389ee807301340958002805b01340018039005a04ae27b84ef1b1500b6015803902ce04ac21b8831104e01340018619005a358a095c03902ce0134001802b0b4639546c0815902c61634435882b0c3236ba01cc1530b2616442ba804d000600ac09584570102108c01c84f71ad500e6015800308ae020401c80090d6a1d8c3ae843519621a34656412b82a6164c2c88003025600220a9c02b0006054c0278003034a1d8c2d385a3033e06ac3ab8081194212c465d8a5108461094a044159809a000c27b8d8082a711bc22b80091cba125c4d94121805606943b1816302c239140a985c2809b013400180090b460484289850d29c6059c83b808102b22b9c6598cbb270206bc1918c3a82b31694a30856b00d61d9c0ac8cb482cf000c015845708da3952090c04d000600ac004812108ae11bc2368e5d1caa1cf4095c4230d8e3962090c1210d3a013408d87c324d504862d18440809b04840268009220250e408d4121809a0484095804f001214340cb8166835f06943b1819f0846174a0cbc5a70b46065c2408ca100d732243b4806a832f14aca32852c82cf000c0d287630b4a538c0408cb5196631e4ab881590ece58c465b8cc905e21ff20acd4e30b4a31e404081a50ec650e466482f10846170a090c04d0012059c2868009009e192413a85ff00060f5c2d185a52f5a021c39f872502b20dac0a4848309021c0c36b812119e249d49f18324824304840d788be82cf0024027864904ea17fc02681970d4a134cac681670ac615940a486d709065e1cbfd800f28ae329a13ac5ff0e6219b20cbc04f0012013413a8483032d09d632485ff02b219b20cbc649001217fcbd6813f8f121c940cb82f8809b013c00485130e4201342418481063604fc13a431b8056000c237804f0b52002465784dd07ba390c2c98153100239ba13ac009009e013424185a906d2144cad28326809b002428983c706364ddc02686a12b42446c13a43c7809e0e8e22284b70b5616a425f8678864f000c2118e808637000c2d385a5198e0f6464f412b800600ac237846d1cf5013e0158003009e248c23787a4809f)) (q (ReplayFast.packedGroup 6 0x13c60408fc309e22ee2324c3451642256c29e985f2a822dda322c5890c8a151c6374645821207141a286fb002a1f2445c940317b6256c29e985f060e0c24aaa40a9aa06075c3228b112aa22c3c3058ac30d720cf45518cd112b6150429d985f060e463c58180a90bd11916a818645067a182c9ef878d086255441b690ad0c9a188c5488649162519361b683190c9a2c4c5688ac70cf2204c40486608cf32b1c36c878306da0c645868679100a227c29d86f3160e3224bd4467995a22b1c330d58103da091a326c639152219265628acf0b120ac45c98a388c7319743bf86b90c92229c34587590c71192635c875f0eb6601c15d4645aa06075c9ef878d2aa233441b6807d154e2a9454d84bb152a1dfc35c86230ce21a2c37d8639a7b61c7203ec3450c6a189c87383070612617c23a95590c7200bc890864d00fa070a31cc081232111d623a8f2c8c3b050caa2460b8aba264ca2386b327b10d3e3c693df03ae0cf40118247069e4b9c32245f185aa3ab22f0c55d288d14a6551854717b5142e04091e089d3020420a44b58be22b0223ec3472fee0b84165911688af05ac42b4415a8de3c4421792010bfa106460091f6877f1a3c3da80d484d709ac3a183bf02921cf4334866b1236115c20a90e115765bdc047822488af1b7c55d43a5823654c4026426b8e6e1cac13585f906d509ae13583a5227d09ae13583a524e909ae39587430e7a1cdc25a89810b3609ac2d594570e6e1cac20a886f090e1dec259426b8dba2c120c1ca470a8e172a0bdc5e12c2504d60bd8afb053a2b52081c60d00224dac09a8019308208540818183009a0bb4941929909d22e1c77f81df2522115c22a8fef04d64a9a0c1ca3502060064c2082150c2a084c008936b04f201340c18ecd1e623c8cb5384e90fb212a43fd84ab0559060e24d900c82f7068ca6441038c2a18b4305860d0a52006430a8213009a01542fc85fd2a4a2ce408184d900324fb4285817b0316060c05f847c8c17183429484d900321854109804d300217e42fe952504e60a0c07f93ed03aa142a294c0193082185410985290bf602cc30e860b11bd187635289688c17136400898228a53006430a82132582076405980ff28923b8a285c61909f2476a17bc273046f0204b658fe72b8240fa0dbce93084a3f8a09acecd084a44a207ac5fd0c59015631a80550cce06f40d881b70c2a03d41858753274a0b0415e88e1026a1aac12c94252e6903d630686350cce18541c980f50b7e08dc20c912b304a617c5a7867f0c3908de33386350b7e185417b8393046e1064943423781ea6094c2f8b4f0cfe10943408045046d0bde33386350b7e0e4c16b84192432109411b85fd0a160114305852905ee2d3a305c6670c6a182c2df81b1036e238431c979b12a518e61c980f50c3b1a04022928a8b7f16fc766460b8cce18341c980f50c1518664f99531054e2a3a306c61514bd182e1c9939d1fed181e2fd94268be7515c36545ef82ee05fc0e1405780ae43622f6c03f294d00f601e803b2cd516de2db87d4815314b42988505015101ae2c8806a8bcf3c849448a988bc35f9431a45a78f0a1e0467e45a1961e017c53d42638b4e17f4a2482630bc218b42e785d10c1e60e4a5c86c9132620f400791eb078a0f941a187990b41178613185fd28921784316860f0c22058c13b45e184c617f441e800f2892178431698390b9e52e470845e184c617f4b3283e08b6717f460045a78bfa6072131c5a704c503ae17681b501d5169e2fe883d002615744b983e107f2003ca24800b0c2a1844a5c8d090c3a582a016c48900591276254849d19ba151c579447d83864e4c23e45a5805e4cea015c02b089903167798f8b22ee4d0490991bd234600c4062427b85d6410a062c04b04f603122d1c2e705d2383216cc30105b1163676c842d22d1162e1718d768af709b4b2943f38d520fca253c7890e7a16b204ec043013a512c03944a1a6a2129c57984a113c115962fe97ab28ea18b22b1c1f10485156e8e9801a8aaf020478345218f4e084225dcaa72aba2a8a236d541270215ec7d1862f11aa43aa229cf9b215211bc86343cd8d0a00ba075cf3f2266113402683cd254210bc95280eb28923fbc4c1939713764e941a591ad08324a1c0f091d3252211e422d88b2879b0f34952842f1e7d0f36a08850301d73cfc07592a70c6a090c20c844d250e09a4a8f8b4e81d73cfca248fef2266476c4c8841925220784943404d879a114c840804d0e163832026c46d211e40cc82c845321023ac402694490aae3e4a026c46d211e0f34075908708a6420484685631f264444026446d879a246c758842f2119114e2128eb082cf1fd40b343cd879a3e4c845903320b212ec846822f08a642042368e8288a70f347c9905909764234845808108b6114c84244bba0b20f347c9908b0976423c29093730102003c22d90850c921ffc224951d2c2514862b28eb0897741641e68f930b72422a229ceb101d6421c0f0841b21050f361e69081211603ac84384bb1d6241640408453210a343c20790828977422c1e69081211e11ac2ad43cda1160f34842944b211e11642ad43cd81d6421c0f090832892105c84640eb88563ac2026c6b5211e3ac4706841b210640ccc33903303ba0784842863f295a13648448699079a010c2f2884f10e6182c823967103e2) (q (ReplayFast.packedGroup 6 0xd3e39f95fc817b26f40df8081082a1804501834f07c24dfc67187ff017a439a0dfc9bd01021054300834f07c24f249bf87ff0aca06fc126436589020e8a18fc32b065a2c4a183c65d063d09a626d920509ba47ba12ecf571ebd06760e781cb15b504c6244858680b72a441958b5280270bdc0ce8c8d002601040988079008a0044007800d048215749b8946f2a9615b43cc93950912546402d41319fd6004e00982f7048601041348011001e4b1415e937103fa0972009c2f7049a090c30a804104d201e4022801327da0c1c0fe83650b9a194c23181310ad90d96022807917f24fda183c2f7049a0034121861504264e2403c80452a950bde31a819c84d305ec0cec04500f23112099c7d305ae086a072c9bb0a2d02ee2aa858b205a444a05ac1bd1cd102c61488307038501e609980bb008a010404382dd2a6a01e4058903b016a46bc07286350d66008c2bd40e5a93a02ea05ac133017602c40ce80b4816302ec0228041010e04cc05a8011001e003413480b101ca51ecb26858681cb02ec05a800f008204cc022808700f2004413480b101ca090408d812f0b0e4e040ef8507029904be0f8858681631e64923812f069202c41234269a6e209762eb91ea826702ec05a80450082003c19e8407010e18d44c58133078a48b45c894350d724ff2099c0bb0082011416e83b70772021c05a840701ca004400784b30c8e02fc8d78307038627f42b485610299039602280bb010e010405d80b5008a003c006827708be06249e4827304ee0394962825902662444aa982410f3104ce317955281cb09a422f839704ca13dc397873b0c8d02ee9f680e5008202ec071825d008a1e7c0998409227e3014a8f82e304b243ec247413384ba0104008838d26e2437c2fc8259284e257a072c0bb016a011400693892aa502ee05d825d016a011402090e101ca474c240837481cb011481f40bb84ba02d40228041001e003487086350176171403c8081023649d467b9499080a4d7488396188177011412e863521c202d40208079023649d48e980bb026658641fd8d2929b502ee05d80e50f3d09a632a854884bb093412186152c26010405a800f008a090c0fe93ed04e6093430a8a5f191a38448f5938903e20974a078a150d722e1c2c587f084bb334404093771ff102d6020800d016a097412193ed049a185410983652c2601e481d425d808a021c1a184310236450400893df07060af4022804104e6538c2c88fad010229644ab83d1084a0b5c3d740b5816a0d149f640b5867e0c7402280b500820bda05ac045001a02d4c2081779732161a05ac0b50f3e01140bb951f051a25742c34177816a1e7c0228087043201e412c826903d2119c31897b6816b0cfc18e804500820bdc03c8045207e046c02080e3001a35d40ec85c50b9e22fc3364079808a0104009800f001a135c12e80790c3a594ca7b81d10816021c47080270a860a5203cc041008a09740bb80790169097672d868882ef21e432240798026003c00684d7008a01040088649067a0b74a9a80872cd20e240bb817f0816053422f807903fa486c12e844b2a9a4e0c18b938720d919260228041049a090c30a81fd2c26102a322c0b5008a0104a7b8645081502d6a2b8013001e003426b80450082192424f812f2ca653dc49e81d10712102c04391d3016a489c3e885f913d902d60098011001a358471e80b527091926009800f001a135c9b4461d8026003c00684d726d2515c02096d50c3a09dc995826e8c3b003c022804103121924205814d190e5b5402080450c92102c139817f02ee1872324c0450c8b021c34b461d8506070c55d80548c171e7c12682430c2a084a1b2d457023609341218615042a011402084d91576584c2cd83648af712cc27b40b18482008c52f8343223a02c4ab345718ede3bec417831289e3462c85884f92609129603e834888bf117c040434f8d6e328c2528a5282d3021c13540e192ce0382092ca930cea2a6a08cc76b29e502d62e885c9041e4152054c49b01ce02d4522407da8e219240b480a910f2540c0eb8319023204949ef878d2aa233441b6807d08a218e41a78b2288a3188c46d834f974607140848644824b04643058169015221e4a8181d70f1a33442758fc3010201f40848d2320c90466305864902d221e40eb8319067a4f7c3c69551069e0db427881190c4618e4040924c823302a40b4864910f24f7c19e878d03ae5544278836d063204945b08b3f16921974158854316e204645b580e5096209b492b41198df61dfc338880d16f232245be954702322052092c0a902d21924305887927be0d3c19e878d03ae5544278836d0efe0c640e28109024a25f4630865d0b12150c6338b2927be540c2c890d50e121144924857b0ae1049608481c50df6191461f861d0f760492322c77f0cba2462092c109038a049415886452d4519269ef80a910f2540c324854717050d3e0eb840722f203dc059834e8c9302a41c195030c92151c639464981520ee4a8185470a865b3ca718ced19be33142ba8591131e217c67d4645885e41e2278c9450166232a0b4c0a902d2540c2a38cfc82d321e4c189551015213c410a833d0c8a05a42c4854718965ff463740158df61f2c00a46458cca2d1a0b4c3191982317c0e280c302d230f2278c60b0c921914278464999a21922322ccd10c89) (ReplayFast.packedGroup 6 0x41c0a1979281ab2f6c5d78091053a2e3c52381d929624b8c0c78b2321c20d2408389770ad502465d78bdb0f0e0244a2b8b23039205bc1d988210f922eec06a8197179a15d42c98bd7033205b20cbc16f0122515c591823f01aa2f342c283d9255e51e44cf874c82df0244a2b8b2306f62eba048cbaf17be0df45d78aa5039a2f7c0d08bdb0122065c15d4091975e02cc55281cd17b61e1c1d9881f1122206c44d8bdf047e068449f8bbb0cba160c4c4970f0d1e2f345eb866f0ce205bca858761178a2824048887721dd08fe11f826917990bce32e858305774d94b8742698a862a9211fc36d047e2eec06acbaf17b6515c591945f10421ecc55281a111d2282483380d4847f0db40d08baf17b61e1c5ef80b3154a07341d9881f112208fc5dd865d2e1e1a3c338816f178a12c4504423fa78a02ca0d0c23f17b506660858aa4831f2f6c5d78a47053a53dc5c740b397be2ebc591878117b6063c55280b303320a745c792c10102020c0d04199833208fe2548bba8333531c40f88910d1e065e32e8bba831f2f6c5d78a0908722eea059cb23175e2f7c0c78a0917b63f0c254837f0cba52245c780b30b121e04b5a80831201063e5ed84391f8505be31180c30262291c64b81210396017ca2b92ff0a8614f42118ce917a616740358bd71f8619742be8f8324423d641b68601136904c69ef80cf27d904861348aa2819f0edc1dc8121071e041c9eb80ce820f2a940848b22819f0484083838f026206641c8838306da01f418c818f032e27345538a81152a0324067872302dd065e084906a824301f415d8121047e065a083c3b707720db431a8319020e40a49e488bf274e126c0cc8eeb026215445528639154d04c60cc88db021209a2090d4e327920e3c1c88383068a01f41db83b90c6a40a42c884b3024204c4c17880b232104c603e863507720edc1c18391071e4f24a718131068a0aec81484190b2242d4090982f101504c603c84b330d604c417f42bb831e14a411fc26907060e441c7823f25fd09a63118aa4847f11447e141e391e2004c4b741979546017c503418f868a0edc1dc93c9031e2c1423694e2831f126c31a83451e2a0edc03e8319071e0e441c1836d29c6164404084b3024248b45c8982f0d7218e47c49689223a21ec873412187720e441c194b3235e5594a1286470c3e59bc261871080072ba40908aed032e2b4c00189d7095e073c0c78aaf06fa0bec0f1418f831e000c0408ae913ae12bc20a84b3032e2b4c0908aed2436544ca128abd1592093c1b985db1032203c1589716831f000c04082f315d1000e668819715a604845768ae901022b8433884a3000613ac1bf831680070484576800315c6065c56986bf06fa026404081d9047e3e7c8cf818f0aea4dec46c85c0847f5f64009959104d2062487c4197a7da01f43c6800315c62ba40908aed0efe1b6c9ef84eb070660fc1bb8ac8800708fc46c800313ae2ba411f8ad31286207c448881d1146065c0908aed01022bac3118c070ebe0aea11fd3ed00062ba404093df070608fc179ca990bce189c31a8f14847f04844e2400380060824569400395d20bcc2588ae10ce2065c04083a9047e2bac29d8c0715ca225c4488823075e0c648798bf91596000a18bc5c305f7188c57542f3832e13a211fc12106fa2bb20cbcae9093612bc4eb820915a6065c9e284ea84131e3403e9662832f126c57484af13ae2bac0ec812115da0204a63837f07422b9c2c885ae82435fe4574812121e60d24a2b812315322bac312863511d20f42091c4eb02360d62090d7f911b22bac090812313ae08545748081095e15040df8e1882475fe4a2b8789165e2bac27582fb15a62ba4040841509622b84338862311b2174a090d7f915a62ba4040831928ae13ac7d2881f11220fec57581212a0e12c45708671180d0486bfc834313ae2bacbfc8ad315d20c64040945709d63e9440c87f3103a200c1bd8121047e2b8c44286bd0a6e0bcc57282af280e1e64a918aae8243515c27597f915a60dec4eb819715d20c640408fa510322424573815b15c6166c09086c30d8a048a0cbc0bd010d048e40797f928ae13ac17d878915a60e6448294e712121d2ca7287a315ce2b24102814528fa4ea412782af04120c5c55781230146065a11fc1212ff2166ca2b84eb15a62bac1fd8ae9063202047d2881f11222074451878706a2058c311823e86a32ba4040866f180d0486a2b84eb2ff22b4c2cd837b06862ba418c80811f4a206440787890e92508420187450e9a0d8c57386f5159205141a98351049e0abc0908317036222fa090c12122aa09ca1fdc49b15d2541c25789d6800701ac573808111d22bb437c94c7000613ac55e93c52a8230c4b0c8205040635d21f6c673039a4ae42e98821082e23421e8c5e71e7506fe040841504c602040df93ff049a24ec5dd41bf8102093449d81be86b32214026416587da4c2a05ec0bd04c602040b293ed049a43cc8ff41658c0220f400683e507c202f49be826306b20f142cd816529c615343a443c58746091c2599573205e4924a128ff50e910e8e81785ba86b3180441e8011001a0f9405e826301020d249f393df0f1a4644bdf83590f210dd6a718348837f2fb454c40bd8c0202f49bf83e0817b512c05e8601010249240df862d1f863c6c7e741658102515c39f816509d5))))) (q (q (q (ReplayFast.packedGroup 6 0x38341748ea6865f0b9c1758ee08357115c1de885680b706ac199805a850b54344f141fb90ae50d40fd42618a721514538423780060cbc5ca416d827201320b1c9a9120d052697b88a91b4105062fd862d02c6021c88e81490f1205020a4cc8d02c605242fd862d0c1e44740b687890a9a12cc2d641638bf6058c316420380260bfa0fdd3b3157506860e781c913f104c601e903681df3ad416a8f1c81bf020450a858905dd02c67bb8f7a80ff17ecc0e40558c2a18b402882411d420152028c0550bfa17e42e3807f0c6a037c0fe80b104ce547c62a8081284a406492d826100a20bf4a2c40b180aa18d406f821500fe17f42fc8273050a02c4a188c551af628d470c873b07e502c62fc82730bfa08dc03fc07f016207f406fc5f901dd02c602a839121c101fe02a83911575014639d872f00a212cca1294ea80ab17e402a82770b9209042e381fb04e257a40fe8bbe80ab01fc2fc82710b8e07ec13b95e9050601cc0a385c90c2a515c05883bd00aa037c04b87bd240614843c4898c80ab17e43a681470b921854028961504220b0c18990e100a902c62fc82770e9a09c4a2b85c703f657a4141827900e655dc30a81e50cce080c1088131073a58542d59577016206841a4439d8bf209dc2fe80df12c603fc3aa9015034504c609897f08407131c02893d9128d01fe2fc807e83f717e41b140ef81de090431a40ef8f122afc03f826301de03d6ae7839c81df18d403f826328ae080c07780f503e25efc4c397d281eb15b404782f90e0a03d4417801324d903d6202903e81df18d40d286e503e207ea03fc61501ea21241d1985f26be547c03f840301dd0e8e42481f10c6a0904ae783a307165f4a1d1c27704e232341b195e887430e2ca724309add22bea137c11b151e0132114c0850741033e10091ae810f1c241148f27093e021c9e4874907f2033a043c08704c6033e06782291e4e021c24f947927be09bc123874921ea55ca114c0cf010e08a4131830900461cfc1d14309810e033c131883d001a54cc1e24229810e4f244de834f0e91033e25280cf20c608a45f140cf819e08a6043923306e9033e60f83490f1a0d1431a847506120c1411480cf1199101e389864e880b0c642a781b50fe20b9481c840f206d0fee08d89f300990f4e0ed93b887a3151c00143c78c4e26ba1ddc3bb00c601844ed43bb940a017c54e407780ee01fc24c41b98372534a1c9d0e701210d769d5848323dd0b26164899b1e510b262078427248507eeb39903f059207ea19bc3d30f2a134a193c3c7298d0bbe1ae83272695067e03c9508828309dc1388c8d06d660e438291af2bd10496a9c8090815b52341dd40478412126c023951f07d604945518bad171a073425881d923a62f0c5cb80ad0cea2134411819f02821334924809128ae235c49b82ee824b19641f580472a3e0f7424d8a93052a2a5c3398691112a212c2588124860f17bc47841d38c22584a0c9c365207d047e08f9024820f15f43e240d58726035417181068323071c042830682a32b344d3402782e6515c0b98575004e06440c996a5066e160c1508aa7141605440ea8faf07b2074a19bc19107ba2a720e9c05f1e15027e04f93e2832706440c98bcf0aee2f620c9c5830afa2f220c8c57529c606442be8027032610145d54193a1c202440c983dd0cba27342e581d1839e12b4304875b2ca9064e5ea806b2d1106461e88090813f074c0a888eb00360642013c193004e4bfc2c18ce8804f02440c9820903a2160c04f8bcb153a2e9c01392530ce619745f941d1832615d41048173179e0cdc2bb8bd902a207441ec86351f5e0d2493f41938122064c1e8c547154d064e0b980910aea15f40c98121080e01ac3118bd0832702440c985471541064e048820902a2064c2a390e1154612a431c419386da064a0b9c3fb02e6209458f8589179d05ce0b983d0880f188c5ea43d18aea538c1e8858507f6281404284ab174e2f2c54e805f06561f021fdc3d10afe0fec1ee806b153e14ec048440580d62a5c29e8ba887f72a841eec54701210f46048854715010f1eb59946882c74474308860f02c50ece10a84c0875f197497843a18b125adc1bf950086cf43c411d822f1dbd05f60118d23069105d6bf8801b808205f40ba8187030a0524a2d83a10132006c2b782410b621dac1d797f303fa08144b6807121b6135c244836716090ebe1a180b9830a4f7a00dc18527be0e84a2d801b04c6091a00dc18702fa16c404a83a1030a0524020808704e20ebc8d78247191a157413293592a1203e44a786d110ee02e400d43af830e021c0be85b10ece06141ee926b030e05f42d8876928ae02541d08185029201041a18d95285621dc2ef8247097a175428b43a1830e0dd21ccd407068509768e8825c86e709c40c28272806700cc01f8ec885a70b4c9aa4359801a29720b7c76702dd055619a8154837706e40dd43538f0e169a1a8c03109710c5e01f83c6813f027c4d342fb803e1f1a177c1cd05dd0b2e3348656804b0094262429d9116480a134c4d925bd08fe872893a83431e2c7d3419980863a620cbc59911c9063e19587be82df1dc42ac416d8bf6244a098c04111e5041e16682e520610356706800105960e4a059d025023e1b02048c131175e2f6c3c38091148e0a740c781d9171e2c8c05994b1010603541c58ba321c2) (ReplayFast.packedGroup 6 0x24218dc3d72f6d03b618d889c803b146400e4049809203b43c7434d9d3a10940bac1751f360d3480d82ed1f650d367d981751f360b541738fd71fe63ff417ec60308ad0be6042805a858f0a1c7b184171ef10ad69dc88d8836f02f404381b7049a24eca0a425f810e61b406a825f069e11f2151c47d04bf0b1c02682e705a24452075c0eb009906367e090c4829f438c139825f2c21045e12c8389029e528c08b818c843f096490a8be082e7138426f8e0c82bb1c7c7af84f91d69030e38f8c18816300a407180c30052512403e84250161030e05880290186054e014891081870f5cabd8175085e0572058c295005202c403e81752af63aec0b98ed6816300a427482a3005202c410f8141221502c60148ed71afe1f643fd82b501620a8c1eb80c3082a054c17c807f2e990be61eb8529055a0f641218279061214141fb42b580520ad476b42a380520a8c07142b5810e523479b82db1e8d05ee043817a854700a47be8ed705460bb475d939f26cd0a8e7be82e91e8d0a5601480e284ff121421285be84d70c0c90542218fce32ba104c3650b0d07de304837d0b3d07be0a08022837f043400141a38cba000a0cdc1930101055e15a9370824b11747b7404786ce5562014c0292ca607642588047040e098cb5a8157191a43dc29981a31481011e02381570499011e31a804680db188c3138090808f011c0ab806d041212c4092831d23a646420bec0910a8e5daa092c2952c8a0f72023c06d0412066c0f780471ff605f2023c19b03de00a40ab81bf24ea0494023842f120507be0148157037e12c40fb842f083207bc94241f79e76105c79981efb0be089a0ebc3dd152d04960ab8029024a06fe13181928337055c03682090962126c04080030336449c5d2419b810207340cd85291822328c29e8cb5037e1fcc40c8da1198106fe040827f03de07b4b0c8c3c8337073404092b9103e22440cd8bb307da2e220cdc081078e066c60741a384d615320bec26323fe055e2528023028200a40ec84b102fa068c38581570b0d068e01181410a9a4474a1a83ff010e5ad487b81f3232202040d1845b08e20d7c7b941a39ea2169422e842f1edd04b600c812d0c3505f62528023028208242588343022243aa0abd65307b503d601796ba812f1394657406da58200a61048029069200a431a802900da24ec023806d2896161a036c4b1041200a431a806d012e024c22385c7107a03d48708125a4fa49fa07ac097012612c403684470b8e20f401486350412325c07a8c450546188c04840f5805218d449d852880db00a431a81d9093601b4a56957b037e24ec45f8529024a197497f802e80db00a431a8209096203d4040806d063a336c8e983cd1a2d01b601480f50c6a055c9478f35251a08ec0364157805203d404086352d2600bc22a868507e63cc207ac635188900a601480230282091c258985f0052008cabd80dd8282161a014c24d04861a5417e929301ba076410480f502ae09c46468615012e024c52f95e904f21a040ff87550052068a0abc099072e15343a0805481eb03740ec82430c2a12c417e92932eb6025c0498209290e32540ab855b290e03d20bac03900fa05d4a8a817c82eb05f404383e7004605d413b417d87ce44b201cc07d03ae00e40fb817d07ce07e4a36417d87ce07e40be841527925274be841f783ee07e40cf41f783f20f9c0be8415279207da0fcc5fd300107dea4e940e833f0934048403983ae00e403e406d8d0a14a201cd5cb007246742178eec807300e403695cb085e1054123974d0a5101b61f395cb010e01b201cc3e72b96458c01c8087044100e6ae583e72662458c01c8267033e0b5c92a419fa2c64cc49978415202e5a143ed8889130a4c9426f869903f21f6444087d50fc203e40cf92c50a220af490682f50876231498b85bd03ee391a0fcc2d727f649549948511033d01b6a368245012100e620a95cb22c609cc8dc83732c92091c99885f504423de40258031007207e43ea806d0fc24c5c0fa988f05ea348c4a34221a6620b8c94a41d780fa442c110821527e105ce1768f7c81b7533c17c407d80fa18d406d41698026253a03ec0db02e649e4120807d02d2184c8d797830522547c12c91951eaa012c13c8215082a021c0a093c1228a0d443ea87e103ea0bd497989972b6e0b5c918417382d2036c8a2861314be0b8c979407d80fa10549e497d081b72d2c977407d80fa036c01181538282244206dc0e3012601f47aa81530362528420a824d048618540b485632ad6297c02c927925e6404409e86ed01b61e820b4cf5508324b620a9c07d2ea6543c1a681532ea6543c1a68f5500fa008c0a092ef048e106cc2f92d882a7470c12640adaa1e4b8c470407d882a038c0408099228a3d54116817325da14a403e86350d0e09b40b48b25255501f68a2841502a63d54116808100fa14a4a819279015a0ebc86b415380fa598c3b492792942075c8a280e32a1e4c6412180930ade23840a982e121510fce11d852883cf4d848ec41b784c6584ca3c937f249103fe1be8aa681c302043f3402983ce00a407080ff2029007600e8cae832706dc1ea83f31fce064c9ab43f392360f5664583d507e612cc240903e87e73fa448e83d4878b021c12643bd809a138427c929a87471c7c97984f921510e7604382768667006c9d0432f865e)) (q (ReplayFast.packedGroup 6 0xcf42b18067099a020410a808304f2509409481270cde07b401d800480af00f4024833d0706158c03783b7119613340408507010e512401783c703810126a2480c48077021c01d80490bd65a9c3ea87e900ae224c2178f7280af021c2178f00809310bc76f403b81020c6401d887d0092113c02b825302a643fa02bc44f0bca1a143f787eb0fd21e6c3fc887f05560ab432f81a1114a20844258057014a591c20d847e80af06845b4843d028a08a2024c42f1da900ee2f28685063200ecb5385230faa1f640d087e90ff60ab40249641085e3bf2024c5e52d4e1f5401d86850796113c31f8887114a1e0440e88211012212c024964701a6337462181a72a91012601d81dd08360124063847f19ba55246214005899a020c043831900ae07ec34285e5044600142178eaa800b190400282530cbe1fbc3f587e90f361fe43ea82ab055a0d440e78eb92c8e33745b4980f0879088e2178ea683f73b0482190bd20a65af491140c5a93a141c252957b018a148417786b91c1a042425540c5818a00f404784b10e5e1cec2198246818b55ec252803d011e0bbc2b18067099a141c1338485018a020410a80870a42037c2d292cd072e1ae41a58e0d267e45c48dd91b704aa4f4cb5340c587161e241ca84ab2dea04242fb403d8c6a021c0fd808106ea141c01e8587099a010ca5485e9008e3d94217841705da3ada023c02f26263e1a01ec08703f60204023851106ea141c01e80c500ae43140f08208818b141c01e8375096210bc2118eb5295a010c3fb85031f6100f6133808703f6011c1ba951f2c9a0204062914b007a110c488844503d60d9401787d5085e108c3f487e11df2088c77440c58102133402194a926fa178c06282ed03821bac04840c5818a00bc2178f031dc23bd42db96a6808f07ec1ba850704ce439c284833b0e36161c116822f008652a47c490e7010e011c04084b1099a158c017806f047608bc1d98301226107ee31a8c4503f618d41ba8507008652a43b68565085e26da2b2c2ed1e3107ee0fd9449036d07ee764842f221d06de76484252211008e01181b68343008c0d04021804207ea078c02301e1158e01187b681bf008c06f456180465f421fdc02307f5156e011860a813b008c04e4559804618620c1c0230305155601185a0864b008c192430d80460c32004c02100110fa601083e88737008c1cd44ed804213b2250c0230941065601081948777008c1dd406580460192177c02305dd0a8601182a08aa3008c8e4454d804622ea2a4c021148514e601189fe853b008c14e453380424eca290c0231429146601186508a2f008c5c8451180465052285c0232989141e01197f08a0b00843eb44fb8046179a130c02304c113de011922c89d3008436b44e5804627ca270c02311551376011949089b7008c2ec44d78046291a269c0230b95002e010800a899b008cc4744c5804225fa261c02112f51306011983e897b008c3cf44b980465f3a259c0232fc512c601195c88957008c68944a58046503a251c0210cf5127e0108974891f008cad8448580465852241c02112b111f6011934888eb008c4ed446d80462782233c023141d114601189e68897008c5004447804628da21dc0231475107601189d2881f008c50c4405804627a21ffc02314190fde0118a1e87e7008c50943ef804628421f6c02313b10f9e01189e487cb008c53543dd804629a21edc02314c50f260118a6e8727008c52a4361804627321afc023142d0cb601189ce8637008c50e42fb80462772164c02313a10ae601189e2852b008c53f4285804627e2118c0231395085e0118a7a83df008c51441e5804629f20ecc023143506fe01189d482a7008c25940e7804629d2056c02313bd02a60118a5080531b8c16a82c880430084011c029015a07bc01180a9052902b62528028815355ec0a940998132473a019c03306c1026688482311e15024e8998235254900a614a80a927da0a140f281d90052541ca1d8769049a528404c8093015a039c8df896b05720beca238397214502c60df8cae81530a140ec8029224a085c0ec80a901610a1610c81d90162090c05441a999b22c4c0d48cec84c33ffc130828513b5061e991839281c7061c7a080e31e9a021c3008f2f1d9e0f94076c2e1068d038e196834f0bca061c7a080ed1d2a038c78486851d9e21943ec8881188e0d7a0c3c32d063503b619680e307b63d3478480ed1e9202040c38f4108aa08247a2418781c603b47a48ecf005202749a38187079103b61ed8f4d065a3c2407180ed1e82020422c835f86be3d12076cf0907b620dc7a6403f807e1c5427d80ec87b70cb40438233069e09341e6c06d0a510f261a382ed1e9d0cb607180290c6a098c7a0832d1e5e021c1208f4d1e1212cc9ef8081235e0f64235845504e25f3c7a48f450b223eb2196cecf063201fc1718f4e81c7038c7a0841d1e8d038e7a383c9065a3d3407181b6865b3d1c19683c9a8924fac7a3432d9d2a11a40408f0886530ca41968090878f5da402b42c985920f2491b42d185ce0b4476543278a8e30a20e4c1c912920c9c1bf845d07dd0ebe254965a86cf3b3c20c842f226e16cc1a7435f83c22e821a7c34f06be5ec47a581e117090d3e1a7926f010e4b44017850a869f0d3c1a382e122790d3eb82831904665ec41f3834e86bf4fac963434f99aa) (q (ReplayFast.packedGroup 6 0x65e0f084171e65008e2ab803f1e62008c79e849b08ca113c4588f391e6a4d1c2708f3f009a0bb4766403f807e04960058f3c807f04940cb8f391d9a00fc07181af2a7a0ba40d08f3e835f065c2778f38807f3b340cb8f3904ce3bdc01f8f3f00fe108c79d4197824a065c2708f3508aa155a092c3d70249065e1eb8ecd1e6201340cb8f3909fa54f42a781a180fe24ea0cbcecd032e0bb479f41979e6201fc2ab845508c23cd41048f36824b19644818556824318d45f6812123ad03763be862501ba1d7c3ad88a10de503763be8693111e2234451889b01b9047e08f8e9f1d361164751411f835e04947a8402f805e047c2d2845b263d062e3c388d281eb10d407a41818302124a03dc11b00f506061b7837b16890486b76812082fb299c08c41798afe072201fc46b007d05d6215828682e3136420340518bf60142029c76700a500b60de802c815f0564057407f828201fa04fc595013d058600d8506828b005c1ac4143810e4dc209ccb9909e504c60fe84ec825329e486440538ee215c2016c053005902de04380b680fb05d4a56807c8203021cb0c93890786187cb3889a281fb12cc1fd400b82f6002a05ec58b04fd002e07e80bd010e002c126893b012214a483a93fd00da162c73240fd8016097a05ec1590016097c81786690bfe021c49a84a702a6002c39e87310b6206c483d84370e4a1cc42ff848709d2065a005c00b017a0b042e8970d010e4fb4b0980fd048a439c0488183264503f600580bd05821744043970d2c264fb42e482bd009e3bc410694a3028902f605e81010032002c07e83c5018e08441059493249103f607c808700224dcc0ac93a507f2040c5f39015064102f605e800b274a04a4098801126e603f400c8087207e33940168249044e1d4c01385ab238104c60ac800b010e090c18e412980224dcc4248ce5122102f605e800b026204a411b4131810e04c4672903e8263021c04091fe801704c409c814303b607540058145810e09340f1814480171a9c64187730b9e002a0a1c159028617fc3538c83117e1b320acc08727d9050e0a18087026209340438145830628d20a1c139061603e40a18b2d24921a8c0f189ab05ee25820a1c0870262093209cc0872c3204c4124822702f904c6043961303a6323430a83150362290448d94e0825f06d4a9582e5206d0476009811c8253021c121411986ce44d2073c07302d1037e226913b00f20d644a74015802a4f7c25e40dd934a500a00ac01506da12f41c783910706145c06e80df080a0a6414240df89ee1df435c80df0532111c37d814308da402429a80e70a7e0c2403583c881bf119c37d8143065a1df435c90090a6a103c29f89a700d60d7a06ec4f70efa0a9414b9051038e2fec1bb8309156a402429f8c2100d6307200ac015097a14a41c780dc802b02441b684bd07220e0c28b85390a3204240e296a50029037658a829f08a1036e03c977c81a70c9406240c7857a0afc00c8fbc818b0d3c21780e2814b03e4199409b87ce151c14a406f80de0014a2b859b090a1e241b19577072a00142429345119901be03787330e4e515c25888ed268e037204ac28312d1023e040835d195d01c62f68317026101be0378705028200140439457096212145c08071048e00ec04787890865023e1238b81047a5e2c4cc938080e300147e8406f800a021ca2b84b1090a38f40378071011e01cc13882650b9e0d041078798811f01bca2b84b102820014043878900e609c412394cf2f7a10ca03dd53109260d1a038c06f28ae121471e84b102820014043878b00e20cf403982710daa091a038c087245201cc138811901b501bea2b84851c7a5fe41cc4057859e41ba002c05700e200f4002945702f2062c00d818100f61da4052808f0a42129425583890136025403783430e1a1ae42a184b9018a050406382fd2f85031e14e8489092d0316706851b272e04e4b40408f80e201ec3b5808e814b00140c581810b5d023e133824a80f7602c0024071871e0012037c38f0136120c1a1403d80de00f4622406f800a006c01e818b02825c540c080870a3e58bc2a88caf066e12042b6403da89200f202bc90d000900f6002818b0036010c0bc81811f5e4df4abd851b0b8a464425f87f70a4a149c0128504800b1214283803d000a015ca24937d2af6091c2e495f70f21015e0028c450a0e001401e84b1010e05042b6821518ca05840db81eb0fba20b43f3946f193247d42128f172d823c3a01dc3f52929001601d838b0a0e121400280570aba0b0a002c03b0716001401e850704ce12c4123806f0812301420f82d905aa01ea037c24702a61e24a1294952a4e1ca40ac403b800a00f4133803b067a01bc1238eff0b0d01be242803b070600f419e82bd0a0e015e0a0905680770014040803d0a0e099c24284b10076015c037814107b2554c0a994250972415c48592e480df04bc123405781020124a128ab28093054c24e807c807700f4283826706da0e5c024824702820d0c3cc82b7007650944af828b0b8a5e0caa0403b89560bbc01d85208093020c120831902225b5c38784ab01be0bbc29084a502121df4804817112021c8c649403b8212383435c84a4800b00f4283826709620db42b1804300920edc1dc839107060cf40388d1d00ae1884002808f048e573c10984330b8a0fa49f440058c42) (ReplayFast.packedGroup 6 0xd0c0988246802f002ca2b859b01521e242d881b303621d1437f87010e9a0e441d094d12842165c00b80550196042c2a4852f0a620ff40128605272e26141ef89710ac21e4200bd4570b3602a43c485b103621d1437f87010e9a0e441d094210b2e46bc00b853123020ff42cd87890b6206cc02f945700ee062c2a68563220501de1a18abb279a090c2ad8120802f534440b807d04e6384400780170fee01da085c1f10932112447393cd0a35032e2e28c2f0c3e09f447384988153054c02f407d890a141c45a407b8e8a1ab4271405fa6fe017c4cf937f28ae046cc3d85750cee4f24005807b09d6020483b8caf0162000c054807d2056042a054c08101520cac0ad407d882a0db42ba8ead019604f4b8394ff09b501ee9bf807d0f1216d40d89457023661ec2ba86772792002c0958147205601ec0b1852f16da0dec06a41639f462332095d37f279201f494e830900be1e242da81b128ae046cc3d85750cee002c1b680d502563e8c25496f2825714b49c085b30686079a06ad29d061201940d48c8516da12b4153816280fb4dfc02f87890b6a06c4a2b811b30f619dc005812b0eea55dc06a90050a5e06d41de800502e6098403e9327218101f6256807d038103562458fa306ae14c42d9811b01aa233cb7996f5000a113c2348683151e3e62095d37f00be1e2433b812b24a210fa095d37f28ae046c9e4812b27022aec1a183bc82574dfca2b811b200a61ec9e481b5077a0d0c13085a30cfa1aec182961f0bba12b403ec6bd26de2c3a02fd45700164f249bf987b0256065c02f8083023601bc07e81d306124a742568023084a01f20e9c3a3075e4d4a02fc11b00be3e3c27883a309ea13e42348f96832f04ac9bf94570236065a095c12b30f506f6002804e80bf0c24254811b00be0f74272862308a65044862405f861212a41a6808515162dc402f8623275e50447bc41a987ba11d429f83da833b1af41668cbd145a31820cdc1bd04d50656a2b8789056a048a0c5c74d0e8a5344139829106b5042e657800309d6042c040907705e21514660839318da062a0abc1fd0ae50086299830f0042166ca824137809a1bb470641279c3a42ba089d3ed11b102c62cd80b0821b010c23140d782f6185452f81f9191a157412080d703fa03ec9c481f11da503ee0ab827281af05ec2ae80d7258a0afa06bc61514be07e406b95cf1da5035e0fc8241033607f412093ed1575026ea2b809b086203ec089829519fa326c02f84af01ae1f042a1808319da33142ce810c81af33f414a84af00be0c6419a83230122313c06b8cdf243630a433998330536188437b40d799fa0a54257805f039614f49da8cf90f5a2b2cb0c87f301ae30a2089c54701f5043602185cd010e3efa07dc09b28ae2c441f384af082a054ca2b843115be0c7c04d945716220f9c2578003008610c456f81cf1626188c2e98bff0ce6150429d865915722bfc58394250b3a01ac7d68336816f010c2e6409b88620774a2b812701f602dc1c481d306da0c7c285834306a6026c02682a7033a2c4462683b1026e0ac4ac240b78a420a840ea80b7021a16749d3819529d21dac0068680816f14841a383ab06de013405b81d281f7002ca2b85210542004c07d818925ad03eea1c87690ed61a0408980fb132a06a2093d4570a420a840fe821f230202d42ce81a8821b049c15383e7021a0f92093cb11021a0c2205ac12728721da43b584c7051a0a4405a816918ae099c51241dda8ae2b7c2a3850a83871054761841528de16cc12b412b82564d1c3998727122206e62fd836a82571cf428041159f5a04aa059c1610166046c0a080870a2a144c2868115188a24440a6802d03be120412389970522005208ac1410a2a161a059c5f3022a044c28685130a2a006c043943929c60d0c3b5834927021a0420585cd0825010e0ee80430166070c0f081b9038611020f0c0430166070c0dc842f08d2105422e82091e1e07847864209808602cc0e184170371070e9a3814a837302cc2b384191e2902ce131841508d251242158e8e8087010c131841508d21194a248fcc808702cc0218a65029502ce0dc8fcd08ca105422c8fc703c23f1432c80b308363a3a0dcc6590411052e105804307c620f40b080050b8e172404e859d18ae556c0ea93a70a3615440e1814b0ed6130c1fe81b884174c8c0cfc93b033d08260e2847108d26124904841503c246220fdd1f5084a479a0eec00b0389031e962804080a3515c2b140418602031a018c041072209b41338349006242fc49d8051043100c687083490046166c3898031002a127ca76828e806307148d2910523aa1904018802709fd03c61bd81628083002c2cd849129ca03c400880411c7a4f7c1a482a281e3515c07841d398b210ec1538c70821f0bbc25c810f094907261698871038f0b3c00041c59e2e10bc907842523e610ac131841483833dfc065901c832f02041104125832e049498741b78896018c0df41afa83e038a06fc0df1fed06862178022832f10bc20b8f66805f1c2cabd802e824b10647c0403f85f212ca01bc2ed0099008e0928ecd00463cdc01f8f3104c624ec01f8f31006e3a4c0218a65035e3cec79f86eb033d00de0d78f3b00463cdc01b96850faa1f7441887a9032e06820d7c0231e6e00fc1318f30832f00fc7988023032e3cda0d0cfab1e69)))) (q (q (ReplayFast.packedGroup 6 0x22e4421877f0cba526c127847507b211dc239808300d2190c44987ef0f3610f423c804928f209ca017c00f046211b400184a10cba1624010c67f017e11b43bf800f04625094a42824f29361072007c00f08ea150415c400f9082011c00483e708da06fc00782b903461822007c00907ce06fc1be84ab09a600fc056800f08ea008401785790d7e10743e288af101e551c9d482c9055e501a007c00907ce167415c93a70ece2f8420e9185001e0b2201fc4d3095600fc23a804f0ece4e9a01fc00907ce1afc01f404fa4d658e420e800907ce0ae48c281570591011e00483e70dea1be437d80ad083a011c0278be10955013e00483e708da1bec20e86f9015a011c01084750006197425981bf06fa1d6c47f9480808f0e1404f403f88da136438986cb0b2a002c1da8002805f0bec29b82b8804300841c48259001609c2010c02108da0cb425586730006160c01780ad09524f72017c3890b2a477a010c37d037d005e35c80dc802310e4001400f83fa02d2006c6c50d8625a2004c05f001216ac59680090f12003400787270371003e017800f004201340088009001a017c131800b002e1e2480a808d007e3734089403f8012002c2c9801728ae121455f836306721342017c0210022003c004800d00be098c00585930b56005c3c494570eea201c80a86fd087e41cc2428dcd03290086008805f00120034131800b0b26005c3c48141202a00843ba814710221b941c88342804300242c9801700be0034131801102824054007800b0b561e24017802101c100be13187472aee1bfc0b781bb04d212241034011801e017c004800d04c6002c00b8caf002200bc01f802127bd00fe0a08391028d00be02f8009001600340078017195e0044131857528ae0d0c017836d00421b9406a402f80220034005800f002e0504a2b902b03020d1a010c0050d760e9c6e64011801e005c008804c801f515c00b84e5151e003431080090b26017c2d5849b0f12054c00788d502a219cc14f802106325fe403285d32a610086a2b801709ca2a3c02f800902a616ac2c98789001e23540a8829f0ce63e8c1cd800d0c42126c9c493ed151e0194a988abb0ba5003e00b945709ca0024058805f001a098c2ba849b29fa426c2a3901515fa003a008cabf2539003e824813515aa2a2c03280f0801b00240058593002e515c006806f004202c401783e10fc60f8c4cf85c70b92003c008844909aa00fc0cc8046807f2a3c00583eb29fa188c2b39336805f008400480b100160034037802f001603d2017c0090b263eb4a9a40218012017c005800d00de00840178dcd06ca1b8a017c0090b26005c1f087e307c6171c2e4800f0022112426a90b91f3a11748674021802e1032006c021009a00bc00693e311b100be010804d00be00242ba80170936515c01793ed01fa016cb2d803f0f0e0a9c1bd93ad301100fe00b929d0a862b72017c021009a002400b81370e821c2c9f1929d2e6e596a010c05f001215d400b94570162008455f953080432a3ca7e862309ca126c1d4848f054e151c01089430ba61504410875f151626a417581488043150494e400d80121d042c9801728ae02c42758caf0246130470688d9070e0672004c00b001a539400487890e961c04938800d001609da004c00d002e017c0048909058a19ac0a9867f027d002602f878900120084334866b02a619fc8d79565027225340804021801a1e243a586ff29ca08f43a6802127c6002400b94570d9a201c301893b01a607a48684021801a3f44004c00d27be0024043874d02825272004c1150596003402f878902a6033c33f876500120932006c00b001a0dd40068789004216c40d89457002e046ca7182410152001401f899f07c20f8ca1084030b92004426a88fd0a5e00ba01fc05f002e01f4047402f8806003400b9565000a12e405b80968043003400b94e306860e848fd400d801a017c017802104c60924a7190e08043008401780170f1200fc027807b29c64a72027c789005e0034b0c8052807f00bc006816b0f120f4c1878aba805f003400b805f28ae0db413783fb07220e941538065075a207c448811b009a054c8d78151134253f2006c02f00420154006802f007e013c100878907a6005ca2b810f188900be010802f009a1e2435a836d002e017c24d945707a601941d2855904de0eb43c3881d103e228c44894fd180e188c3af86f2805f1e24017805387a62aea006c02f00a61ca435980170f12185c00694bb02ed014e3c487450e02100c0178139015100be3c49811005d013e3c486050a9100be017831302d61e243a28053002e100c7d1805f009e4fb403a83e102a60f8c2e2800d001e083c3bc917b21f901d6189816b09c60eec9298022809f00bc189816b007e1e24102854900aa181201fc01728220932017c6e5005d00c631483cc805f005c5824021a9de005e00b86c50b361e2403b802f007e002c01083d524b600c40de890900e9008600b859b005e002c1d097c30f1216c40d88077157e1b1455d8021271241ec0f88c8d0b0d00fe00b8077157e236401184fb0d8a013a017c077157e005c362859b00be515c28a937d005e000c46c816d004500be005826302a600fc240802f085e047a01fc00b03e6049401f847103424a8a03ec8c10902161a03bc01702821b0c362805f02a6128c3c497f90692) (q (ReplayFast.packedGroup 6 0x3e40438033066609da01fc037006600fc0a0804b8b461cb421280e2807f00dc019824714c2245201bc033007e00dc01994010486002c02580f90e9e09da01bc033006e00fe00a806b044900de019824d007e00dc2fd81aa807f00cc126800b0486185401f86a71f420694aea80e70097014c0258425004500fe01980378016113403984dd04ed00ce03080370066550c01f8185022d01860308033001600140a74061806e00ccbc286d10fca01dc470817f00c101de2e8820d002a0e340c34061806e00cc36885d1294a090a019c03701f201dc1818033007e17bc262811c806700dc005807701660c040308015038a00fc0af81850312000c05b93111dde231c10d80330e2a20ac435858e80ef018401b81e3006e004ca84800b03120dcc03580e480c300dc01f818900c202cc07c805f0d620472030c037007e05fc0d2800b048657541858169122e0dca01fc1e3006f00dc0308141007e115c7d4802680df0c04013403f806e01840a086a7048e0414a55830128a60d5422b8739284a0444096803e8097012c255905d05c2473a030c03700c201ae00182190c0e24ea030c03702d61a9ca23824c807f0edc0cd83b902d64474353967d048e0cf44bc86e711dd00de01f80050a9e109401b404ba79e008c09d8eb4807f012c030808700d618d410a842502ba00fc1b88ea480d7012c030808703f6111484893fd05da14241b8815d084e030a025c061010e319403591f506a21f543f0822d00f618d4120806f009601dc19e855d1ec101de8fa86350482021c13989bb0a3a405425c83f10aba01da03dc06b085e049a03bc27306aa0afc17a80fb04f207d203ac03109ad01be8cc82ed209501ae75a82ed1ebd01a6116822b004500de0da80372a5501860308003049a28d404081b50325018610a86351275017667a921080af00d4040405585da260a029c2db01d9010e04380c6807b00f417383ce807b015c1a34027a1ce000a007d4c30021000e0488547001e4f7c00484d3002e03fc001400f80120db401e801709a6000e00781cf154e14a425d8003004e12b415d403d80122a9c0078529071e0e0c5408a950322000a010c21703de07948c2844680230084aa8801080430084b3b8c0a8043015404080550752010c0048521004211f49db853f1036226c15380530a8a262401e89a680ab010c02a8547063501560048043144e0c9c02a80430656008495c881b11360734256865d13120bcc0fb8c23134e01acbba40558012010c1be8326808700841d48aad001e12ac55b80091572000c32e81d0807b0d7c035840e804300840048c2680432ad438983a9007a309402a93b70d72206c44d853f183a01ac010403d956a269c2a28c24804330440838c208023008401e80090022450c55c8ab727da0cf48c28aa8807b00f40048326807b00840218c250efa00f2021c02100860c6c2188b350322304a021c77f004200f6008914308624fb419e918507fe2c9c0e5900906ee14fc5f589a700d62fa2010cbfd0a8e2aaa008c043042a004400a8c25001200f431384310041010e01e806100ba0854008801502b2071432e80090085018610a80150c6a00c478a405d83b2017455a404387ee017455c403d87a2304a008d143002a005c03a81cf00c200440af809b0f02070c24d803d1822000c313833502aa11ec78a8bff0f8207b405080630a86196c31588c6807b00448a1807500c2002400a804300d23c2c0e283d908d6269c2ce8f128023002403a8017228600540088c11184e010c034803c8023005c03a81cf095e450c0308015001201bc60a84eb298e20843d980d9034e063c008406fa28601d425780610012005c00a804300d2071432e8b37010a01dc3e04069802a01ba008cab900222a0a01ec1c51822010c59994c706fe02142c488210f9a126c230810d23ba00f40344077866a2ae203ac01507e6010c0ec914300120fdc32e81c500df338c1288c4880d30714230809880c701fc0314065ad0210acb7940638bfa60742ae85b32b9617f4031827530ad018e04385b32b9614acc2b405f810e437c05292c480b7016c16d82df229a1094770405b81c6109408c82e325690156613837d1811014e1fb837d07dd008618d8b3518520184010404f8b464a7a024c06100c6003a023c34f02520f3201fcf8b1d820bb476f402f836a03aa010c4ad0041005e00b81d700c206da010c65d077d005e31a8c9703063c52007c00907ce00fc0ed878d0b6a00241f3803f3062126c00483e70572000c236865d0efe00bc00b80ad001e08c4a3f898907da22dc44886230d1619cc010832c807f000c236865d005e005c056800f046206fc1bf817928fe12ac01083ec805f005c056800f0462160401f4017801e00241f3801708ea139408d8170802f003c118800907ce005c24d846d0b2254b40df82b91192000a00bc00907ce005c01781db0f1a0ae41e093b907060cf420e9185059100be007823100120f9c1c0846d005e011c1964017801e08c400483e7070211b4017832d06c2005400b8047837e068ca444017801e08c41c0846d05720cc4b528016805f00bc01fc00907cd00be007823108da000c017841d298606fc46482b8805f003c11880030b1211b432e802f0efe09e42a5949b049e00fc035859105f60a4ca1283ed02a6059201fc00f04620de42c4846d1472) (ReplayFast.packedGroup 6 0x1c6a00ac2790029020e04a8010807709e401d407d80020d9a03dc399002101e6000907480ef0004b3a4073aa3e0042038d31d002101be000844280d709e48f54069aa320042033c00114b101868d7801080bb0004b434057800259ca02ac00122c9014e000808a80a30a44008404f8002443a026c0012251012e141801080930004884404580023b2201fc0011d4d00f60008edc80730004746403784b2004201ac00102fa0cbc217804e806700042aa8ea7161e04245bf402f800209ec8bb4029800200a42c6802f085a3a9c2738eda805f00048a74029800240f48af84e722c1005e00087170e3100060058001000600bc0148001002e01a410c8607017500be01f80298002000c0178081002e08b4117802901660584996925f0996018c2379186805f00cc0008017005202cc0b081c90f6200bc1398235006a61743338037015e0edc1c181ad0506080a01bc001069100ce0008002805f005c099402980520504017822d045e00ca017c0290282005c01b8ad7046a17c2014c0170f2208b431b401b8092000a003c175058e10442148f6880030004126824300c618340284001802e0004003801b00c60504013c94b084a06ba00dc0170abe0d3c059801a800f0014043802f000e02cc00b802724be109400b8fdc804f001c10a802f0166009c03c80170052461c265837109b2564412e4029810e00040178007016600a401380450102109400b803d0f5e264423482d7083200e4975864b25c1011600380b3005e005c022804b08d611bc7da404b802e48d4238803c808b00bc10a8087000e02cc013845f029a0004014807918ca36440f587dd0f52005c212803d15b21064b03861319321204246830700ce125201ec0171fa900a600b932d084a005c91b82d72605009e00b87b1084a45ba003c02f000a000401b8087002e001c0a08055119e383416b80571f21001e0008037010e005c12380331cd6009c00384211322063401481df108d00de00b879102824932017c005010e0004031802f016600dc00b9262806f00bc05988f50002018c00b91a700c600d401b82d70b72409a01bc035002e015c7ed4035802e0172017c005010e00040318027002e00cc92684190ace0202013c0172d59001e00b88c2800300040178007010e009c13b80b9013900be0008087005e00d40598005075217ac3108215002e364462291530b0e1f6485b87fb04f25ae415486851f72032492f4035842a00bc038862100020ea42f58087002e2a142c390b704f25ae43428400805f0004310980d048e00bc00283b7008a03dc2b78087015e0e0c1398203279a0302017c215006a2d04a718000800f0b740b08017007a109c0174001800e05840008027885e00ba003c39d0003001401380870c42000462280790b0e091c02195cf0816036c0034027800210bc211804c800300140138985008a02cc31082470bd6021c00b800105ae10bc78c84cb10c63e2c7bf88650d0a03cc3ea87d904e6010c0748881188e3dd4723834b05660bd4ae792ba800f4e045594001810e009c0598001008a18841238043006d000600b80010f62132c795957d000d010e043827305064c741888009207500de04380270166261401b801700021bac2524037a4461f6c4448017000218840e2869b238a362426f93fb30d6471a013c0050c42021c13996c9042a3e348a987d911021f54074824f006a270431082470bd6021c01b82d5085e010c7568e8b00961a14623869f01e63ae4723834b05660bd4ae78417004d00de008839f042a3e348a987d911021f743d48621048e07b400b842f00863c14748957d2b5e00dcace863b0c7a0a0437786e902cd00d604380051f1a454c3ec8881002e015446787911c1a1a1416b8f91006a12d435c866280a3005c05e404d802e03ba014c0170051012e00b8ebd05aa3c92021c0172d5d00ce00b96a0805f005c07182e7059e3aba013c0171d6e0b5478f401b802e0ba40e34017805e00cc031806f005e005c01980630086009c00d814a804f0054a618041004d010e021802f802e00cc031824d048e6034025804d005e0294029404d8066018c126839d002e00cc031824d301a091c017c3b9076e0e0c1444017809a00cc0318061002d006e019806b000a018c0288026802f00cc017944b009a018c0a5807300a60c3400b801b001223e40624073809a00cc031802f000a01be49d8002805f01340198063005e0186035806f067d00be026803300c601841058015001609cc962825b005e550c0a2816880c30134021c03300c6010c0134051a956006400f8033060256b404380ab0426014488e40538066018c2d180c4809b00cc03192b30499012e0058603067a211442b95ad0a1e2bda017c0630a9e06d4017804d13ee0bb421692a4806f028c0538088806700cc029804b0166050401b821521ce04a49de82e70a122f7201bc00300a6012c0a08087006e00cc8f680ab2b59012e0298033009603e419982dc80a700dc019800b00a601cc138825900d6037c1124053806600fc0058037048607fc0fe80610fca5c34029810280c3039c226403f927609340014017802e0ca4011800304660ba40494037807e005401b803300c205042644061807e00dc019807b01f202cc9e3807700c101ee01f801500664344173955680ef087400140619dce000a01fc037007e))) (q (ReplayFast.packedGroup 4 0x9dc003816104990016002800100c6015a002c005001a001c00880d70482061413381e3297d00460038013049a01bc4c28d8300e6012c03882670622005c0084005801a090c123806300ba184c316800b1bf600140214017876e0bfa006c00d0092018c042400d884a0112003c00d000e018c02e400d800e01fc0068007191a018c0bd801720ae015c65280050032147c029939b0039007e030899700a100660a985ab0b52121c244802a802f001c031854f009a1094097400d800e01fc003817b04e609dc646855d00c60034120863300ae050c4dd801f003200b40358068801b001c12180d71469001e00b824d005e0034123957b000e019416c8034801b00bc0058085002e015413b8273004a2d044e08247000e00e401481f10c3e492c6c183092702123401b800d00410096017824d002e091c003855303e20164012402f9222005e005824d007601bcabd94ad000a027403e809b0b3a005c017403b849a002c042827704e6019c1238001096e01640f880251fe2180c4e08d8301060da41dc807a804b002c1398301258a00ec15f84cf0d560092033c00b04e602142c380812b82019a042c04f085e0112026c023084a013203bc23f068900ee15e803b006d010e0338080807301dc06880cd007100460218010801b003400840018002) (q (ReplayFast.packedGroup 2 0xf34873801500ea003c11d82390046010400080b3006201b4019803f121a0b440234001800e021c0028635000601bc000898522f6439c29483cd009e005402a802d003d000e00380050c6a01dc0014007800a18d403c819e800b002400280070016018c2ae85e10022017c013401180b60132005c0050016) (ReplayFast.packedGroup 0 0x2001431a801b007900060028635001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35108 : (runProg 6 (evenMask 217) (s35108,get4 s35108 0) p35108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z6998,(R u1 Z3 1)⟩,⟨Z950,Z4773,(R Z7549 u88 88),Z950⟩,⟨(R Z1813 u100 100),(R Z5455 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2573 113),Z6418,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z244,Z3813,Z7108,Z244⟩,⟨Z1155,(R Z4904 u76 76),Z7650,Z1155⟩,⟨Z2004,Z5727,Z2004,Z2004⟩,⟨(R Z2855 u120 120),Z6703,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4076 u76 76),(R Z7201 u82 82),(R u65 Z449 65)⟩,⟨Z1369,(R Z5042 u76 76),Z7766,Z1369⟩,⟨Z2156,(R Z5958 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z6791 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z711,Z4512,(R Z7313 u88 88),Z711⟩,⟨(R u26 Z1519 26),(R Z5191 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R Z6878 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z7032,(R u65 Z29 65)⟩,⟨Z976,Z4827,Z7576,Z976⟩,⟨(R u36 Z1831 36),(R Z5500 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2647,Z6502,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z302 15),Z3859,Z7126,(R u15 Z302 15)⟩,⟨Z1199,(R Z4932 u76 76),Z7684,Z1199⟩,⟨Z2034,(R Z5791 u102 102),Z2034,Z2034⟩,⟨(R u113 Z2940 113),(R Z6728 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4146,(R Z7224 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z5070 u120 120),Z7816,(R u26 Z1398 26)⟩,⟨Z2189,(R Z6015 u68 68),Z2189,Z2189⟩,⟨Z3201,(R Z6810 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),(R Z4596 u102 102),Z7396,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5255 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2399 u102 102),(R Z6190 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3351,Z6899,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7050 u82 82),(R u65 Z66 65)⟩,⟨Z1005,Z4853,Z7601,Z1005⟩,⟨Z1917,(R Z5624 u102 102),Z1917,Z1917⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z349,Z3882,Z7152,Z349⟩,⟨(R Z1285 u90 90),(R Z4986 u76 76),Z7708,(R Z1285 u90 90)⟩,⟨Z2110,(R (R (R Z5814 u102 102) u120 120) u124 124),Z2110,Z2110⟩,⟨Z2986,(R Z6746 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z618,(R Z4248 u124 124),(R Z7248 u82 82),Z618⟩,⟨(R (R Z1442 u90 90) u124 124),Z5127,Z7852,(R (R Z1442 u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6058,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3222,(R Z6829 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z754 79),(R Z4704 u124 124),(R Z7490 u88 88),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),Z5287,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2518 49),(R Z6227 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z6948 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3735,(R Z7089 u88 88),(R u36 Z160 36)⟩,⟨(R u86 Z1058 86),Z4882,Z7629,(R u86 Z1058 86)⟩,⟨Z1936,(R (R Z5678 u102 102) u124 124),Z1936,Z1936⟩,⟨(R Z2776 u22 22),Z6631,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4020,(R (R Z7174 u82 82) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1302 26),(R (R Z5021 u76 76) u102 102),Z7740,(R u26 Z1302 26)⟩,⟨(R u44 Z2140 44),(R Z5840 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3061 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,(R Z4364 u124 124),(R Z7274 u82 82),Z688⟩,⟨Z1492,(R (R Z5163 u102 102) u124 124),Z1492,Z1492⟩,⟨Z2331,(R Z6102 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R Z6848 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4748 u76 76) u120 120),(R Z7519 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5431,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R Z6359 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z6971,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7007,(R u1 Z12 1)⟩,⟨Z961,(R Z4782 u124 124),(R Z7561 u88 88),Z961⟩,⟨(R u36 Z1819 36),(R Z5461 u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2597 49),Z6438,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3823,Z7112,(R Z270 u22 22)⟩,⟨Z1174,(R (R Z4912 u76 76) u102 102),Z7660,Z1174⟩,⟨Z2010,(R Z5736 u124 124),Z2010,Z2010⟩,⟨Z2878,Z6711,Z2878,Z2878⟩⟩,⟨⟨(R u26 Z471 26),(R Z4092 u76 76),(R (R Z7205 u82 82) u88 88),(R u26 Z471 26)⟩,⟨Z1376,(R (R Z5048 u76 76) u120 120),Z7774,Z1376⟩,⟨Z2170,(R (R Z5974 u68 68) u88 88),Z2170,Z2170⟩,⟨(R u127 Z3163 127),(R (R Z6795 u68 68) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z716,Z4528,Z7321,Z716⟩,⟨(R u86 Z1534 86),(R Z5213 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2368,Z6154,Z2368,Z2368⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6882 u68 68),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z7036,(R u65 Z34 65)⟩,⟨Z980,(R Z4835 u120 120),Z7586,Z980⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5508 u124 124),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2667 36),Z6523,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7130,(R u15 Z315 15)⟩,⟨(R Z1203 u22 22),(R Z4953 u76 76),Z7688,(R Z1203 u22 22)⟩,⟨(R u36 Z2042 36),(R Z5796 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2952 113),(R Z6732 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4178 u120 120),(R Z7228 u82 82),(R u15 Z531 15)⟩,⟨(R u26 Z1405 26),Z5090,Z7827,(R u26 Z1405 26)⟩,⟨Z2235,(R Z6025 u68 68),Z2235,Z2235⟩,⟨Z3210,(R Z6815 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4616 u102 102) u124 124),Z7413,(R u15 Z737 15)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u112 Z2494 112),(R Z6198 u82 82),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3378,(R Z6904 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,Z7057,(R u1 Z90 1)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4858,Z7606,(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z1922 u102 102),(R Z5644 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6591,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z365,(R Z3974 u76 76),Z7157,Z365⟩,⟨(R u26 Z1290 26),(R (R Z4993 u76 76) u102 102),Z7717,(R u26 Z1290 26)⟩,⟨Z2116,Z5818,Z2116,Z2116⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R (R Z6750 u68 68) u82 82) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4326,(R Z7254 u82 82),(R u15 Z634 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5136 u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R (R u44 Z2265 44) u48 48),Z6070,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3226,(R Z6835 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z761 15),(R Z4732 u124 124),(R Z7498 u88 88),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5293,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6294 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z6952 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,(R Z7094 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1111 86),(R Z4887 u124 124),Z7633,(R u86 Z1111 86)⟩,⟨Z1940,Z5692,Z1940,Z1940⟩,⟨(R u86 Z2788 86),Z6647,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4028,(R Z7178 u82 82),(R (R Z405 u68 68) u88 88)⟩,⟨(R u26 Z1306 26),(R (R (R Z5026 u76 76) u102 102) u120 120),Z7746,(R u26 Z1306 26)⟩,⟨Z2144,(R (R Z5850 u120 120) u124 124),Z2144,Z2144⟩,⟨(R u44 Z3079 44),(R Z6769 u68 68),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z692,Z4428,(R Z7280 u82 82),Z692⟩,⟨Z1497,(R Z5169 u120 120),Z1497,Z1497⟩,⟨Z2341,(R Z6114 u88 88),Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R Z6853 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4753,(R Z7523 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),Z5437,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),(R Z6375 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,Z6978,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7014,(R u65 Z21 65)⟩,⟨Z967,Z4802,(R Z7565 u88 88),Z967⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5478 u102 102) u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2622 113),Z6447,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z275,Z3829,Z7117,Z275⟩,⟨(R Z1180 u88 88),(R (R Z4919 u76 76) u124 124),Z7666,(R Z1180 u88 88)⟩,⟨(R Z2024 u111 111),(R Z5741 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2883,(R Z6718 u68 68),Z2883,Z2883⟩⟩,⟨⟨Z481,(R Z4104 u76 76),(R (R Z7213 u82 82) u88 88),Z481⟩,⟨Z1389,(R (R Z5055 u76 76) u120 120),Z7792,Z1389⟩,⟨Z2180,(R Z5983 u68 68),Z2180,Z2180⟩,⟨Z3175,(R (R Z6799 u68 68) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z720,(R Z4544 u120 120),Z7350,Z720⟩,⟨(R u86 Z1541 86),Z5221,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u112 Z2375 112),Z6162,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z7040 u82 82),(R u1 Z38 1)⟩,⟨Z984,(R Z4840 u102 102),Z7590,Z984⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R (R Z2696 u100 100) u120 120),Z6539,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,Z7135,(R u79 Z331 79)⟩,⟨(R u26 Z1236 26),(R Z4959 u76 76),Z7694,(R u26 Z1236 26)⟩,⟨(R u112 Z2065 112),(R Z5801 u102 102),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2958 113),(R Z6736 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4196,(R Z7236 u82 82),(R u79 Z556 79)⟩,⟨(R u26 Z1409 26),Z5097,Z7831,(R u26 Z1409 26)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6031,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3214,(R Z6819 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z743 79),Z4652,Z7444,(R u79 Z743 79)⟩,⟨Z1629,Z5267,Z1629,Z1629⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6207 u82 82),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3395,(R Z6909 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,Z7071,(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),(R Z4871 u102 102),Z7612,(R Z1044 u22 22)⟩,⟨Z1928,(R Z5654 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2743 113),Z6607,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z372,Z3990,Z7162,Z372⟩,⟨(R u26 Z1294 26),(R Z5001 u76 76),Z7730,(R u26 Z1294 26)⟩,⟨Z2131,(R Z5825 u120 120),Z2131,Z2131⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z6754 u68 68) u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4340,(R Z7262 u82 82),(R u79 Z648 79)⟩,⟨Z1470,(R Z5145 u120 120),Z1470,Z1470⟩,⟨Z2317,Z6086,Z2317,Z2317⟩,⟨(R u63 Z3232 63),(R Z6839 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4738 u76 76),(R Z7503 u88 88),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5300 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z6334,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z6957 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3763,Z7098,(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4892 u124 124),Z7641,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z1944,(R Z5706 u120 120),Z1944,Z1944⟩,⟨(R u63 Z2814 63),Z6667,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4042 u124 124),(R Z7185 u82 82),(R u1 Z415 1)⟩,⟨(R u26 Z1310 26),(R Z5031 u76 76),Z7752,(R u26 Z1310 26)⟩,⟨(R u44 Z2148 44),(R Z5855 u124 124),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3091 44),(R Z6776 u68 68),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z696,(R Z4464 u124 124),(R Z7289 u82 82),Z696⟩,⟨Z1503,(R Z5176 u124 124),Z1503,Z1503⟩,⟨(R Z2345 u111 111),Z6122,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3254 127),(R Z6860 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z927,(R Z4759 u102 102),(R Z7528 u88 88),Z927⟩,⟨(R u36 Z1774 36),Z5442,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2548 49),(R Z6394 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,Z6983,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7020,(R u65 Z25 65)⟩,⟨Z972,Z4808,Z7569,Z972⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5491 u120 120),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2633 113),Z6478,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3842,Z7121,(R u86 Z287 86)⟩,⟨Z1189,(R (R Z4928 u76 76) u102 102),Z7672,Z1189⟩,⟨(R Z2029 u111 111),(R Z5751 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2920 49),(R Z6722 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4120 u76 76),(R Z7217 u82 82),(R Z507 u76 76)⟩,⟨Z1394,Z5062,Z7801,Z1394⟩,⟨(R Z2184 u108 108),(R Z5995 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3197,(R (R Z6805 u68 68) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z726 15),Z4552,Z7361,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5245 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2381,(R Z6175 u82 82),Z2381,Z2381⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7044 u82 82),(R u1 Z42 1)⟩,⟨Z988,(R Z4847 u124 124),Z7595,Z988⟩,⟨Z1894,(R Z5619 u102 102),Z1894,Z1894⟩,⟨Z2700,Z6559,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3878,Z7146,(R u79 Z341 79)⟩,⟨Z1277,(R Z4965 u76 76),Z7698,Z1277⟩,⟨Z2105,(R Z5806 u102 102),Z2105,Z2105⟩,⟨(R u26 Z2978 26),(R Z6740 u68 68),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u44 Z580 44),Z4232,(R Z7241 u82 82),(R u44 Z580 44)⟩,⟨Z1413,Z5116,Z7842,Z1413⟩,⟨(R u44 Z2246 44),(R Z6046 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3218,(R Z6825 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z748 79),Z4676,Z7471,(R u79 Z748 79)⟩,⟨Z1645,(R (R Z5282 u102 102) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2510 49),(R Z6219 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R Z6915 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R Z7083 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),Z4876,Z7617,(R u86 Z1051 86)⟩,⟨Z1932,Z5662,Z1932,Z1932⟩,⟨Z2753,Z6619,Z2753,Z2753⟩⟩,⟨⟨Z378,Z4004,Z7170,Z378⟩,⟨(R u26 Z1298 26),(R Z5007 u76 76),Z7734,(R u26 Z1298 26)⟩,⟨Z2136,(R Z5830 u124 124),Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R (R Z6758 u68 68) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4352,(R Z7269 u82 82),(R u79 Z659 79)⟩,⟨Z1480,(R Z5158 u102 102),Z1480,Z1480⟩,⟨Z2327,Z6094,Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z6844 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4743 u76 76),(R Z7510 u88 88),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1723 36),Z5306,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2535 113),(R Z6351 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z6967,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3773,Z7104,(R u65 Z233 65)⟩,⟨Z1129,Z4897,Z7645,Z1129⟩,⟨Z1977,(R Z5719 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6694,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4052 u76 76),(R Z7190 u82 82),(R u65 Z440 65)⟩,⟨Z1362,(R Z5037 u76 76),Z7758,Z1362⟩,⟨(R u44 Z2152 44),(R Z5862 u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3127 63),(R Z6783 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z705,Z4488,(R Z7307 u88 88),Z705⟩,⟨Z1510,(R Z5181 u124 124),Z1510,Z1510⟩,⟨Z2354,Z6131,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z6866 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z940,(R Z4765 u120 120),(R Z7535 u88 88),Z940⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨(R u113 Z2568 113),Z6403,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3546,Z6992,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z6999,(R u1 Z4 1)⟩,⟨Z951,(R Z4775 u102 102),(R Z7550 u88 88),Z951⟩,⟨(R Z1814 u100 100),Z5457,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2575 113),Z6423,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z247,Z3814,Z7109,Z247⟩,⟨Z1167,(R Z4906 u76 76),Z7651,Z1167⟩,⟨Z2006,(R Z5730 u124 124),Z2006,Z2006⟩,⟨Z2871,Z6706,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z450 65),(R Z4080 u76 76),(R (R Z7202 u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5044 u76 76) u120 120),Z7767,Z1370⟩,⟨Z2167,(R Z5959 u68 68),Z2167,Z2167⟩,⟨(R u127 Z3153 127),(R Z6792 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z712,(R Z4518 u102 102),(R Z7316 u88 88),Z712⟩,⟨(R u86 Z1528 86),(R Z5192 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2365,Z6143,Z2365,Z2365⟩,⟨(R u63 Z3269 63),(R Z6879 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7033,(R u65 Z30 65)⟩,⟨Z977,(R Z4829 u102 102),Z7577,Z977⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5501 u124 124),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u36 Z2664 36),Z6503,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,Z7127,(R u15 Z308 15)⟩,⟨Z1200,(R (R Z4934 u76 76) u120 120),Z7685,Z1200⟩,⟨(R u36 Z2036 36),(R (R Z5793 u102 102) u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),(R Z6729 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z4148,(R Z7225 u82 82),Z512⟩,⟨Z1400,(R Z5071 u124 124),Z7817,Z1400⟩,⟨(R u44 Z2191 44),(R Z6018 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3203,(R Z6811 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z732 15),(R Z4600 u102 102),Z7397,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5256 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6191 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R Z7051 u82 82),(R u65 Z68 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4854,Z7602,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1918 u102 102),(R Z5629 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6579,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3883,Z7154,Z353⟩,⟨(R Z1286 u90 90),(R (R Z4988 u76 76) u120 120),Z7709,(R Z1286 u90 90)⟩,⟨Z2112,(R (R Z5815 u102 102) u120 120),Z2112,Z2112⟩,⟨Z2997,(R Z6747 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z621 15),Z4252,(R Z7249 u82 82),(R u15 Z621 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5129 u102 102),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6063,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3223,(R Z6830 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4708,(R Z7491 u88 88),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1657 u88 88),(R Z5289 u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2524 49),(R Z6230 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z6949 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3738,(R Z7091 u88 88),(R u36 Z161 36)⟩,⟨Z1063,Z4883,Z7630,Z1063⟩,⟨Z1937,(R Z5679 u102 102),Z1937,Z1937⟩,⟨(R Z2777 u22 22),Z6638,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4022,(R Z7175 u82 82),(R (R Z402 u68 68) u88 88)⟩,⟨(R u26 Z1303 26),(R (R Z5022 u76 76) u102 102),Z7741,(R u26 Z1303 26)⟩,⟨Z2141,(R Z5841 u124 124),Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4366,(R Z7275 u82 82),Z689⟩,⟨Z1494,(R Z5164 u102 102),Z1494,Z1494⟩,⟨Z2338,(R Z6103 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R Z6849 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4749 u76 76) u124 124),(R Z7520 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5432,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,(R Z6363 u88 88),Z2541,Z2541⟩,⟨Z3500,Z6972,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z7009,(R u1 Z18 1)⟩,⟨Z964,Z4783,(R Z7562 u88 88),Z964⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5462 u124 124),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2598 49),Z6442,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3826,Z7114,(R Z271 u22 22)⟩,⟨(R Z1176 u88 88),(R Z4914 u76 76),Z7663,(R Z1176 u88 88)⟩,⟨Z2013,Z5737,Z2013,Z2013⟩,⟨Z2880,(R Z6713 u68 68),Z2880,Z2880⟩⟩,⟨⟨Z472,(R Z4096 u76 76),(R (R Z7208 u82 82) u88 88),Z472⟩,⟨Z1381,(R (R Z5049 u76 76) u124 124),Z7778,Z1381⟩,⟨Z2171,(R (R Z5975 u68 68) u88 88),Z2171,Z2171⟩,⟨(R u127 Z3164 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z717,Z4532,Z7322,Z717⟩,⟨(R u86 Z1535 86),Z5215,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2369 u48 48),Z6155,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3294 127),(R Z6883 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7037 u82 82),Z35⟩,⟨Z981,(R Z4836 u124 124),Z7587,Z981⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5589 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2669,Z6531,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z318 15),Z3866,Z7131,(R u15 Z318 15)⟩,⟨(R Z1204 u22 22),(R Z4954 u76 76),Z7690,(R Z1204 u22 22)⟩,⟨(R u36 Z2043 36),(R Z5797 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2953 113),(R Z6733 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4184 u124 124),(R Z7229 u82 82),(R u79 Z550 79)⟩,⟨(R u26 Z1406 26),Z5091,Z7828,(R u26 Z1406 26)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6026 u68 68),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3211,(R Z6816 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z739 15),Z4628,Z7422,(R u15 Z739 15)⟩,⟨Z1617,Z5263,Z1617,Z1617⟩,⟨(R u112 Z2495 112),(R Z6199 u82 82),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3380,(R Z6905 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z7058,(R u1 Z91 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4868 u102 102),Z7608,(R (R Z1021 u68 68) u88 88)⟩,⟨Z1923,(R (R Z5650 u120 120) u124 124),Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6599,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z366,(R Z3976 u76 76),Z7159,Z366⟩,⟨(R u26 Z1291 26),(R Z4995 u76 76),Z7722,(R u26 Z1291 26)⟩,⟨Z2121,(R Z5821 u124 124),Z2121,Z2121⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6751 u68 68) u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4328,(R Z7255 u82 82),(R u79 Z645 79)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨Z2295,Z6071,Z2295,Z2295⟩,⟨Z3227,(R Z6836 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z763 15),(R Z4733 u76 76),(R Z7500 u88 88),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5295 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6311,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z6953 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,Z7095,(R u1 Z201 1)⟩,⟨(R u86 Z1112 86),Z4888,Z7635,(R u86 Z1112 86)⟩,⟨Z1941,(R Z5699 u120 120),Z1941,Z1941⟩,⟨(R u86 Z2797 86),Z6651,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z406,Z4032,(R Z7179 u82 82),Z406⟩,⟨(R u26 Z1307 26),(R (R (R Z5027 u76 76) u102 102) u124 124),Z7747,(R u26 Z1307 26)⟩,⟨Z2145,(R Z5851 u120 120),Z2145,Z2145⟩,⟨(R u44 Z3085 44),(R Z6770 u68 68),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z693,Z4444,(R Z7282 u82 82),Z693⟩,⟨Z1499,(R Z5170 u124 124),Z1499,Z1499⟩,⟨(R Z2342 u111 111),(R Z6115 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3250 127),(R Z6854 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4755,(R Z7524 u88 88),(R Z887 u22 22)⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R u49 Z2545 49),(R Z6379 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,Z6979,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,Z7015,(R u65 Z22 65)⟩,⟨Z969,(R Z4804 u102 102),(R Z7566 u88 88),Z969⟩,⟨(R u36 Z1824 36),(R (R Z5479 u102 102) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2623 113),Z6454,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3830,Z7118,(R u86 Z276 86)⟩,⟨Z1181,(R Z4922 u76 76),Z7669,Z1181⟩,⟨(R Z2025 u111 111),(R Z5744 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2884,(R Z6719 u68 68),Z2884,Z2884⟩⟩,⟨⟨Z492,(R (R Z4112 u76 76) u120 120),(R (R Z7214 u82 82) u88 88),Z492⟩,⟨Z1390,(R (R Z5056 u76 76) u124 124),Z7794,Z1390⟩,⟨Z2181,(R Z5990 u68 68),Z2181,Z2181⟩,⟨Z3177,(R (R Z6802 u68 68) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z721,(R Z4545 u124 124),Z7353,Z721⟩,⟨Z1542,Z5236,Z1542,Z1542⟩,⟨(R u112 Z2377 112),Z6163,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R Z7041 u82 82),(R u1 Z39 1)⟩,⟨Z985,Z4842,Z7591,Z985⟩,⟨Z1873,(R Z5605 u120 120),Z1873,Z1873⟩,⟨(R (R Z2697 u100 100) u124 124),Z6543,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,Z7136,(R u79 Z334 79)⟩,⟨Z1261,(R Z4960 u76 76),Z7695,Z1261⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5802 u102 102),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2961,(R Z6737 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z4206,(R Z7237 u82 82),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),(R Z5099 u120 120),Z7832,(R u26 Z1410 26)⟩,⟨(R Z2241 u111 111),(R Z6034 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3215,(R Z6820 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z744 79),Z4656,Z7450,(R u79 Z744 79)⟩,⟨Z1630,(R Z5277 u102 102),Z1630,Z1630⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6210 u82 82),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3397,(R Z6910 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z7080,(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R Z4873 u102 102) u120 120),Z7614,(R Z1046 u22 22)⟩,⟨Z1929,Z5656,Z1929,Z1929⟩,⟨(R u113 Z2744 113),Z6614,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z375,Z3992,Z7167,Z375⟩,⟨(R u26 Z1295 26),(R (R Z5003 u76 76) u102 102),Z7731,(R u26 Z1295 26)⟩,⟨Z2133,(R Z5826 u124 124),Z2133,Z2133⟩,⟨Z3018,(R (R Z6755 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z4346,(R Z7263 u82 82),(R u79 Z656 79)⟩,⟨Z1471,(R Z5146 u124 124),Z1471,Z1471⟩,⟨Z2318,Z6087,Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z6840 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4739 u76 76),(R Z7505 u88 88),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5301 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z6335,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,Z6960,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3765,Z7099,(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4893,Z7642,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z1945,(R Z5707 u124 124),Z1945,Z1945⟩,⟨(R u63 Z2815 63),Z6671,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4044 u124 124),(R Z7186 u82 82),(R u1 Z426 1)⟩,⟨(R u26 Z1311 26),(R (R Z5033 u76 76) u120 120),Z7753,(R u26 Z1311 26)⟩,⟨(R u44 Z2149 44),Z5856,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3093,(R Z6777 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z697,Z4468,(R Z7290 u82 82),Z697⟩,⟨Z1504,Z5177,Z1504,Z1504⟩,⟨(R Z2347 u111 111),Z6123,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3256 127),(R Z6861 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z936,Z4761,(R Z7529 u88 88),Z936⟩,⟨Z1782,Z5443,Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R Z6398 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z6985,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z7021,(R u65 Z26 65)⟩,⟨Z973,(R Z4810 u120 120),Z7571,Z973⟩,⟨(R u36 Z1828 36),(R Z5492 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2634 113),Z6483,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3847,Z7122,(R u86 Z290 86)⟩,⟨Z1190,(R Z4929 u76 76),Z7677,Z1190⟩,⟨Z2030,(R Z5752 u124 124),Z2030,Z2030⟩,⟨(R u49 Z2921 49),(R Z6723 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4122,(R Z7218 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),(R Z5064 u102 102),Z7812,(R u26 Z1395 26)⟩,⟨(R Z2185 u108 108),(R Z5999 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3198,(R Z6806 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z727 15),(R Z4592 u102 102),Z7367,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5247,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u112 Z2386 112),(R (R Z6178 u82 82) u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,Z6894,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R Z7045 u82 82),(R u1 Z43 1)⟩,⟨Z989,Z4848,Z7596,Z989⟩,⟨Z1896,(R Z5620 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2701 49),Z6563,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,Z7149,(R u79 Z343 79)⟩,⟨Z1280,(R Z4980 u76 76),Z7702,Z1280⟩,⟨Z2107,(R (R Z5808 u102 102) u120 120),Z2107,Z2107⟩,⟨(R u26 Z2980 26),(R Z6741 u68 68),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4242 u120 120),(R Z7244 u82 82),(R u44 Z581 44)⟩,⟨Z1414,(R Z5118 u102 102),Z7849,Z1414⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6047 u88 88),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3219,(R Z6826 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z749 79),(R Z4684 u120 120),Z7485,(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),(R (R Z5283 u102 102) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2511 49),(R Z6222 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,(R Z6916 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3726,(R Z7084 u88 88),(R Z139 u68 68)⟩,⟨(R u86 Z1052 86),Z4877,Z7620,(R u86 Z1052 86)⟩,⟨Z1933,(R Z5674 u102 102),Z1933,Z1933⟩,⟨Z2764,Z6622,Z2764,Z2764⟩⟩,⟨⟨Z379,Z4006,Z7171,Z379⟩,⟨(R u26 Z1299 26),(R (R Z5009 u76 76) u120 120),Z7737,(R u26 Z1299 26)⟩,⟨(R u44 Z2137 44),Z5831,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3037 63),(R (R Z6760 u68 68) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4358 u120 120),(R Z7270 u82 82),(R u79 Z660 79)⟩,⟨Z1482,(R Z5159 u102 102),Z1482,Z1482⟩,⟨Z2328,Z6095,Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R Z6845 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4744 u76 76),(R Z7511 u88 88),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1725 36),(R (R Z5310 u120 120) u124 124),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2536 113),(R Z6354 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z6968,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3774,Z7105,(R u65 Z237 65)⟩,⟨Z1130,(R (R Z4901 u120 120) u124 124),Z7646,Z1130⟩,⟨Z1978,(R (R Z5722 u102 102) u120 120),Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6695,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4054 u76 76),(R Z7193 u82 82),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5039 u76 76) u120 120),Z7763,Z1363⟩,⟨Z2153,(R Z5868 u124 124),Z2153,Z2153⟩,⟨(R u63 Z3128 63),(R Z6784 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,Z4492,(R Z7308 u88 88),Z706⟩,⟨(R u26 Z1512 26),Z5182,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2355,Z6134,Z2355,Z2355⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6867 u68 68),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z941,(R Z4766 u124 124),(R Z7536 u88 88),Z941⟩,⟨Z1808,(R Z5451 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6406,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3547,Z6993,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7000,(R u1 Z6 1)⟩,⟨Z952,Z4777,(R Z7553 u88 88),Z952⟩,⟨(R Z1815 u100 100),Z5458,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2593 u82 82),Z6434,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z262,Z3816,Z7110,Z262⟩,⟨Z1168,(R Z4908 u76 76),Z7657,Z1168⟩,⟨Z2007,Z5732,Z2007,Z2007⟩,⟨Z2872,Z6707,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4086 u76 76) u102 102),(R (R Z7203 u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5045 u76 76) u124 124),Z7768,Z1371⟩,⟨Z2168,(R (R Z5962 u68 68) u82 82),Z2168,Z2168⟩,⟨(R u127 Z3154 127),(R (R Z6793 u68 68) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z714,(R Z4520 u102 102),(R Z7317 u88 88),Z714⟩,⟨Z1529,Z5210,Z1529,Z1529⟩,⟨Z2366,Z6146,Z2366,Z2366⟩,⟨(R u63 Z3271 63),(R Z6880 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7034,(R u65 Z31 65)⟩,⟨Z978,Z4831,Z7578,Z978⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5506 u120 120) u124 124),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2665,Z6507,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z309 15),Z3861,Z7128,(R u15 Z309 15)⟩,⟨Z1201,(R (R Z4935 u76 76) u124 124),Z7686,Z1201⟩,⟨(R u36 Z2037 36),(R (R Z5794 u102 102) u124 124),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),(R Z6730 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4164,(R Z7226 u82 82),(R u15 Z518 15)⟩,⟨Z1401,Z5072,Z7820,Z1401⟩,⟨Z2229,(R Z6019 u68 68),Z2229,Z2229⟩,⟨Z3208,(R Z6812 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z734 15),(R Z4604 u102 102),(R Z7399 u88 88),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5259 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,(R Z6901 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7052 u82 82),(R u65 Z70 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4856 u120 120),Z7604,(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5635 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z6587,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z356,Z3884,Z7155,Z356⟩,⟨Z1287,(R (R Z4989 u76 76) u124 124),Z7711,Z1287⟩,⟨Z2113,(R (R Z5816 u102 102) u124 124),Z2113,Z2113⟩,⟨Z3008,(R (R Z6748 u68 68) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z622 15),Z4318,(R Z7250 u82 82),(R u15 Z622 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5131,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u44 Z2258 44),Z6067,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3224,(R Z6831 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4722 u120 120) u124 124),(R Z7495 u88 88),(R u15 Z759 15)⟩,⟨Z1659,(R Z5290 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2525 113),(R Z6231 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R Z6950 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z162,Z3739,(R Z7092 u88 88),Z162⟩,⟨Z1075,Z4884,Z7631,Z1075⟩,⟨Z1938,(R Z5690 u120 120),Z1938,Z1938⟩,⟨(R Z2778 u22 22),Z6639,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z403 u88 88),Z4024,(R Z7176 u82 82),(R Z403 u88 88)⟩,⟨(R u26 Z1304 26),(R (R Z5023 u76 76) u102 102),Z7744,(R u26 Z1304 26)⟩,⟨Z2142,Z5842,Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z6767 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4368,(R Z7276 u82 82),Z690⟩,⟨Z1495,Z5165,Z1495,Z1495⟩,⟨Z2339,Z6107,Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R Z6850 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4750 u76 76),(R Z7521 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5434 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),(R Z6370 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,Z6974,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z7012,(R u65 Z19 65)⟩,⟨Z965,Z4800,(R Z7563 u88 88),Z965⟩,⟨(R u36 Z1821 36),Z5463,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2610 49),Z6445,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3827,Z7115,(R Z272 u22 22)⟩,⟨(R Z1177 u88 88),(R Z4916 u76 76),Z7664,(R Z1177 u88 88)⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨Z2881,(R (R Z6714 u68 68) u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u26 Z475 26),(R Z4098 u76 76),(R (R Z7211 u82 82) u88 88),(R u26 Z475 26)⟩,⟨Z1382,(R Z5050 u76 76),Z7779,Z1382⟩,⟨Z2172,(R Z5978 u68 68),Z2172,Z2172⟩,⟨(R u127 Z3165 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z718,Z4536,Z7331,Z718⟩,⟨Z1536,(R Z5219 u120 120),Z1536,Z1536⟩,⟨(R Z2370 u48 48),Z6158,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6884 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7038 u82 82),(R u1 Z36 1)⟩,⟨Z982,Z4837,Z7588,Z982⟩,⟨(R u36 Z1837 36),(R Z5599 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R (R Z2694 u100 100) u120 120) u124 124),Z6534,(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,Z7133,(R u15 Z320 15)⟩,⟨(R Z1205 u22 22),(R Z4955 u76 76),Z7691,(R Z1205 u22 22)⟩,⟨Z2046,(R (R Z5799 u102 102) u120 120),Z2046,Z2046⟩,⟨(R u113 Z2955 113),(R (R Z6734 u68 68) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4188,(R Z7231 u82 82),(R u79 Z551 79)⟩,⟨(R u26 Z1407 26),(R Z5093 u102 102),Z7829,(R u26 Z1407 26)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6027 u68 68),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3212,(R Z6817 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z741 15),(R Z4644 u124 124),Z7433,(R u15 Z741 15)⟩,⟨Z1627,(R Z5265 u120 120),Z1627,Z1627⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z6202 u82 82),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3392,(R Z6906 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,Z7069,(R u1 Z92 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4869 u102 102),Z7609,(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1925,(R Z5651 u120 120),Z1925,Z1925⟩,⟨(R u113 Z2738 113),Z6602,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z369,Z3980,Z7160,Z369⟩,⟨(R u26 Z1292 26),(R (R Z4999 u76 76) u120 120),Z7727,(R u26 Z1292 26)⟩,⟨Z2125,Z5822,Z2125,Z2125⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z6752 u68 68) u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4334 u102 102),(R Z7256 u82 82),(R u79 Z646 79)⟩,⟨Z1468,(R Z5139 u102 102),Z1468,Z1468⟩,⟨Z2300,Z6075,Z2300,Z2300⟩,⟨Z3228,(R Z6837 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z764 15),(R Z4734 u76 76),(R Z7501 u88 88),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5296 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z6323,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R Z6955 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3747,Z7096,(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),Z4889,Z7636,(R u86 Z1122 86)⟩,⟨Z1942,(R Z5700 u124 124),Z1942,Z1942⟩,⟨(R (R Z2800 u102 102) u120 120),Z6659,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4038 u120 120),(R Z7181 u82 82),(R u1 Z408 1)⟩,⟨(R u26 Z1308 26),(R (R Z5028 u76 76) u102 102),Z7750,(R u26 Z1308 26)⟩,⟨Z2146,(R Z5852 u124 124),Z2146,Z2146⟩,⟨(R u44 Z3087 44),(R Z6772 u68 68),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z694,(R Z4458 u120 120),(R Z7287 u82 82),Z694⟩,⟨Z1500,Z5172,Z1500,Z1500⟩,⟨(R Z2343 u111 111),Z6118,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3252 127),(R Z6855 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z917,Z4756,(R Z7525 u88 88),Z917⟩,⟨(R u36 Z1770 36),(R Z5440 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2546 49),(R Z6386 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,Z6980,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7018,(R u65 Z23 65)⟩,⟨Z970,Z4806,Z7567,Z970⟩,⟨(R u36 Z1825 36),(R Z5480 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2624 113),Z6455,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3831,Z7119,(R u86 Z281 86)⟩,⟨Z1187,(R Z4925 u76 76),Z7670,Z1187⟩,⟨(R Z2027 u111 111),(R Z5745 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2885,(R Z6720 u68 68),Z2885,Z2885⟩⟩,⟨⟨Z503,(R (R Z4114 u76 76) u124 124),(R Z7215 u82 82),Z503⟩,⟨Z1392,Z5058,Z7795,Z1392⟩,⟨Z2182,(R Z5991 u68 68),Z2182,Z2182⟩,⟨Z3194,(R (R Z6803 u68 68) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z722,(R Z4546 u124 124),Z7355,Z722⟩,⟨(R u86 Z1546 86),(R Z5238 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u112 Z2378 112),Z6166,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,Z6890,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R Z7042 u82 82),(R u1 Z40 1)⟩,⟨Z986,Z4844,Z7593,Z986⟩,⟨Z1892,(R Z5606 u124 124),Z1892,Z1892⟩,⟨(R (R (R Z2698 u100 100) u120 120) u124 124),Z6547,(R (R (R Z2698 u100 100) u120 120) u124 124),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z3876,Z7142,(R u79 Z335 79)⟩,⟨Z1273,(R (R Z4963 u76 76) u120 120),Z7696,Z1273⟩,⟨Z2083,(R (R Z5804 u102 102) u120 120),Z2083,Z2083⟩,⟨Z2965,(R Z6738 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z4210,(R Z7238 u82 82),(R Z562 u76 76)⟩,⟨Z1411,(R Z5100 u124 124),Z7839,Z1411⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6035 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3216,(R Z6821 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),(R Z4668 u124 124),Z7458,(R u79 Z745 79)⟩,⟨Z1631,(R Z5278 u102 102),Z1631,Z1631⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6211 u82 82),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3399,(R Z6913 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z7081,(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R Z4874 u102 102) u124 124),Z7615,(R Z1048 u22 22)⟩,⟨Z1930,(R Z5660 u120 120),Z1930,Z1930⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z376,Z3998,Z7168,Z376⟩,⟨(R u26 Z1296 26),(R Z5005 u76 76),Z7732,(R u26 Z1296 26)⟩,⟨Z2134,Z5827,Z2134,Z2134⟩,⟨(R u63 Z3019 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4348,(R Z7264 u82 82),(R u79 Z657 79)⟩,⟨Z1478,Z5147,Z1478,Z1478⟩,⟨Z2319,Z6090,Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R Z6841 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4740 u76 76),(R Z7508 u88 88),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5304 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),Z6347,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z6961,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3769,Z7100,(R u65 Z227 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4895 u120 120),Z7643,(R u86 (R Z1127 u82 82) 86)⟩,⟨Z1948,(R Z5717 u102 102),Z1948,Z1948⟩,⟨(R u63 Z2826 63),Z6690,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4046,(R Z7187 u82 82),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5034 u76 76) u124 124),Z7755,Z1341⟩,⟨(R u44 Z2150 44),(R (R Z5860 u120 120) u124 124),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3124,(R Z6778 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z702,Z4472,(R Z7291 u82 82),Z702⟩,⟨(R u26 Z1506 26),Z5178,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2348,Z6126,Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z6862 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z938,Z4762,(R Z7530 u88 88),Z938⟩,⟨Z1784,(R Z5445 u102 102),Z1784,Z1784⟩,⟨(R u49 Z2550 49),(R Z6399 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3543,Z6986,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7026,(R u65 Z27 65)⟩,⟨Z974,(R Z4811 u124 124),Z7574,Z974⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5496 u120 120),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2635 113),Z6490,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3854,Z7124,(R Z295 u102 102)⟩,⟨Z1191,(R Z4930 u76 76),Z7682,Z1191⟩,⟨(R u36 Z2031 36),(R Z5789 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2926 49),(R Z6724 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4130,(R Z7219 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),Z5065,Z7813,(R u26 Z1396 26)⟩,⟨(R Z2186 u108 108),(R Z6003 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3199,(R Z6808 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z728 15),(R Z4593 u102 102),Z7380,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5250,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u112 Z2387 112),(R (R Z6179 u82 82) u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,Z6895,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R Z7046 u82 82),(R u1 Z44 1)⟩,⟨Z990,(R Z4850 u102 102),Z7597,Z990⟩,⟨Z1897,(R (R Z5622 u102 102) u120 120),Z1897,Z1897⟩,⟨(R u49 Z2705 49),Z6566,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,Z7150,(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R (R Z4982 u76 76) u102 102),Z7703,(R Z1282 u90 90)⟩,⟨Z2108,(R (R Z5809 u102 102) u124 124),Z2108,Z2108⟩,⟨(R u26 Z2981 26),(R Z6742 u68 68),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4244 u120 120),(R Z7245 u82 82),(R u44 Z585 44)⟩,⟨Z1425,(R Z5124 u120 120),Z7850,Z1425⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6050,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3220,(R Z6827 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),(R Z4688 u124 124),Z7488,(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),(R Z5284 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2514 49),(R Z6223 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,Z6931,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3729,(R Z7085 u88 88),Z158⟩,⟨(R u86 Z1053 86),Z4878,Z7622,(R u86 Z1053 86)⟩,⟨Z1934,(R Z5675 u102 102),Z1934,Z1934⟩,⟨Z2767,Z6623,Z2767,Z2767⟩⟩,⟨⟨Z383,Z4008,Z7172,Z383⟩,⟨(R u26 Z1300 26),(R (R Z5010 u76 76) u124 124),Z7738,(R u26 Z1300 26)⟩,⟨(R u44 Z2138 44),(R (R Z5835 u120 120) u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3056 127),(R (R Z6761 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4360 u120 120),(R Z7271 u82 82),Z669⟩,⟨Z1483,(R Z5160 u102 102),Z1483,Z1483⟩,⟨Z2329,Z6098,Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z6846 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4745 u76 76),(R Z7512 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,(R Z5311 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2537 113),(R Z6355 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z6969,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3794,Z7106,(R u65 Z238 65)⟩,⟨Z1136,(R Z4902 u120 120),Z7648,Z1136⟩,⟨Z2001,(R (R Z5723 u102 102) u124 124),Z2001,Z2001⟩,⟨(R u127 Z2850 127),Z6698,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4062 u76 76),(R Z7194 u82 82),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5040 u76 76) u124 124),Z7764,Z1364⟩,⟨Z2154,(R (R Z5872 u120 120) u124 124),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R Z6785 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z708,(R Z4506 u124 124),(R Z7309 u88 88),Z708⟩,⟨(R u26 Z1513 26),(R Z5185 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2356,Z6135,Z2356,Z2356⟩,⟨(R u63 Z3265 63),(R Z6868 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z948,Z4769,(R Z7542 u88 88),Z948⟩,⟨Z1809,(R Z5452 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2570 113),Z6410,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,Z6994,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,Z7006,(R u1 Z8 1)⟩,⟨Z960,(R Z4781 u120 120),(R Z7556 u88 88),Z960⟩,⟨Z1817,Z5459,Z1817,Z1817⟩,⟨Z2594,Z6435,Z2594,Z2594⟩⟩,⟨⟨(R Z268 u22 22),Z3817,Z7111,(R Z268 u22 22)⟩,⟨Z1171,(R Z4910 u76 76),Z7659,Z1171⟩,⟨Z2009,(R Z5735 u120 120),Z2009,Z2009⟩,⟨Z2875,Z6710,Z2875,Z2875⟩⟩,⟨⟨Z459,(R (R Z4088 u76 76) u102 102),(R (R Z7204 u82 82) u88 88),Z459⟩,⟨Z1375,(R Z5046 u76 76),Z7773,Z1375⟩,⟨Z2169,(R (R Z5963 u68 68) u82 82),Z2169,Z2169⟩,⟨(R u127 Z3162 127),(R (R Z6794 u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,Z4524,(R Z7319 u88 88),Z715⟩,⟨Z1530,Z5211,Z1530,Z1530⟩,⟨Z2367,Z6147,Z2367,Z2367⟩,⟨(R u63 Z3273 63),(R Z6881 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7035,(R u65 Z32 65)⟩,⟨Z979,Z4833,Z7585,Z979⟩,⟨(R u36 Z1834 36),(R Z5507 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2666 36),Z6519,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z314 15),Z3862,Z7129,(R u15 Z314 15)⟩,⟨Z1202,(R Z4936 u76 76),Z7687,Z1202⟩,⟨Z2040,(R Z5795 u102 102),Z2040,Z2040⟩,⟨(R u113 Z2947 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4168,(R Z7227 u82 82),(R u15 Z519 15)⟩,⟨Z1404,Z5089,Z7822,Z1404⟩,⟨Z2230,(R Z6023 u68 68),Z2230,Z2230⟩,⟨Z3209,(R Z6814 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4614 u102 102) u124 124),Z7412,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5261,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,(R Z6902 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3682,Z7056,(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4857 u124 124),Z7605,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5636 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6590,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z359,Z3886,Z7156,Z359⟩,⟨(R u26 Z1289 26),(R Z4990 u76 76),Z7715,(R u26 Z1289 26)⟩,⟨Z2115,Z5817,Z2115,Z2115⟩,⟨(R Z3012 u124 124),(R (R Z6749 u68 68) u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z630 15),Z4322,(R Z7253 u82 82),(R u15 Z630 15)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5135 u120 120),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6069,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3225,(R Z6832 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4724 u120 120) u124 124),(R Z7497 u88 88),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5291,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z6246,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R Z6951 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z194,Z3742,(R Z7093 u88 88),Z194⟩,⟨(R u86 Z1110 86),(R Z4886 u120 120),Z7632,(R u86 Z1110 86)⟩,⟨Z1939,(R Z5691 u124 124),Z1939,Z1939⟩,⟨(R Z2779 u22 22),Z6643,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4026,(R Z7177 u82 82),(R (R Z404 u68 68) u88 88)⟩,⟨(R u26 Z1305 26),(R (R Z5024 u76 76) u102 102),Z7745,(R u26 Z1305 26)⟩,⟨Z2143,(R Z5844 u120 120),Z2143,Z2143⟩,⟨(R Z3068 u124 124),(R Z6768 u68 68),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z691,Z4424,(R Z7277 u82 82),Z691⟩,⟨Z1496,Z5167,Z1496,Z1496⟩,⟨Z2340,Z6111,Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z6852 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4751,(R Z7522 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u100 100),Z5436,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6371 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3510,Z6975,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7013,(R u65 Z20 65)⟩,⟨Z966,Z4801,(R Z7564 u88 88),Z966⟩,⟨(R u36 Z1822 36),(R Z5473 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2621 113),Z6446,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3828,Z7116,(R Z273 u22 22)⟩,⟨(R Z1179 u88 88),(R (R Z4918 u76 76) u120 120),Z7665,(R Z1179 u88 88)⟩,⟨Z2019,(R Z5740 u120 120),Z2019,Z2019⟩,⟨Z2882,(R (R Z6717 u68 68) u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u26 Z478 26),(R Z4100 u76 76),(R (R Z7212 u82 82) u88 88),(R u26 Z478 26)⟩,⟨Z1388,(R (R (R Z5054 u76 76) u120 120) u124 124),Z7791,Z1388⟩,⟨Z2179,(R Z5982 u68 68),Z2179,Z2179⟩,⟨(R u127 Z3166 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z719,(R Z4542 u120 120),Z7340,Z719⟩,⟨(R u86 Z1540 86),(R Z5220 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2374 u48 48),Z6159,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3317,(R Z6887 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7039 u82 82) u88 88),(R u1 Z37 1)⟩,⟨Z983,Z4838,Z7589,Z983⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5601,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2695 u120 120) u124 124),Z6535,(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,Z7134,(R u79 Z328 79)⟩,⟨Z1235,(R (R Z4957 u76 76) u102 102),Z7693,Z1235⟩,⟨(R u36 Z2049 36),(R (R Z5800 u102 102) u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2956 113),(R Z6735 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4194,(R Z7235 u82 82),(R u79 Z555 79)⟩,⟨(R u26 Z1408 26),Z5095,Z7830,(R u26 Z1408 26)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6030,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3213,(R Z6818 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z742 79),Z4648,Z7440,(R u79 Z742 79)⟩,⟨Z1628,(R Z5266 u124 124),Z1628,Z1628⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6203 u82 82),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3393,(R Z6907 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7070,(R u1 Z104 1)⟩,⟨Z1023,(R Z4870 u102 102),Z7611,Z1023⟩,⟨Z1927,(R Z5652 u124 124),Z1927,Z1927⟩,⟨(R u113 Z2739 113),Z6603,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z370,Z3982,Z7161,Z370⟩,⟨(R u26 Z1293 26),(R (R Z5000 u76 76) u124 124),Z7728,(R u26 Z1293 26)⟩,⟨Z2130,Z5823,Z2130,Z2130⟩,⟨(R Z3016 u90 90),(R (R Z6753 u68 68) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4336 u102 102),(R Z7257 u82 82),(R u79 Z647 79)⟩,⟨Z1469,Z5141,Z1469,Z1469⟩,⟨Z2312,Z6079,Z2312,Z2312⟩,⟨Z3229,(R Z6838 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z766 15),(R Z4736 u76 76),(R Z7502 u88 88),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5297,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z6327,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R Z6956 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,Z7097,(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4891 u120 120),Z7640,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1943,(R (R Z5705 u120 120) u124 124),Z1943,Z1943⟩,⟨Z2806,Z6663,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),(R Z4040 u120 120),(R Z7184 u82 82),(R u1 Z414 1)⟩,⟨(R u26 Z1309 26),(R Z5029 u76 76),Z7751,(R u26 Z1309 26)⟩,⟨(R u44 Z2147 44),(R Z5854 u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3088 44),(R Z6775 u68 68),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z695,(R Z4462 u124 124),(R Z7288 u82 82),Z695⟩,⟨(R u26 Z1501 26),(R Z5175 u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2344 u111 111),Z6119,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3253 127),(R Z6859 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z922,Z4757,(R Z7527 u88 88),Z922⟩,⟨(R u36 Z1771 36),(R Z5441 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2547 49),(R Z6387 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z6981,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7019,(R u65 Z24 65)⟩,⟨Z971,Z4807,Z7568,Z971⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5488,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2632 113),Z6462,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3832,Z7120,(R u86 Z285 86)⟩,⟨Z1188,(R Z4926 u76 76),Z7671,Z1188⟩,⟨(R Z2028 u111 111),(R (R Z5750 u120 120) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2912,(R Z6721 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4116 u76 76) u124 124),(R Z7216 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1393,Z5061,Z7800,Z1393⟩,⟨(R Z2183 u108 108),(R Z5994 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3195,(R (R Z6804 u68 68) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z723,(R Z4548 u124 124),Z7359,Z723⟩,⟨(R Z1549 u90 90),(R Z5244 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2380,(R Z6174 u82 82),Z2380,Z2380⟩,⟨Z3324,Z6891,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R Z7043 u82 82),(R u1 Z41 1)⟩,⟨Z987,(R Z4846 u120 120),Z7594,Z987⟩,⟨Z1893,(R Z5618 u102 102),Z1893,Z1893⟩,⟨(R (R (R Z2699 u100 100) u120 120) u124 124),Z6555,(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z3877,Z7144,(R u79 Z340 79)⟩,⟨Z1274,(R (R Z4964 u76 76) u124 124),Z7697,Z1274⟩,⟨Z2104,(R (R Z5805 u102 102) u124 124),Z2104,Z2104⟩,⟨Z2977,(R Z6739 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u44 Z569 44),Z4212,(R Z7239 u82 82),(R u44 Z569 44)⟩,⟨Z1412,Z5101,Z7840,Z1412⟩,⟨(R u44 Z2245 44),Z6039,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3217,(R Z6822 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z747 79),Z4672,Z7467,(R u79 Z747 79)⟩,⟨Z1644,(R Z5280 u102 102),Z1644,Z1644⟩,⟨(R u49 Z2509 49),(R Z6218 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z6914 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7082 u88 88),(R u65 Z129 65)⟩,⟨Z1049,(R Z4875 u102 102),Z7616,Z1049⟩,⟨Z1931,(R Z5661 u124 124),Z1931,Z1931⟩,⟨Z2750,Z6618,Z2750,Z2750⟩⟩,⟨⟨Z377,Z4002,Z7169,Z377⟩,⟨(R u26 Z1297 26),(R Z5006 u76 76),Z7733,(R u26 Z1297 26)⟩,⟨Z2135,(R Z5829 u120 120),Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R (R Z6757 u68 68) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4350,(R Z7268 u82 82),(R u79 Z658 79)⟩,⟨Z1479,(R Z5157 u102 102),Z1479,Z1479⟩,⟨Z2326,Z6091,Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R Z6842 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4742 u76 76) u102 102),(R Z7509 u88 88),(R u79 Z792 79)⟩,⟨Z1712,(R Z5305 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R Z6350 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z6964,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3771,Z7101,(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4896 u124 124),Z7644,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z1950,(R Z5718 u102 102),Z1950,Z1950⟩,⟨(R u127 Z2846 127),Z6691,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4048,(R Z7189 u82 82),(R u65 Z437 65)⟩,⟨Z1343,(R Z5036 u76 76),Z7757,Z1343⟩,⟨(R u44 Z2151 44),(R Z5861 u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3125 63),(R Z6781 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z703,(R Z4480 u102 102),(R Z7292 u82 82),Z703⟩,⟨(R u26 Z1507 26),(R Z5180 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2353,Z6130,Z2353,Z2353⟩,⟨(R u127 Z3259 127),(R Z6865 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z939,Z4763,(R Z7532 u88 88),Z939⟩,⟨Z1785,Z5447,Z1785,Z1785⟩,⟨(R u49 Z2551 49),Z6402,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3545,Z6991,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7031,(R u65 Z28 65)⟩,⟨Z975,Z4812,Z7575,Z975⟩,⟨(R u36 Z1830 36),(R Z5497 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2636 113),Z6495,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3858,Z7125,Z300⟩,⟨Z1192,(R Z4931 u76 76),Z7683,Z1192⟩,⟨Z2033,(R Z5790 u102 102),Z2033,Z2033⟩,⟨(R u49 Z2932 49),(R Z6727 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u90 90),Z4142,(R Z7220 u82 82),(R Z510 u90 90)⟩,⟨(R u26 Z1397 26),Z5066,Z7815,(R u26 Z1397 26)⟩,⟨(R Z2188 u108 108),(R Z6007 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3200,(R Z6809 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),(R Z4594 u102 102),Z7395,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5251,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u112 Z2390 112),(R Z6186 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z6898,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R Z7047 u82 82),(R u1 Z45 1)⟩,⟨Z995,Z4852,Z7599,Z995⟩,⟨Z1911,(R (R Z5623 u102 102) u124 124),Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6567,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,Z7151,(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z4984 u76 76),Z7706,(R Z1283 u90 90)⟩,⟨Z2109,(R Z5810 u102 102),Z2109,Z2109⟩,⟨(R u26 Z2984 26),(R Z6745 u68 68),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z586,(R Z4246 u124 124),(R Z7247 u82 82),Z586⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5125 u124 124),Z7851,(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2252 44),Z6054,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3221,(R Z6828 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z752 79),Z4692,(R Z7489 u88 88),(R u79 Z752 79)⟩,⟨Z1655,Z5285,Z1655,Z1655⟩,⟨(R u49 Z2515 49),(R Z6226 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R Z6947 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3733,(R Z7086 u88 88),(R u36 Z159 36)⟩,⟨(R u86 Z1057 86),(R Z4881 u124 124),Z7627,(R u86 Z1057 86)⟩,⟨Z1935,(R (R Z5677 u102 102) u120 120),Z1935,Z1935⟩,⟨(R Z2775 u22 22),Z6627,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z394,(R Z4016 u102 102),(R Z7173 u82 82),Z394⟩,⟨(R u26 Z1301 26),(R Z5011 u76 76),Z7739,(R u26 Z1301 26)⟩,⟨(R u44 Z2139 44),(R Z5837 u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3057 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4362 u124 124),(R Z7272 u82 82),Z671⟩,⟨Z1490,(R (R Z5162 u102 102) u120 120),Z1490,Z1490⟩,⟨Z2330,Z6099,Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z6847 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4746 u76 76),(R Z7518 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1758,(R Z5312 u124 124),Z1758,Z1758⟩,⟨(R u113 Z2538 113),(R Z6358 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,Z6970,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3810,Z7107,(R u65 Z239 65)⟩,⟨Z1154,(R Z4903 u124 124),Z7649,Z1154⟩,⟨Z2002,(R Z5724 u102 102),Z2002,Z2002⟩,⟨(R u127 Z2852 127),Z6699,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4072 u76 76),(R Z7195 u82 82),(R u65 Z447 65)⟩,⟨Z1366,(R Z5041 u76 76),Z7765,Z1366⟩,⟨Z2155,(R Z5955 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R Z6790 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z709,(R Z4508 u124 124),(R Z7310 u88 88),Z709⟩,⟨Z1516,(R (R Z5190 u120 120) u124 124),Z1516,Z1516⟩,⟨Z2357,Z6138,Z2357,Z2357⟩,⟨(R u63 Z3266 63),(R Z6873 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z949,Z4772,(R Z7544 u88 88),Z949⟩,⟨(R Z1812 u100 100),Z5453,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2572 113),Z6414,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3563,Z6997,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35108 ok35108)
