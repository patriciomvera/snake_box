import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 1044928579017981988) (lf 57349)) (node (lf 3825541159) (lf 1116998268757737507) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 8265123225404600696878) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 122608834707526) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3473761) (lf 990883183661285414) (lf 11476885643)) (node (lf 103365704237196) (lf 8855193845887406506012) (lf 103365704237196) (lf 103365704237196)) (node (lf 1089990970954113218) (lf 9298140903429819285568) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 1098955282677071880) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237127) (lf 963877533110681628) (lf 127550328799288) (lf 1237127)) (node (lf 1107989974220161174) (lf 8264916056523206393896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398278219) (lf 81370235961352) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238745) (lf 972886377069330440) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 778263) (lf 837765199141748782) (lf 972885278900027460) (lf 778263)) (node (lf 516155) (lf 8855256905078282829868) (lf 516155) (lf 516155)) (node (lf 876645) (lf 108864469516324) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 972854492574449676) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1138823) (lf 3408193) (lf 972880879511109668) (lf 1138823)) (node (lf 15570641062) (lf 1117005970372755534) (lf 15570641062) (lf 15570641062)) (node (lf 13624713357) (lf 7896134305132256542774) (lf 13624713357) (lf 13624713357)) (node (lf 15772246187) (lf 1044946171204460618) (lf 15772246187) (lf 15772246187))) (node (node (lf 647183) (lf 3457393) (lf 891806190077001770) (lf 647183)) (node (lf 385069) (lf 6862972507520915324956) (lf 385069) (lf 385069)) (node (lf 64327672078421) (lf 9298122896727891165262) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 108856349065224) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 878301994170105896) (lf 7453367414664683094076) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8264961092519480180776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 12818448392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 1098993765584617480) (lf 16846315739) (lf 16846315739))) (node (node (lf 1318945) (lf 1080959575597105187) (lf 9002956972751445442630) (lf 1318945)) (node (lf 1597507) (lf 1080958476085788716) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 909832139229970470) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 990873288056438804) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 108858899480612) (lf 2483134469)) (node (lf 129205167055019) (lf 1008923975214694486) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 8043645209526441345082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927759) (lf 1004421478253002834) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 3391869) (lf 990889780731052082) (lf 3422724115)) (node (lf 925737) (lf 8855274910680699322396) (lf 925737) (lf 925737)) (node (lf 103366625961301253300994070) (lf 1080987063388209236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 1098976173398310920) (lf 2023543) (lf 2023543))) (node (node (lf 51129237020685) (lf 1116985077504344104) (lf 990895278289190972) (lf 51129237020685)) (node (lf 35738222026781) (lf 8855364989270316662824) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305051) (lf 122604942196748) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419772) (lf 846753699786424332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 352291) (lf 963877534855512118) (lf 1044946171472969802) (lf 352291)) (node (lf 5302181895) (lf 8264961095818015064110) (lf 5302181895) (lf 5302181895)) (node (lf 16443547845) (lf 107758515421240) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 891794097328144404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 120953527566372) (lf 13356032135)) (node (lf 59926403964941) (lf 1080987068958376032) (lf 59926403964941) (lf 59926403964941)) (node (lf 794705) (lf 8265069192104676802624) (lf 794705) (lf 794705)) (node (lf 70926084186217) (lf 1099000919389798492) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46731190509573) (lf 117658683621443) (lf 990899676335603768) (lf 46731190509573)) (node (lf 16443220117) (lf 1134992876326518812) (lf 16443220117) (lf 16443220117)) (node (lf 53332287348821) (lf 9150593986731289870426) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 945859281344233480) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386137229) (lf 107213927120940) (lf 7748542345840383574084) (lf 103914386137229)) (node (lf 12685107357) (lf 9298239969427482083368) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 81370236452884) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 1044912086343680012) (lf 1056863) (lf 1056863))) (node (node (lf 127005338443943) (lf 981891933633462330) (lf 8117540285406610391122) (lf 127005338443943)) (node (lf 5436399625) (lf 8855301942174068244526) (lf 5436399625) (lf 5436399625)) (node (lf 16577781927) (lf 107764957970500) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 9002983966861419020308) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548869) (lf 3178809) (lf 103358120001572) (lf 548869)) (node (lf 57728185999399) (lf 1135012670153392192) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175256455500754599946) (lf 9298167915131978907694) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621449384) (lf 990900776048754758) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3020136461) (lf 3162467) (lf 8560280133385698639910) (lf 3020136461)) (node (lf 7449468971) (lf 6715389547731715719196) (lf 7449468971) (lf 7449468971)) (node (lf 8929206034056095482002) (lf 9150666030031676768320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 882786895388639240) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 990907372917112888) (lf 14429642899)) (node (lf 66524816023607) (lf 6715398561528040243240) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 14965571592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284696) (lf 1098987168514752520) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1319055) (lf 864786790463569966) (lf 1044942872938086468) (lf 1319055)) (node (lf 1564859) (lf 7600923344060025405484) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 14965932068) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 891794094777729044) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1098981670956531748) (lf 1204363)) (node (lf 1400875) (lf 117660831105108) (lf 1400875) (lf 1400875)) (node (lf 120959836651660) (lf 1080963973643927606) (lf 120959836651660) (lf 120959836651660)) (node (lf 68727060930605) (lf 120952655151184) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3309941) (lf 990885382684540970) (lf 11745222791)) (node (lf 7583686697) (lf 7895990175650529263644) (lf 7583686697) (lf 7583686697)) (node (lf 64327403610133) (lf 8855446074954330406990) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250681428) (lf 120952453365768) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107144219) (lf 864783491928686632) (lf 8560172059089269456956) (lf 6107144219)) (node (lf 138001394393267) (lf 8855274917277769089064) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 122609640030216) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 1044956066809085960) (lf 16846119099) (lf 16846119099))) (node (node (lf 532513) (lf 1116988373152940067) (lf 990900776921169990) (lf 532513)) (node (lf 680003) (lf 8265123224305089069100) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1004423674323501094) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 7453331363877431509012) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 118753162035236) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1117010368419266646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770998051014) (lf 8265069188806141919290) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 1044957723190165586) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3539325) (lf 9003001997752602951730) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 7896071240443822080028) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 1135039055815114836) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 111055640920072) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 783720904101576748) (lf 8560262131081817030716) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 1080956277062533160) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 972854491702034444) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245757) (lf 945832893064970252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 1116999922186387510) (lf 115455969345616) (lf 1466531)) (node (lf 118211393151111) (lf 7084387489496965791790) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 6375997496) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 9002920916466635718676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335881) (lf 3440987) (lf 134148204101668) (lf 335881)) (node (lf 4094009357) (lf 1135030264486920288) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 981890277923520576) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194641) (lf 666609712007053320) (lf 7584194641) (lf 7584194641))) (node (node (lf 10182981046450943836164) (lf 878296495806578716) (lf 108857020432440) (lf 10182981046450943836164)) (node (lf 16376103060) (lf 9298140883638609985564) (lf 16376103060) (lf 16376103060)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 103361341259784) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6936696433977169445004) (lf 1008900885470511148) (lf 945863679390908484) (lf 6936696433977169445004)) (node (lf 12953559213) (lf 7084333445201925619756) (lf 12953559213) (lf 12953559213)) (node (lf 106389051217826615441096736) (lf 972858889748545556) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 974959) (lf 882782498147827724) (lf 974959) (lf 974959))) (node (node (lf 100617059360903) (lf 1116999922454822970) (lf 9003002015344788996178) (lf 100617059360903)) (node (lf 5973352517) (lf 8265069182209072152622) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642281) (lf 1004418178778546244) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 9003056024455457079316) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 118753161838628) (lf 548875)) (node (lf 31338833158153) (lf 963883580894396494) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 7084387493895012302902) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 108864469827654) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 3342691) (lf 882798990016839722) (lf 11610988683)) (node (lf 131403384971431) (lf 774704903452196892) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 981897974504915022) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 990873288056143880) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563860629) (lf 774711497837576227) (lf 118754504278072) (lf 14563860629)) (node (lf 1405189058262908968) (lf 783718699776720936) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 121510733439131) (lf 14965735432) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 118753162035208) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 95668451049518) (lf 7748542346939895201862) (lf 1269903)) (node (lf 4362575929) (lf 8265006130714777223212) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 127556167467044) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 990873288056274964) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3293509) (lf 972885277557686308) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 123158389325908) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14765555852) (lf 8265105215404137693238) (lf 14765555852) (lf 14765555852)) (node (lf 13429788193594314407980) (lf 127550328922192) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 122893) (lf 3408249) (lf 1044928579286925354) (lf 122893)) (node (lf 4362444841) (lf 9150368772665060474908) (lf 4362444841) (lf 4362444841)) (node (lf 64327135043605) (lf 9298276019115222040654) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 91263223513096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627475) (lf 963877533915988008) (lf 7969885255928744820796) (lf 12550627475)) (node (lf 138001260109995) (lf 864783493069537320) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 127556167467016) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084829) (lf 1099005860212703240) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12953329821) (lf 1135002774548742190) (lf 945866977925791818) (lf 12953329821)) (node (lf 1728707) (lf 9150666019036560490540) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 7453367392674450538516) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 107762072780933) (lf 3277139) (lf 134148203872292) (lf 107762072780933)) (node (lf 3020251173) (lf 1008926176385433690) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092016033906830) (lf 9150548933142830039098) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 1004423677678944344) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3441023) (lf 972880879511109688) (lf 12013723795)) (node (lf 16308953267) (lf 9150449837458353291292) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 9150566962934502342742) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 120952453529608) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 837764099630121004) (lf 891820483728162884) (lf 86322065875085)) (node (lf 68723570745373) (lf 8855401018067335692328) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520860) (lf 122605478903828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975708) (lf 747674509326467084) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10773348921001831055364) (lf 878307492936286266) (lf 118754504278096) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 8855274920576303972398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 103359462236220) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 1044916484390387732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885804043) (lf 3244381) (lf 91264834273318) (lf 2885804043)) (node (lf 59927477723173) (lf 1135043458626453624) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 1135012667535818816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 882782497342062600) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 1044943972181000248) (lf 10537312389)) (node (lf 65424767508519) (lf 9298275991627431346204) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901717) (lf 105015306608690) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 945863679390810120) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615890572) (lf 1080958476085649452) (lf 107759387934788) (lf 8117414157133615890572)) (node (lf 139101174472877) (lf 8264925065921484406828) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474265) (lf 1044916484390510612) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 909804095912099852) (lf 2105591) (lf 2105591))) (node (node (lf 8486285992611741450374) (lf 927848738507571264) (lf 1044956067077619804) (lf 8486285992611741450374)) (node (lf 5973254153) (lf 1008901980485746734) (lf 5973254153) (lf 5973254153)) (node (lf 136905372803303) (lf 1044957722250641476) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 972868784883023908) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 134148203675684) (lf 1138821)) (node (lf 7046897705) (lf 1008919577168183374) (lf 7046897705) (lf 7046897705)) (node (lf 129207314800843) (lf 8265006136212335362102) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 122609103142986) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611119757) (lf 3260781) (lf 882798990822244394) (lf 11611119757)) (node (lf 1071961176664227982) (lf 8855211860285916020764) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 93461307228168) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118757994446996) (lf 783718697226534947) (lf 1098999263142838328) (lf 118757994446996)) (node (lf 67624059232307) (lf 9297942731852075089960) (lf 67624059232307) (lf 67624059232307)) (node (lf 120410684874907) (lf 108864469516296) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 134148203872264) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 981880387217866798) (lf 990900775847329862) (lf 1564823)) (node (lf 106115624304800) (lf 8265069181109560524844) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990887) (lf 860280998456541222) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 882786895388934164) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 108857020432420) (lf 1409359877)) (node (lf 102815948431499) (lf 136347495596067) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 9150666024534118629430) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 14966161488) (lf 7584211047) (lf 7584211047))) (node (node (lf 663561) (lf 3539321) (lf 9002893911361545863218) (lf 663561)) (node (lf 7583834157) (lf 9150404801462079504412) (lf 7583834157) (lf 7583834157)) (node (lf 1761367) (lf 1008926169741606996) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 93462246801416) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 1080956280485314600) (lf 909830484191166524) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 8855301938875533361192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 134148203995144) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 6936642381429482881036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15101075617) (lf 927841589735833654) (lf 111057922818122) (lf 15101075617)) (node (lf 125357547602052) (lf 7600878309163263246382) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564517) (lf 1044928579018416170) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 8117450179329202356244) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 1044953867785797668) (lf 11208351879)) (node (lf 33538124898341) (lf 1117012567442522202) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192783) (lf 9298276008120105762874) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 122610042896472) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 107214597963811) (lf 891820483057057848) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 981870486714220572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 9298167937122211463254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 882808885621522440) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 864785690951942188) (lf 8560181070686570725444) (lf 88521223348365)) (node (lf 12953559227) (lf 8855446054063609479208) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 1139548161054572732) (lf 882782497342423052) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811084653856798556166) (lf 107214866645050) (lf 1098999263142838352) (lf 88859811084653856798556166)) (node (lf 7047012421) (lf 864786791604420654) (lf 7047012421) (lf 7047012421)) (node (lf 15638257831) (lf 891820491177246788) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 8117513229723985657876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 7969876236634862157862) (lf 11476770955)) (node (lf 103365704237196) (lf 6862945485923151052828) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438020456222074355730) (lf 9150548936441364922432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17181843688) (lf 945832893064773640) (lf 17181843688) (lf 17181843688))) (node (node (lf 1237015) (lf 927848736091652124) (lf 972888576092618808) (lf 1237015)) (node (lf 100617327796375) (lf 7084324435803647606824) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 122610042732607) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 107759387836424) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 221207) (lf 1135001675037114412) (lf 945863681135755332) (lf 221207)) (node (lf 16980091037) (lf 7084369473998944649260) (lf 16980091037) (lf 16980091037)) (node (lf 1013431976714764448) (lf 93464864047140) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056439) (lf 1044912086343876620) (lf 2056439) (lf 2056439))) (node (node (lf 2751782949) (lf 1008911880586788928) (lf 2751782949) (lf 2751782949)) (node (lf 7047094281) (lf 8265105211006091182126) (lf 7047094281) (lf 7047094281)) (node (lf 132506789388457) (lf 1099000917779185732) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244337) (lf 846770192460890148) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 93465736462372) (lf 90117)) (node (lf 2751782921) (lf 1116998271643877440) (lf 2751782921) (lf 2751782921)) (node (lf 58829979639883) (lf 9150566940944269787182) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 1004418178912763974) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624369291) (lf 3490145) (lf 1044926379995037734) (lf 13624369291)) (node (lf 12617883788) (lf 9150341751067296202780) (lf 12617883788) (lf 12617883788)) (node (lf 981902380672499858) (lf 8855446067257749012544) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 81366276538376) (lf 16577896691) (lf 16577896691))) (node (node (lf 1499287) (lf 981874339434151964) (lf 7248412728) (lf 1499287)) (node (lf 1107989974220062870) (lf 8855211866882985787432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 67626072694859) (lf 122605478772744) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185305) (lf 990900775847247880) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86441664369572614215221262) (lf 878304193596047406) (lf 9002983993249698086980) (lf 86441664369572614215221262)) (node (lf 516151) (lf 7084387488397454164012) (lf 516151) (lf 516151)) (node (lf 942181) (lf 122608834625572) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1044912086612508684) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204359) (lf 3440961) (lf 990895278289027108) (lf 1204359)) (node (lf 15570641062) (lf 1135020366734786638) (lf 15570641062) (lf 15570641062)) (node (lf 14832722061) (lf 8265069186607118663734) (lf 14832722061) (lf 14832722061)) (node (lf 1126030764498567338) (lf 115455096930384) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301985295) (lf 3482023) (lf 891806191956049962) (lf 5301985295)) (node (lf 7583686701) (lf 7084333436405832597532) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076821) (lf 8265123242996786741326) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306045013) (lf 111055640756232) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1946378259) (lf 878304193193394216) (lf 882808886426894396) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 8855256902879259574312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 6375997448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 1044953867785797640) (lf 16846315707) (lf 16846315707))) (node (node (lf 270365) (lf 1080959579020197934) (lf 8560262136579375169606) (lf 270365)) (node (lf 565315) (lf 1116987273641623596) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 91264834330662) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 1044916484390191124) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 1098987168514752548) (lf 4630618117)) (node (lf 129204361715851) (lf 1008923977362178134) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717255) (lf 8265006138411358617658) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 990907373118521426) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 3416479) (lf 1044932977064804402) (lf 5570207763)) (node (lf 925761) (lf 9150422815860589019164) (lf 925761) (lf 925761)) (node (lf 103367511432038939215151126) (lf 1117015860944044116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147507) (lf 103358120001544) (lf 8121147507) (lf 8121147507))) (node (node (lf 51131384569877) (lf 1116985074618228776) (lf 1044938474622943292) (lf 51131384569877)) (node (lf 68723839311931) (lf 9150512894450206359592) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 882782499154460684) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 882782497342259212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 981891933365026870) (lf 972892974139195472) (lf 417827)) (node (lf 56630687948871) (lf 8855256906177794457646) (lf 56630687948871) (lf 56630687948871)) (node (lf 134155989721284) (lf 122608700391480) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244301) (lf 9002902902068126203924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 891803995751956615) (lf 3490135) (lf 1098999263142838308) (lf 891803995751956615)) (node (lf 4094009381) (lf 1117015863829921888) (lf 4094009381) (lf 4094009381)) (node (lf 925777) (lf 9150512907644345892928) (lf 925777) (lf 925777)) (node (lf 62129722695761) (lf 127550597431391) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243008891726479364) (lf 119857706909763) (lf 1044942872669356088) (lf 1243008891726479364)) (node (lf 12617924756) (lf 8043744272225569259548) (lf 12617924756) (lf 12617924756)) (node (lf 5973401685) (lf 9298167939321234718810) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 972880879511109640) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 963864889196724268) (lf 8117477227315245695044) (lf 121506572181645)) (node (lf 16980091067) (lf 9298275998224501112872) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 122605479264276) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 846753701128798220) (lf 1007735) (lf 1007735))) (node (node (lf 100616656707719) (lf 1008913531397734458) (lf 972892975481421906) (lf 100616656707719)) (node (lf 7047159879) (lf 9150449847353957941294) (lf 7047159879) (lf 7047159879)) (node (lf 15503777959) (lf 107758515519556) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 990873289130475540) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 90119) (lf 3211577) (lf 107756703383588) (lf 90119)) (node (lf 3825541157) (lf 1135014321366990912) (lf 3825541157) (lf 3825541157)) (node (lf 12175328513094792527882) (lf 9150666020136072118318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 1004423676470984774) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3228003) (lf 7231925411090868355114) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 6862963500321660567580) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076883) (lf 9298239982621621616704) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 891794094777597960) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 1098993765584617528) (lf 12282159239)) (node (lf 66524279136297) (lf 6862972514117985091624) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 105014500835336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933528) (lf 111056043720712) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1564833) (lf 878307492130979886) (lf 9003056050843736145988) (lf 1564833)) (node (lf 1564855) (lf 864785692092792876) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 118753631862820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 81369229459476) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3178821) (lf 891820483057057828) (lf 1335435)) (node (lf 32438747504683) (lf 119857706909780) (lf 32438747504683) (lf 32438747504683)) (node (lf 13557596300) (lf 1116992771199762486) (lf 13557596300) (lf 13557596300)) (node (lf 13429788193594314408036) (lf 122610311200848) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3342709) (lf 93465736773674) (lf 13892706439)) (node (lf 532527) (lf 8043564128240474112028) (lf 532527) (lf 532527)) (node (lf 64327672045637) (lf 9150593980134220103758) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 127550328438792) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107389979) (lf 878307491728326696) (lf 882808888305942588) (lf 6107389979)) (node (lf 103916399583387) (lf 9150422822457658785832) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 118753631862792) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 120953527566344) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 794657) (lf 1116988376039227438) (lf 9003002008747719229510) (lf 794657)) (node (lf 1614019) (lf 8855419034664868462636) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1044926379995160614) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 846758099175309332) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 120952453726244) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 1135024764781297750) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 999912930287337614) (lf 1135009369000935482) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 115455969452114) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3359103) (lf 9003056040948131495986) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 8043645193033766928412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748119) (lf 1135043453861691476) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 5369167880) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736280076) (lf 878297596391964716) (lf 8560280145480326545468) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 1116985074618368040) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980386013) (lf 1044912086343999500) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719069) (lf 972854491231846412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773096719422698307588) (lf 1135007172595253302) (lf 1098993765584617552) (lf 10773096719422698307588)) (node (lf 1035945575865442498) (lf 7600896323561772761134) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 127550328922168) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 945837291111841812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138699) (lf 3490139) (lf 801731998506172454) (lf 1138699)) (node (lf 7315365933) (lf 1117024662070427760) (lf 7315365933) (lf 7315365933)) (node (lf 63228026200147) (lf 1008911876090396736) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584161873) (lf 76968229961736) (lf 7584161873) (lf 7584161873))) (node (node (lf 1243039678521843716) (lf 783715955829489692) (lf 945864778902454328) (lf 1243039678521843716)) (node (lf 1499191) (lf 8855446047466539712540) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 9298240000213807661152) (lf 8120901719) (lf 8120901719)) (node (lf 66528305946681) (lf 1098981670956531720) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8117288054694580748428) (lf 1008913530458210348) (lf 972885277557784644) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 7600842279266732589100) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095537184) (lf 1004421474092253204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974943) (lf 882782500026875916) (lf 974943) (lf 974943))) (node (node (lf 127005875364007) (lf 1135009371618508858) (lf 1098993765584830546) (lf 127005875364007)) (node (lf 7047094341) (lf 9150512897748741242926) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 972885278027612228) (lf 7584161833) (lf 7584161833)) (node (lf 3211559) (lf 91263223513124) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 120952453529636) (lf 286739)) (node (lf 57728185999397) (lf 963883583041880142) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 7600923349557583544374) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1099000917913403462) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293049477) (lf 3211625) (lf 93463857528874) (lf 95118293049477)) (node (lf 855780147877691534) (lf 7895981168451274506268) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 1008919572671791182) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 81371108376584) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563942549) (lf 774711505823563816) (lf 1098997064119550008) (lf 14563942549)) (node (lf 1405189058732695592) (lf 8264925063722461151272) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 138003542139083) (lf 107764957872136) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 120952453726216) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 95663149309998) (lf 9002920943954426413126) (lf 1564827)) (node (lf 4362543137) (lf 8855301941074556616748) (lf 4362543137) (lf 4362543137)) (node (lf 1876163) (lf 127550328922148) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 1098959680723779604) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 990899676335603748) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 131948912214051) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 8855401025763917086774) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 127558314950736) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 106505) (lf 3424633) (lf 97861904039986) (lf 106505)) (node (lf 368681) (lf 9297942725255005323292) (lf 368681) (lf 368681)) (node (lf 102762974726248130400632900) (lf 981902372551442516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114419) (lf 91264834125832) (lf 16712114419) (lf 16712114419))) (node (node (lf 14698111123) (lf 981891932425502760) (lf 8560181066288524214332) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 7896071247040891846696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 127550328922120) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 134148204101640) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15100813469) (lf 1135014320159031342) (lf 972888576092667978) (lf 15100813469)) (node (lf 1613893) (lf 9298239971626505338924) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 891817740988891178) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3293523) (lf 972892974139195428) (lf 1105927)) (node (lf 4094009387) (lf 1080983768276009050) (lf 4094009387) (lf 4094009387)) (node (lf 6510223439) (lf 8265123232001670463546) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 1044953867785855064) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3473791) (lf 990895278289027128) (lf 14161207443)) (node (lf 12550824083) (lf 9298023790048298139676) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 9298140915524447191126) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 127550328602632) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186389) (lf 878304193461829676) (lf 7748524331441874059332) (lf 103914386186389)) (node (lf 11658900736126696767532) (lf 9150548923247225389096) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1826911) (lf 860278798225293332) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 765688907835981836) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10773348923200854310916) (lf 927843788759089210) (lf 1098997064119550032) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 9150422825756193669166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 945859282216828988) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 81371108868116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033517067) (lf 3277149) (lf 990883183661088806) (lf 5033517067)) (node (lf 59926403915789) (lf 6346436651858344083484) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 8043744292016778559552) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175186152) (lf 891789696731021320) (lf 16175186152) (lf 16175186152))) (node (node (lf 1286293) (lf 837759151358033948) (lf 108858899480632) (lf 1286293)) (node (lf 93696104730989123407855638) (lf 6420241649148895789096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 12818571320) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950812216) (lf 972885277557686280) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270363) (lf 1080971124496269356) (lf 1098986069003206724) (lf 270363)) (node (lf 139101174472861) (lf 8855220876281263800364) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890961569) (lf 122605479493652) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105583) (lf 945832893065330700) (lf 2105583) (lf 2105583))) (node (node (lf 8486322021408760414342) (lf 107215269298240) (lf 9003056064037875679324) (lf 8486322021408760414342)) (node (lf 7046995977) (lf 1080959575597416494) (lf 7046995977) (lf 7046995977)) (node (lf 132506789404841) (lf 107759388057668) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 990883183660941348) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 882808885621522468) (lf 1204357)) (node (lf 7046766601) (lf 1008919579315667022) (lf 7046766601) (lf 7046766601)) (node (lf 120410416439435) (lf 8855301946572114755638) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 972888576562495562) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 3309933) (lf 8117450191423830261802) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 9150359765465805717532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 8265105228598277226574) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 3758391304) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14496743572) (lf 783718705078321192) (lf 127550597431352) (lf 14496743572)) (node (lf 67624059232299) (lf 6863008542915004121128) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407790235) (lf 108858027065352) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 972892974139195400) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 981891932828155950) (lf 1044943972181082182) (lf 1826967)) (node (lf 1153027620231151776) (lf 8855364991469339918380) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 860290894061338662) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 81369229623316) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 945864778902454308) (lf 2483101701)) (node (lf 129205167038635) (lf 136352529055828) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556239) (lf 7600923351756606799930) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211023) (lf 134148203872319) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661311385608) (lf 3187075) (lf 909824986633027634) (lf 10035389081661311385608)) (node (lf 925741) (lf 7084387479601361141788) (lf 925741) (lf 925741)) (node (lf 48934106587207) (lf 1080983764853276756) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114405) (lf 891806189405683720) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 1080956277062393896) (lf 8560199080687033729084) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 9150449844055423057960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 134155384815624) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 666609716033650700) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1335331) (lf 927848737836482614) (lf 1098989367538090058) (lf 1335331)) (node (lf 1630279) (lf 819750795330633774) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 882803389875388466) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 9002893894868871446548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 118754504278052) (lf 13355835527)) (node (lf 24741897609229) (lf 1135026963804553306) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 927847081992372288) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 1099000919121363032) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 107215269134371) (lf 107757508788280) (lf 7748434236364146507923)) (node (lf 12685041813) (lf 1008892084881096732) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061472918) (lf 9150666042126304673878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 891816085010481160) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638229) (lf 878307491996762156) (lf 891820485607211076) (lf 103914654638229)) (node (lf 106115557187757) (lf 9150593959243499175976) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 1153060609204125884) (lf 891789696731381772) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 88859811120682653817520134) (lf 963872585778118714) (lf 127550597431376) (lf 88859811120682653817520134)) (node (lf 4765294601) (lf 7896071250339426730030) (lf 4765294601) (lf 4765294601)) (node (lf 16040911047) (lf 891820484734795844) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 945837292856688660) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 909818389563260966) (lf 13624254603)) (node (lf 12617883818) (lf 7084306414808068325404) (lf 12617883818) (lf 12617883818)) (node (lf 133605361377491) (lf 9298122889031309770816) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 972854491231649800) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 89620667334684) (lf 115454224498744) (lf 5838659603)) (node (lf 135801968418983) (lf 7600833269868454576168) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711950553) (lf 118760074371160) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456473) (lf 1098986069003108360) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221199) (lf 1135014320024813612) (lf 9002956971651933814852) (lf 221199)) (node (lf 139100905906333) (lf 7600878308063751618604) (lf 139100905906333) (lf 139100905906333)) (node (lf 9445746397716005191840) (lf 103360468844580) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 76973062357004) (lf 2056431) (lf 2056431))) (node (node (lf 31338833174565) (lf 1008913531800387648) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047159817) (lf 8855401021365870575662) (lf 7047159817) (lf 7047159817)) (node (lf 136904835899561) (lf 909835989198389318) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162419) (lf 882798990016725028) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 882803388063301668) (lf 155653)) (node (lf 7046766631) (lf 1116998268757762112) (lf 7046766631) (lf 7046766631)) (node (lf 50033081278475) (lf 8855446057362144362542) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117020816129425576) (lf 972886377539240006) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624500363) (lf 3514795) (lf 91266713518118) (lf 13624500363)) (node (lf 1433647) (lf 9297915703657241051164) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 9150593972437638709312) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 81367618715656) (lf 16846332147) (lf 16846332147))) (node (node (lf 1761431) (lf 981891931620196380) (lf 134148203872312) (lf 1761431)) (node (lf 9076653868811560468630) (lf 9150359772062875484200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 12818087944) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360920) (lf 1044943972181000200) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319067) (lf 864786790262095907) (lf 990899677409542212) (lf 1319067)) (node (lf 516143) (lf 8855274919476792344620) (lf 516143) (lf 516143)) (node (lf 876647) (lf 12818448420) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 846758097832935444) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335431) (lf 3506497) (lf 1044938474622779428) (lf 1335431)) (node (lf 15570641062) (lf 1135020368882270286) (lf 15570641062) (lf 15570641062)) (node (lf 14832672909) (lf 9150512902146787754038) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930667) (lf 118753631862864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3178869) (lf 909820588586516522) (lf 11745222795)) (node (lf 4362461225) (lf 7600842270470639566876) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610181) (lf 9150566958536455831630) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582389332) (lf 5369004040) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946378251) (lf 864783491727163427) (lf 7969876248729490063420) (lf 1946378251)) (node (lf 103916399648939) (lf 9297978760649094119464) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 14965932040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 118754504278024) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346525) (lf 1080959575597277230) (lf 972886378411655238) (lf 4362346525)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 105014501179430) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 1098959680723943444) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 111056043720740) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 1080981569252753494) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 8855301948771138011194) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 1004423677276291154) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570256915) (lf 3441021) (lf 97863783284786) (lf 5570256915)) (node (lf 11216124835161132335144) (lf 7600923335263932383260) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 103367511432038939215052822) (lf 1135030259721961556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 107756703383560) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569869) (lf 1116999921246863400) (lf 103361341423676) (lf 51131384569869)) (node (lf 33539064438813) (lf 963862685006069800) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353243) (lf 891789698409218060) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 891789696731217932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368227) (lf 1008913531129298998) (lf 990907372917112912) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 9150404811357684154414) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 108858027065400) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 909808493958610964) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3359067) (lf 127550597431332) (lf 73735)) (node (lf 3020201997) (lf 1117015865977405536) (lf 3020201997) (lf 3020201997)) (node (lf 7584096337) (lf 9298086860234290741312) (lf 7584096337) (lf 7584096337)) (node (lf 7584194665) (lf 1099005860212703327) (lf 7584194665) (lf 7584194665))) (node (node (lf 1243039678521843730) (lf 136352529055779) (lf 107759387836472) (lf 1243039678521843730)) (node (lf 16376103090) (lf 8265105201110486532124) (lf 16376103090) (lf 16376103090)) (node (lf 66526426882133) (lf 9150666044325327929434) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440393785) (lf 990895278289027080) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121508719730837) (lf 981879287706239020) (lf 909834884116725828) (lf 121508719730837)) (node (lf 103916399599773) (lf 6715398563727063498796) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 945837291984273428) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 7748479264659274694668) (lf 1007727) (lf 1007727))) (node (node (lf 127005875314855) (lf 1080966176089964602) (lf 9002984000946279481426) (lf 127005875314855)) (node (lf 5973270537) (lf 9298023799943902789678) (lf 5973270537) (lf 5973270537)) (node (lf 1908841) (lf 122608700489796) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 9003001981259928535060) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 108856349229092) (lf 155655)) (node (lf 2751766537) (lf 113260637093966) (lf 2751766537) (lf 2751766537)) (node (lf 12175328519691862294538) (lf 9298239972726016966702) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449976939) (lf 1044943978019749958) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3260771) (lf 7748434245155675324458) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 7084324429206577840156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 9298276011418640646208) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 81369229328392) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 1134996726765027356) (lf 990910671452045368) (lf 14429642887)) (node (lf 66524816023593) (lf 7084333443002902364200) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 12818251784) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186392) (lf 1098989367538040840) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1826977) (lf 927848737299611694) (lf 1098986069003436100) (lf 1826977)) (node (lf 1564847) (lf 7896071249239915102252) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 120952655151140) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 945837291111481364) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3227973) (lf 107757508788260) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 119859854393428) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14765605004) (lf 1135007169977679926) (lf 14765605004) (lf 14765605004)) (node (lf 110016824881924623630630956) (lf 127550328799295) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892968591) (lf 3252619) (lf 1098971775352045610) (lf 13892968591)) (node (lf 7583834159) (lf 8264925057125391384604) (lf 7583834159) (lf 7583834159)) (node (lf 51132995510293) (lf 9298167932724164952142) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 7248052232) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550643867) (lf 927848736896958504) (lf 9002893916859104002108) (lf 12550643867)) (node (lf 138001394393259) (lf 9297996775047603634216) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 122610042732552) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 1098999263142838280) (lf 2072701) (lf 2072701))) (node (node (lf 6510092321) (lf 1116988373153112110) (lf 1044943972449714246) (lf 6510092321)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 105014501408806) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 846758101054357524) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 127550328799268) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1135024766928781398) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 8043744288718243676218) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 3383707) (lf 882808885621522488) (lf 12013707411)) (node (lf 12550856883) (lf 8265006121918684200988) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 8265123247394833252438) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 115454224302088) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 819749701120606252) (lf 9003002003250161090620) (lf 85837127663780156267462668)) (node (lf 68723839311917) (lf 1134999473396285480) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101304989) (lf 1098955282677751820) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719037) (lf 1044912086343516172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348923201055662114) (lf 1135014320695902262) (lf 990910671452045392) (lf 10773348923201055662114)) (node (lf 963883583311200390) (lf 837765193840148526) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 882808887433527356) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 972858889278717972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2885787659) (lf 3539291) (lf 882796790993584166) (lf 2885787659)) (node (lf 7315234829) (lf 1135039058432458864) (lf 7315234829) (lf 7315234829)) (node (lf 63228026216531) (lf 1080969471202066496) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991999184976) (lf 76969572139016) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537312403) (lf 878297595318222876) (lf 972886377069330488) (lf 10537312403)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 9298276037806919712880) (lf 6510288981) (lf 6510288981)) (node (lf 66527500640313) (lf 891820483057057800) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939732) (lf 1080958476085461027) (lf 990899676335702084) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 783720898799976492) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 990873288258060308) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 891789697402585100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6715398561535624495238) (lf 1135014320964337722) (lf 9003002018643323879512) (lf 6715398561535624495238)) (node (lf 5436383241) (lf 9298086850338686091310) (lf 5436383241) (lf 5436383241)) (node (lf 8121032745) (lf 990899676537126980) (lf 8121032745) (lf 8121032745)) (node (lf 3162411) (lf 846767993437601828) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 127550328602660) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 981897979403911246) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772377291) (lf 864791189650931766) (lf 15772377291) (lf 15772377291)) (node (lf 7449960523) (lf 111063492853834) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246853) (lf 3178861) (lf 972870983906426922) (lf 10537246853)) (node (lf 1071961176664260774) (lf 8043555121041219354652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 1080977167783460942) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 1098959680723648520) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10738647188) (lf 774711499381112872) (lf 1044956066809086008) (lf 10738647188)) (node (lf 1531963) (lf 8855220874082240544808) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 107758515421192) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 127550328799240) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 107214061338670) (lf 945864778902536262) (lf 1826971)) (node (lf 8657575993) (lf 9150449846254446313516) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 12818677796) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 7231871355800711905300) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3162439) (lf 107759387836452) (lf 1089541)) (node (lf 96218878664843) (lf 131952334995540) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535523139655) (lf 8265123229802647207990) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314358828) (lf 12818677840) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5435924489) (lf 3449251) (lf 972875381952938034) (lf 5435924489)) (node (lf 7583670313) (lf 7084369465202851627036) (lf 7583670313) (lf 7583670313)) (node (lf 102762089264516544363790356) (lf 1008923970718318676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 972868784883023880) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 1008913530189774888) (lf 891816087560699964) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 8043645199630836695080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 127558314950664) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558109) (lf 666609713080860684) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1581217) (lf 837769597188259894) (lf 990902974870585418) (lf 1581217)) (node (lf 11953940565910645915652) (lf 6863008546213539004462) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 105014769614890) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 7748515297854340235284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 990907372917112868) (lf 4764803079)) (node (lf 3020251149) (lf 1080983770423492698) (lf 3020251149) (lf 3020251149)) (node (lf 7583965263) (lf 9298167921729048674362) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 1044957723592818776) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3506559) (lf 103361341259832) (lf 12013756563)) (node (lf 16308986035) (lf 7896134290838605381660) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 8855446079352376918102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 7248216072) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 864785690750451747) (lf 7969885260326791331908) (lf 121506572230805)) (node (lf 11658900734477227884572) (lf 8265123222106065813544) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 794719) (lf 122605479067668) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 765688909715030028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 927848738104918074) (lf 1044956066809086032) (lf 1368103)) (node (lf 5436399685) (lf 9297996778346138517550) (lf 5436399685) (lf 5436399685)) (node (lf 16577798375) (lf 990895278490615868) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 1098959680724140052) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597722763) (lf 3293533) (lf 882796791798988838) (lf 9597722763)) (node (lf 59927477723149) (lf 6420223628153316507676) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 8265105220901695832128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843694) (lf 909804095508938760) (lf 17181843694) (lf 17181843694))) (node (node (lf 1220741) (lf 864780749122306076) (lf 1098987168514752568) (lf 1220741)) (node (lf 93696104730989123407757334) (lf 6715389554328785485864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136904298930391) (lf 107764958093380) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445145505848) (lf 990899676335603720) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270359) (lf 1116987276527599660) (lf 7969939303522319876164) (lf 270359)) (node (lf 12684992669) (lf 9150368781461153497132) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474209) (lf 1099000914557960212) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105567) (lf 972854491232206860) (lf 2105567) (lf 2105567))) (node (node (lf 8486322024707295297670) (lf 963877535526600768) (lf 1098999263142969436) (lf 8486322024707295297670)) (node (lf 7047159889) (lf 1116988373153251374) (lf 7047159889) (lf 7047159889)) (node (lf 136904835915945) (lf 122608700719172) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359023) (lf 1044926379994693668) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 891816085010481188) (lf 1335429)) (node (lf 1384614) (lf 1080977171206242382) (lf 1384614) (lf 1384614)) (node (lf 8634058124478159274122) (lf 9150449851752004452406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1004421477716131914) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3342701) (lf 882798992701292586) (lf 1171471)) (node (lf 3154485289) (lf 9297933718055750565916) (lf 3154485289) (lf 3154485289)) (node (lf 64327135158293) (lf 8855401038958056620110) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 103358119837704) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14496825494) (lf 783718698635870248) (lf 134148204101688) (lf 14496825494)) (node (lf 94902964506261946789871642) (lf 7084369471799921393704) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 111057050353672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 990907372917112840) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 1008901984982138926) (lf 108858899562566) (lf 1564815)) (node (lf 1153027620231151776) (lf 9150512896649229615148) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 882810541465698342) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 945837291111645204) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 972886377069330468) (lf 4630585349)) (node (lf 129204227498123) (lf 138551552344148) (lf 129204227498123) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 864793388674187322) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 134148203995216) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3219847) (lf 945853783786258482) (lf 1204243)) (node (lf 532521) (lf 837755298235498524) (lf 532521) (lf 532521)) (node (lf 65426780905495) (lf 1117012562409111636) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 93463857414152) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 1080971124227833896) (lf 945859281344397372) (lf 1286173)) (node (lf 1548349) (lf 9298023796645367906344) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 122604942032908) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 9002677717688710758412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 303139) (lf 100066497560630) (lf 8117513259410799607882) (lf 303139)) (node (lf 5839118407) (lf 7896026214343152943150) (lf 5839118407) (lf 5839118407)) (node (lf 16443580645) (lf 1004410480989077554) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 891794095449096212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 1098997064119549988) (lf 11208417415)) (node (lf 59926403964965) (lf 1135026965952036954) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 7896134310629814681664) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 1044956066809110620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 105564055560256) (lf 945863679390810168) (lf 1220629)) (node (lf 16443220147) (lf 1080949679992766492) (lf 16443220147) (lf 16443220147)) (node (lf 9076798001593970114710) (lf 9298276023513268551766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 909830483788398600) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 927836092177694764) (lf 9002902928456405270596) (lf 121506840682645)) (node (lf 106115557187741) (lf 9298167911833444024360) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843423) (lf 1004411578487455764) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 76971183112204) (lf 1056887) (lf 1056887))) (node (node (lf 100617059377319) (lf 963877535123947578) (lf 1099005860212703312) (lf 100617059377319)) (node (lf 5973352519) (lf 8043645202929371578414) (lf 5973352519) (lf 5973352519)) (node (lf 16040911015) (lf 909834883244310596) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 9002956945263654748180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476787339) (lf 3408225) (lf 945847186716491814) (lf 11476787339)) (node (lf 11611226252) (lf 756690504942682140) (lf 11611226252) (lf 11611226252)) (node (lf 120410953375891) (lf 8265123235300205346880) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 990868890009567240) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 107212853379100) (lf 118753162035256) (lf 5838921751)) (node (lf 855784546461073558) (lf 774711500521963560) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136354476007638) (lf 120959097626716) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283625) (lf 108857020432392) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778267) (lf 819750800632234030) (lf 8117540277710028996676) (lf 778267)) (node (lf 9298023808194401632412) (lf 819749695819005996) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564941984) (lf 107758515421220) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 1098955282677628940) (lf 2056415) (lf 2056415))) (node (node (lf 22542605918217) (lf 1080969474624847936) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098593296452) (lf 9150548926545760272430) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136905372803241) (lf 108864469598278) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195187) (lf 93463857414180) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 97861903990820) (lf 286725)) (node (lf 31338833174537) (lf 1116999922857476160) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519692063694914) (lf 9150593962542034059310) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465768) (lf 1004421477447696454) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1155085) (lf 3539297) (lf 1098969576328790054) (lf 1155085)) (node (lf 3154468903) (lf 6420241642551826022428) (lf 3154468903) (lf 3154468903)) (node (lf 1089990970752647314) (lf 9298167925027583557696) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 846758097832804360) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 972892974139195448) (lf 12282159251)) (node (lf 35737953558569) (lf 9297933724652820332584) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961290) (lf 6375637000) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284712) (lf 108858899480584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319063) (lf 864786796906020910) (lf 9003002007648207601732) (lf 1319063)) (node (lf 1581247) (lf 9297996777246626889772) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 6375997476) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 882786895388770324) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3522881) (lf 103361341259812) (lf 1597575)) (node (lf 1900713) (lf 117658683621460) (lf 1900713) (lf 1900713)) (node (lf 14765605060) (lf 1008906378532257846) (lf 14765605060) (lf 14765605060)) (node (lf 68727060930661) (lf 122610042732624) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706443) (lf 3277173) (lf 972870983906623530) (lf 13892706443)) (node (lf 385065) (lf 783712102706954268) (lf 385065) (lf 385065)) (node (lf 48933972254741) (lf 9298140911126400680014) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936103172250681444) (lf 118753161674760) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 8117450201319434911804) (lf 3959660571)) (node (lf 103916399648923) (lf 7084387486198430908456) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 115455096930312) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 1098997064119549960) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830173) (lf 1080971124630487086) (lf 8560280150977884684358) (lf 6509830173)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 990896932522786854) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 7231970434992514236436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 115454224498724) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 1080981571400237142) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532684431) (lf 9150449853951027707962) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 1044950569250971730) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 3506557) (lf 1098976173398556722) (lf 5570453523)) (node (lf 1466419) (lf 864776895999770652) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1117024657037197396) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 108856349229064) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127537679366701088780) (lf 1135014319756378152) (lf 1098981670956695612) (lf 85837127537679366701088780)) (node (lf 68723570860077) (lf 1008898681950863400) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853149) (lf 76972189941772) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 76971182948364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400995) (lf 1080971125167358006) (lf 1044950569250865232) (lf 1400995)) (node (lf 127008023109831) (lf 9297978763947629002798) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 122608834625592) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 7748542319452104507412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 73733) (lf 3391835) (lf 1099005860212703268) (lf 73733)) (node (lf 7315234853) (lf 1135030262339436640) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 963875879145603136) (lf 1728595) (lf 1728595)) (node (lf 8657969261) (lf 1099005867393450088) (lf 8657969261) (lf 8657969261))) (node (node (lf 1243039678052057092) (lf 138551552344099) (lf 1098986069003108408) (lf 1243039678052057092)) (node (lf 16376021140) (lf 8265123215508996046876) (lf 16376021140) (lf 16376021140)) (node (lf 6510288983) (lf 9298239996915272777818) (lf 6510288983) (lf 6510288983)) (node (lf 66528306077785) (lf 1044938474622779400) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730829) (lf 981891932693938220) (lf 9002920942854914785348) (lf 121508719730829)) (node (lf 139100906021037) (lf 6862972516317008347180) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095537232) (lf 1004418175557320724) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007711) (lf 846753703007846412) (lf 1007711) (lf 1007711))) (node (node (lf 127004935774343) (lf 1080971125435793466) (lf 990907373990936658) (lf 127004935774343)) (node (lf 7047012361) (lf 927837186387722286) (lf 7047012361) (lf 7047012361)) (node (lf 8121098345) (lf 945863680263340100) (lf 8121098345) (lf 8121098345)) (node (lf 3326245) (lf 1044916484659019796) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 5369167908) (lf 155659)) (node (lf 7046766629) (lf 113262784577614) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 9298276001523035996206) (lf 14698537163) (lf 14698537163)) (node (lf 8255283307) (lf 1044943972181205062) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3309923) (lf 9002812842170206535722) (lf 10537246859)) (node (lf 96218744414351) (lf 7600833263271384809500) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610195) (lf 963883575726997582) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 945837291111350280) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 1135014318951071772) (lf 1044953867785797688) (lf 14429905047)) (node (lf 1405158271937331240) (lf 7600842277067709333544) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 138003542139091) (lf 6375800840) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968664) (lf 115454224498696) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1269911) (lf 95663149137955) (lf 909835981749305414) (lf 1269911)) (node (lf 1581121) (lf 8043645201829859950636) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 122610311200804) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 972858889278357524) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3260741) (lf 945863679390810148) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 123156241842260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120959836651660) (lf 8043744286519220420662) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429734148749317144620) (lf 127556167467088) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927837190347636870) (lf 3375481) (lf 9003001993354556440618) (lf 927837190347636870)) (node (lf 925743) (lf 8855220867485170778140) (lf 925743) (lf 925743)) (node (lf 64327672045589) (lf 9298239990318203011150) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 134148203511816) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14698127515) (lf 107213658685480) (lf 891816085681651772) (lf 14698127515)) (node (lf 102816351084699) (lf 7600923341861002149928) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 120952655151112) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 127550597431304) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319069) (lf 1116999921649516590) (lf 9003056051943247773766) (lf 1319069)) (node (lf 1663171) (lf 9150593961442522431532) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1098983323579875366) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 7305793440084505690132) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 7248412708) (lf 13221666949)) (node (lf 1417261) (lf 1008926174237950042) (lf 1417261) (lf 1417261)) (node (lf 1071978770998018190) (lf 8265105217603160948794) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 990910671653404760) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3408255) (lf 103359462211640) (lf 14161191059)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 8855419057754612645974) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 118753161838600) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736230924) (lf 878301994438541356) (lf 1044938474891575356) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 8265105207707556298792) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 81370236092436) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 76973061996556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274378863047984037892) (lf 864793393975787578) (lf 1044953867785797712) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 8264979110216524578862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798663) (lf 1004410481660166204) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 990873288056635412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5033271307) (lf 3178845) (lf 891803990382542886) (lf 5033271307)) (node (lf 33538124849165) (lf 1135039060579942512) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618214931) (lf 1116998268757901376) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541480) (lf 846753699786227720) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220755) (lf 819744752848519196) (lf 990900775847247928) (lf 1220755)) (node (lf 31339772698647) (lf 9298239962830412316700) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 105014769737770) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943320) (lf 107757508788232) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117414155484147122316) (lf 1080958479508570156) (lf 1044942872669454404) (lf 8117414155484147122316)) (node (lf 106115557073053) (lf 7895990184446622285868) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471083827036192) (lf 1004423673115541524) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105595) (lf 891789699281633292) (lf 2105595) (lf 2105595))) (node (node (lf 8486322024707362447522) (lf 927847087293972544) (lf 1098997064119713880) (lf 8486322024707362447522)) (node (lf 7047159877) (lf 963865983540953134) (lf 7047159877) (lf 7047159877)) (node (lf 108807751488355205487820840) (lf 1044942872669577284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244331) (lf 91264834125860) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 7248216100) (lf 1106053)) (node (lf 3825541129) (lf 981897981551394894) (lf 3825541129) (lf 3825541129)) (node (lf 14698504331) (lf 7896071254737473241142) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 111057050402890) (lf 7181262891) (lf 7181262891))) (node (node (lf 11610988677) (lf 3244397) (lf 846770195682263082) (lf 11610988677)) (node (lf 1071961176664260750) (lf 8264916049926136627228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 1117005965339295822) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 91262015537160) (lf 2007157) (lf 2007157))) (node (node (lf 118757994446996) (lf 878296496611885096) (lf 120953527566392) (lf 118757994446996)) (node (lf 33539064487979) (lf 9150368779262130241576) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 122608700391432) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 7248412680) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 963877534318641198) (lf 972886377069412422) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 9298023798844391161900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 14966161444) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 7748380189865518874644) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3424585) (lf 1098986069003108388) (lf 872488965)) (node (lf 129204361732267) (lf 131954482479188) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028331806795) (lf 9150593966940080570422) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 7248535632) (lf 1957999) (lf 1957999))) (node (node (lf 663565) (lf 3506553) (lf 882803388868755506) (lf 663565)) (node (lf 532525) (lf 819740899725983772) (lf 532525) (lf 532525)) (node (lf 102762974726248130400632852) (lf 1117010363385823316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028069) (lf 1044926379994693640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111115) (lf 1080956277062172707) (lf 9002902924058358759484) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 8265006128515753967656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 7248535560) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 666609714423037964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1843361) (lf 878307492667850806) (lf 1044946171204337738) (lf 1843361)) (node (lf 15369543813) (lf 7084369475098456277038) (lf 15369543813) (lf 15369543813)) (node (lf 7852564549) (lf 1004423674591936554) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 7969876226739257507860) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 1098993765584617508) (lf 4765048839)) (node (lf 7315234859) (lf 1117012562409111587) (lf 7315234859) (lf 7315234859)) (node (lf 663631) (lf 9298239979323086733370) (lf 663631) (lf 663631)) (node (lf 16040714415) (lf 118754504335448) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3539327) (lf 1098981670956531768) (lf 14161240211)) (node (lf 102816619585683) (lf 8265069172313467502620) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 9150593984532266614870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 134148203675656) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186381) (lf 864785697394393132) (lf 8117459212916736180292) (lf 103914386186381)) (node (lf 11658900736126696652828) (lf 8855419032465845207080) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 1153060609606779068) (lf 801717704855011340) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 30239724216359) (lf 102265520816186) (lf 120953527566416) (lf 30239724216359)) (node (lf 5973270597) (lf 7600923345159537033262) (lf 5973270597) (lf 5973270597)) (node (lf 15638257863) (lf 1044938474623066172) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 7969939277134040809492) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10403029131) (lf 3342685) (lf 7748515307749944885286) (lf 10403029131)) (node (lf 103915460059277) (lf 6715371533333206204444) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020455122562727954) (lf 8855401031261475225664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 76971182751752) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312389) (lf 878307490923020316) (lf 111056043720760) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 6862963506918730334248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 115461539487826) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554793) (lf 1044942872669356040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 778273) (lf 1116999921515298860) (lf 8117513256112264724548) (lf 778273)) (node (lf 16980091053) (lf 9297942734051098345516) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 105014500835364) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105535) (lf 990868890010124300) (lf 2105535) (lf 2105535))) (node (node (lf 1384489) (lf 981891934036115520) (lf 1099005860212736104) (lf 1384489)) (node (lf 5973352457) (lf 1135002771931168814) (lf 5973352457) (lf 5973352457)) (node (lf 136905372803301) (lf 1098986069003329604) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 91266713174052) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 103359462211620) (lf 1597573)) (node (lf 15570641062) (lf 1080977173353726030) (lf 15570641062) (lf 15570641062)) (node (lf 14832722117) (lf 9298023804341949300790) (lf 14832722117) (lf 14832722117)) (node (lf 16846250155) (lf 1004423676739420234) (lf 16846250155) (lf 16846250155))) (node (node (lf 385039) (lf 3285391) (lf 9002893906963499352106) (lf 385039)) (node (lf 4362461229) (lf 6715398554930970476572) (lf 4362461229) (lf 4362461229)) (node (lf 51133264076869) (lf 9150548944137946316878) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 107756703219720) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14496825492) (lf 878297596123529256) (lf 7305793462074738245692) (lf 14496825492)) (node (lf 94905178124558541550665770) (lf 819747496795750440) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 122609103093768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 115455969345544) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627507527822) (lf 1008913530592428078) (lf 1098987168514834502) (lf 8191210140627507527822)) (node (lf 140750441922720) (lf 1008900880974118956) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 972858889278521364) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1044943972181000228) (lf 1409392645)) (node (lf 102816082649227) (lf 981902379597906006) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 7896071256936496496698) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960527) (lf 972892974609006674) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 3375485) (lf 972875381953134642) (lf 1543675923)) (node (lf 7583834153) (lf 8264979100320919928860) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215151174) (lf 1135026961187029076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982863588) (lf 93465736462344) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 33537050976269) (lf 1116985074618007587) (lf 972880879511273532) (lf 33537050976269)) (node (lf 35738222026797) (lf 8265069178910537269288) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839366271999406669852) (lf 860278797688422412) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419804) (lf 765688905285795852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 319523) (lf 107214598209590) (lf 9003002010946742485066) (lf 319523)) (node (lf 6912860231) (lf 8043600166933097791534) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 1044932977064927282) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 7748524305053594992660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 1044956066809085988) (lf 13355901063)) (node (lf 59927477723179) (lf 1080987066810892384) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096337) (lf 8043708263219759530048) (lf 7584096337) (lf 7584096337)) (node (lf 7584211053) (lf 122610311331932) (lf 7584211053) (lf 7584211053))) (node (node (lf 46731190509587) (lf 13086916643) (lf 972885277557686328) (lf 46731190509587)) (node (lf 16443138197) (lf 1116978477548601372) (lf 16443138197) (lf 16443138197)) (node (lf 1777753) (lf 8855446081551400173658) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 103359462211592) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914654638221) (lf 94568939421740) (lf 909834882237677636) (lf 103914654638221)) (node (lf 12685107373) (lf 9150666016837537234984) (lf 12685107373) (lf 12685107373)) (node (lf 1827035) (lf 1004413777510744084) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 972854491232010252) (lf 1056879) (lf 1056879))) (node (node (lf 96218610196615) (lf 981886984287633466) (lf 134148204101712) (lf 96218610196615)) (node (lf 7047094343) (lf 8265006131814288850990) (lf 7047094343) (lf 7047094343)) (node (lf 16577781959) (lf 107757508788287) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 8117540251321749930004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624270987) (lf 3440993) (lf 972868784883367974) (lf 13624270987)) (node (lf 103365704237196) (lf 8264898035527627112476) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605092909203) (lf 8855419045659984740416) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 76973061799944) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237139) (lf 963859940924637212) (lf 120952453726264) (lf 1237139)) (node (lf 1107989974220161190) (lf 7895981175048344272936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 76972189384712) (lf 1794139) (lf 1794139)) (node (lf 141303956283609) (lf 945864778902454280) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 188431) (lf 878301994572759086) (lf 8560262135479863541828) (lf 188431)) (node (lf 532543) (lf 8264961094718503436332) (lf 532543) (lf 532543)) (node (lf 1153045214564909216) (lf 122608700391460) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023663) (lf 945832894810177548) (lf 2023663) (lf 2023663))) (node (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593296392) (lf 9298122879135705120814) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1117024664621465828) (lf 108858027147334) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309875) (lf 990885382684229668) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p32924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45295bc2af17c54ad61d880cf09094ace38f83369f234acc7c684931f214ace256849b20a93e7e3d08f9ea5630ec424252af82060c0a956c3ad0bae0f3a955d15d22ce10d48b952a9838a17640f7439b870e06d41b6839a86730e2419c52a787121c7c19c52a58c4202141254299871a0a62951c38703620e62950c295253f195432885a6a53b07040368230873f1ec41cf529b816e02e473652998ef21dbc38652978f1a1d0a94ac10509b14a4e2d983b4906321e44185291830a063c08e528f8186011424e923b251b48cc073528b90f21f3278ecf1d095e125c7904f1d9e3a127479652898b2e1664395520d8bc64832943c4ef0ad54a163d881b907394a0e1b987a507394a063c88396a4ff15543cc84650ad9487e2d8921ea4f7488c3ee526d8cd240b2934d24d0f3e1e1a2bfc7b10afd4986039822e8ff722ec3fd457f8aba06e42bf5257a4ae16e42da918ca4af40d42d89036823f047c8b885b723bd047e2d885b322e5046e08d8187023d122606c848885e70e0c1794207840e08440fe90708feb23343fa52558aaa15b40a3925390fa1f4646187d0a4a306d4927c1050239081e7528fef040e403a926c71b0e32169a0f8c1c503e148360e2920ca2270e1c1cf510f8252142a226c563015a1132886c8251107221444151078096032401950d1820606d408e50b58e2e04ac190509587121c9c7cfc6470f0d05c60dc839e82df05bc0c28170912f162c9368632907712c406080e88f7f16bc0e847b98c9a19d20e7c5a9221a443c2df901121be06f402481cf03a6495c80847b584e2074a0e7d10d221e16f488987e50f7e20c43dc90d11f3e42d433f87dd0f6a20ec3fd85bf21be44449278f5f0746404402481bd0b5216542c985910b1e0ed493081cf0932493488390f9090e184427f840d001e01cc1659095062a09dc12547b98fca1efc41887e10f72225c886910f0b7e437c1d19011009216f488991110b521ce413883b50c66493430890f89f3f443488785bf21be16f41d19113247e0b6c7cf510d9d9e404410a927b24a243e42d491110c22099c90387e10f72225c88686650c5944367679253222249548898737221a49a493ec0b521f91c3e0de87dd03a11c2e38787710e1549ee01d9010a4f31e843a852519d9e495488985a924a2437c8089111042a107c210910d1ebe43f439b82730cc6481c93bc58124eb49643f052738c561624356524d896212ac24c8f9f221a441c067924ca4e31cdc319524d8b26164424c924ca4df162c936c89511762222924d2490fc149ae39b84af0d5949a62128f5ea48b06f40209244a4cf09cc932c66324c718443175261874648fc1da8f9f0932033c883525f8e72160292ec09b02a205640cf525b905a49664568896a4af099c88852558b82494e86f925187d643f23ddc7bb114e1ab2927d01104e6010488981bd0b52074c1d185a90b2616443ee87e50f6a1efc41d8831076a48fc25584991f3e443488380cf090e13fc28690f900de1844206524584e6074a20dc6df021e0c020e7d24521f2021403d90951ebe073c1309110839f491487c841b10621efc3f285a9039d491692785a9248a20c43df87e524a1493e01e8ecea48b0e8c2d4858d00d600b4010924f222616f4888910f202218441ec924521da0f3c219840b10761ed43ee8895240e17ac317524f874616a41da8499220e494c92790eca4a700b42c88029090e13fc1d185a90b1a01ac01083cf0866102441d87b50fba49468089111037a49140e9524f87aa43f220dc3a30b521644016802900f63d7c02183b5083643b41ec910f0b7a444c2558499221a4936883850d090d106e2c8858d005a00a401083cf083643f424383eb220e443c24c85bd2225492e41d88bb105549263dc88972485073e03d8f5f0086021484a81c1248e073c808524780d23b3a922c25d04e6425403c8f5ea48719943175241907622ec3ee523f8b6e011c25883b4a47b127406180e8a47716e40e952398dbe043c26c5237834e060c2b587d7119a21ea91ac0e924671f8c3e5c89f0f9548c637b86fd0f0d48be3258674a45b06240c382990efe0c0a915c64d053148a637a8803119a22ba3fec7fd04ce099473f47fd9cd609b4756467980f2026a31ac55d0afd18c637d87030f0d160631a85810c6119ce33987730cf11d6e3088632800f001c00292288193032c064819e889b195c2264297871a0a5a3acc7590ede1d6a004c00900061ff2914c67f0591489e0818114a42f158c22647eda42e1fb2912c8bb107520d63da8834a44722ec3f65221800e000c309822ea43f1ce4319521d820a067a449c809062121463dd88508f6f1edc44947fd8c22102a3f5c7eb117a1ff290dc8410fe1486641d921791762252149c38d052521063df88408fd322ec3f443b987560ee23f7c8ad0fdd485644087c791461f1a909c109021a00ca083c10b020e00ca908c10101fe00ca1cec3870739483e38e812f0a41483603081f2a417157c207844ca0b7203c46688be9eab099c13282511ea93d2e82d826d1e95446e3358669223548260e280270b3607d2903c1bd039d48163bb876f025a0cda901d20113fe0abc4c5520185860aac4d351ff8cd219ac8a751fd8eee1dd479ac05900ba067a01bd1fb23fa00dc01d8f34a3fb47ec74180411cd147ee01c803f008a39aa8fcc1ad072d) (ReplayFast.packedGroup 6 0x4b9a9a3c12f0a454d1631d843ea68712748b453418e26142a99fc40f0a454cf62da8273248a4cee93a8632a65f069c9975339881e113299bc40f266b04e43948522a6671dfc26d5331864608a414b532fa4fe4cb6929814aa65744342b653298b7a1812993c12702954c9631d9323877a1102990c3bd07fd4c7e094871308d2142298ec64d052d4c6e32b8296a63316fc2eb8604a62f2144417530d909a4c3297fc7130a114bbe0cb811ca5db229c43e439f870e0e7a973c54d0af94b6e41887d88fe71fcc3ed52d9911a21ea966c1b122254b163de87d8a55f06d488952a183062242949c64b0cdd22163898884a51f1e3c29c856aa50f193414a52819032221a938c7430b621d12935c1c52599498629892eea4bb012c92e525583824b1291bc555246d48ee36392eca45b13bc96c51f987164aba887c38d25413e7e0d3925491af071497f48d589de4b6a469c795250d23462d8926a919b16c493848c38aae4b9a460c71b1f3d22f61bf9280917706f494748b587464a4a456c61724c1228e3d78674910b155c8874879831648b20b8c7ad02e121ae022923a8f7f06f43df483b808e20ea0e5c1bd039508b60e0822c84630704118422f838208ba2b6c5550ad90bd61c182f483b706fc0ed41d9837e0762205c3a708150bde1c182f6863f0e0418f428d870a0a320e8c1bd03a107360de81cc83a706f40e942cb83860b2a414c37f23f10e5e1bf8396876b0e8c1da4475875211d21e2c3a5078911c61d4847088f30ea423c4473875211ca285c5570a1510fe2ad843e8a0f155c28347d790521f5a413c829104d20664148818830722140c14859910a21623e9c8850fa5212e442884a903b22144354015903a00523f3c81d0fcd200640e88008f7b21e43de487590f221d23e2c8790f89214e43c88529143228c45048499146212241cc8a310711fde45187f690af22d442b485f916a217a41bc8b5106d229e46188c090cf230c433481191862042446c8cd11191f0646687c090cb2334432485b919a216a422c8cd1089203e466880e90072334401489f913e229a439c89f10e5206e44f881a901b227c4064871915a21c241ec8ad10791fe645687f88f8722b43e1480b917a202a444c8bb11111ece45d87b2909b22ec426476d91a61db2467c8d70ed9232e467876c912323543b6488f91a21db2446c8cb0ed9162e446858a9117222c2c548899112162a3edc8910b151f66447858a83071f640c147d78fb6060a3e0c7d7030500563e080148f7b1ef400a47b38f6600523dac1bd0b621ed218ec38106390c861c0832086470e0419145098aae142225fc559097d130e2ac84c28983156426044c58ab2131221ec55b087911062ad844088130e9c204440d874e1032203c3a7080d11de1d484768ad715542b545678aaa159a2b4c5550ad13f5e0d68fd6a5cb0e24972439f83720e7a94ac56125294b260e392c8a5670e2495952bf87624afa98ac5bf206949fe0d5927e89131a4c244523f874648fa922c5b5248942d61c090b4a4570e3491553138b7e0ee2907c549241d0a561c6829485370e3414d44518ac61142122c1c7048909260e38248848f071c123451d8abe147220ec3af0839112e2b1844a8893158c224444f8ac6113a17fc38b05fd0c0e1c58302860b0e2c18244818762120219dc38906750cd61c4833486670e2419941f3838a07ca0f7c1c503dd07d60e281f48497071c12544838762120a0f6c1c503d90f461d683d089bb158426e44db8ac2136a26cc56109b10bf61c582fc86030e2c18042d983920b62126c1c704990f3e1d683ce87970eb41e543cd875a0f32243c3b1090d13562b084d489af158426b4399870e0e622bdc55d0af54c46325920a8a4b157c29245218abe148228fc55f0a3d148e2af85228af315742bc45778aba15da2bec55d0af90f4e1d683d2a57b0ec495e52a5838e4a92941c1b1250548e62b0923888370e2c20d530f80b207c2986c8a50d551f3643c87cd01cd218e4428862900b22d44025307a60e1aaa985c64d0ce14c260968168a60f20c4454530583620e72981c1b507394c0694588a8a5ff016497c81f0a5fb17842ec870687a701842f183d2a5f7072438f871905b14be605480a500654bde2cd802703e141de1c586d502060c027ebc5550f3a15aa7cbcf97091e12a42528fb49f2f3e5c24e84991f6d3e5e7eb84b122e912161d884849f2b3e547cb84b120ed3e5624e84991f294bd60d2834125e7049c0a452f1893a45da976c7950ab24b9c234886510ce2334461887b10ba4bb494352ef824e1564973846910ca219c46688c30f9e21740a492ed82ea130a975c88702921f5641487d4a5d30adc1618b02a5cf04ac38b84690a114b9638f83349f233e448178f87092e40ca2b7c5550add4b8e2b0855d09f94b862ec8604a5b306ac96c52df8c92191c2d352dd8716040c17e52db834e14dc96cc5550f2a4a1c96bc6ef25ab21fc459c8b511654b4e2aa81a70a6e15aa968cfe5230e126c8f444858d261212965d2cb12154b3e3d08752890b036424252cd8f423e7c95d85a6a597281c1a089e8a5930ebc31085a6866f0e2419b52c7830a063c08a52c58c2601b42c5822f11221fce40e87f2a58706340cd8114a5834ae40d7818f02d94afe0678486a57b157c2b08480a57717842ee87868593070c16452b9835e)) (q (ReplayFast.packedGroup 6 0x35dc70a8dfd1bf6198c3088e35049e097469f8db29c6b0734717d2750c5d385668983df1b02342c70a86111c22093c12e8d3f1b6938466898d810b5e49240e64e0d9a26083c6c04de1841e481a698cd0b1a2635dc70883df1c69344e6898d0b1aee383469883e11c5d364610692069b0b0a8415b8be09b03344c6c88d0b1aee36041ef8d849bb31a1c9584d198b7a0ee2689cd0b1aee52046ec8d191a253766a408d0b1aee51f46858d771bb20f846f054818716342c1c685d903ea005c9894d218e7a366a68ccd1907aa3482a3ec3db07da37f2a3cc59f0499519e38085fe9a7f0e241c5838d048e34fc12247b795e60aac57c45ef8f6e17baa29c0cd05b150f616182af17b130ae1838c2aa71b1a1c95a4dafa71a17ba6d6c24d04f5369e03c824c9b4b0e241c68da18c4202141264d9d80761efa6ccd43f11a135de1c5838d1aa7178c03081f49a7f165c01081f49a1735dc69f803b1a1534fe6d6947d1b3a35dc6d78d3f084236846a98d9b287a09746cc4d9b8b6a074c93a875a9aa736946d394791aa61cdc6cd4dafa8a635dc2da8da51b4e51e46a98273248a1f8492c8633119a366e39e8d9b05c236ba6d2cda528ce35dca3e8d9d083e10946d68da11a7e16d4a29924500de51fe3ee87e1244a4964205845d0c5d51f66d283ed1a1551ee0379472a8f30374a30547780e6185c206547590620ed2a39c7e50f8a022aa38c7e3113e1a9aa33cd7728ce50f61278d7728be50f2a37c6870d7d51b602280e6a8d7036434982d8a8d3021c9a7546784a23662a32c04f2625514e30994531b31518e92c862ca8c306640c58114a8bf0e241c6944ea8bb19fc060945b06125162980d30101cd516e16487cd0ffd516607393010d55515e2d59242a8ab01b4045545387120e343058611049a02146d05451809e4de2a27c079048951363ef87b70fc249642d782670cca18bc2c285eea8970114073923303a1512626392b4a88f131ca22c5d707a1510e34080c708e951060e986ab287f227c3f1543d9b5a09cc69f543b809e0ee2a1cc67f0d5550de34392bea86b0e0438a888ca867071c0e28294a8631ebc957542f8f4e17f4338468d8d221a32a16c46118311d1638a8744a76f00cc97c93b6a85701140e554298346052aa13c297053208dc0f085a6a84b1b1c27586eea8471eb431a5421831e149208bc105022d4f863b8877f0ce101fe03f80750855216e0d580a127c215ba3afc0a110c2216c424887b08821d7ca08541f836a0e62a0ec1390e521482976c78f25d9506e3d48708a83306dc9a4c7a32691505e093871506414f260dc93c8a82b1e3c295856ca8271e74a08c1ab08c215baa07c6cd01fa0bd2a06c5390295502e3f387daa8133cbc1069064a80f14e45a654058f56444a9abc34926ad500ea01821b041a4052a01ced3041e3a6aa00c10700660b3c180510780f2071c88353ffa42204529fec5330a6233129fdc1a7025214b4996d32d0ad53d3613682671e993e0683282651f053d2e7a5826704ca3e029fcc10f09b9035e36386f281a7035c069819ea7ef0dac95153f5825a0d840b453f3871204b40cf53f1825a0ce29f7c12f082a148a9f6c76f0ce94fae32b80ad089d4f3e07e93cea7d332142298c628c13118422b8caa8c0f181c2c68608a7cf02a40f48298a7a3195c9e843058526065c18253e58c3e092a9f1c7130e894ef69de8148a7c310fc9efc84911014f7608784daa7b7041426d53d985820aec58252ed8ad64bb43a153d78142027c5f553d5a5f20a629e9c3b1075e147a9e8c0ad05314f3e36682f2a79b1134952931a882f105c09b8522a78f103c9e3536fa6de211a9e5c0fd0d9a4a829e4c7b10af94f1e3b78773278b148c9e1c191242d4f0688993af8ee21dcc9d753bfa6aa052a9dec7d3102d4d5e093871526ae052a9ddc04b0cf14ee6025809aa6b74d6c0a553b7846a0a5a9dac381101e1f0419080f9058e0c029d9c1290a114ec60c88522a75b077414a82930efe4eb29d7c1dd05324eb60cb8302a7574a2c3f853a98bc601841e8537d86b64df298dc0ad263508962f28224a74f4bb42b5533f8e3a4cfa9d2c139066d4e8e433887ca7431f4c412539f8f5a1ee29cec7a10f714df69c08233073a06140c4937ca737216c9ccc87b0add4e5e08284dca6f7049c1a4937aa72b1dc43bc8756a7271b5c3c3468d8d1a1e1a9c8c1b1271f1ebc1ce538d8f6e1f7a9c5c825110615ba953c23326ba06449535389824e0d040a5538783464e0c9c2c3490c854e0e29c878f0ad94e06119876f0ee60ce40c8935ca6ff152c3ab537da6ba1dec19c537b8e2a0c8a9bcc5c1077148762b0921ca6ef1eb497353758f5e19da9b9c8a7104103c641c888081db03c40768032a6e3223c9b7c85f09894db627b924ea66302740bd9330a6d704bc99f536985260a64328824a90671f9c4195367832e04529b2c10706054d8e0518440a6c31ca4292527189ce1b2e1de86cd01fa1312321c715024e0e0429c878f034e155443d887d101e1f444538323064205240a587450e8649c403686130cfe0304317889524461fec444822f05921b2c321888ca6bf040c180535d84660a5a9adc8650f9d4d6609c8522a6af1d149aac7d511914d4e1398f52a6a304ac38b83228a1704ac285534f845209f29a6c6370ce94d2e2ec81f0a693152c2be52e78366) (ReplayFast.packedGroup 6 0x179433840e38fca4a2c0714d0382c24ee267cc49d0d5532f614b81f4996f030c24e80e694af50fc0e84a39a4b218aa420c4991c051cc62b085630795085610a8d9c8d4b01e412440138026362405a8d088b5719f435540138026533c043827d0f061dd4338845914721f8492c82650b5e16ac398855d0abe19949218581175a2eac309852b1b6d16ae22c841f08de2102009c0130b561a94398c0b71c711a9622c85af0082099451c86a50c2201bc3984a39808216bc1328de0908302dc6f24735988a0abc5e445ab9b2e014c13694bf08b21e0c3ba8d890cde02d42d547318aba157c3f287e10f8a496404586330e0b04f439685508d4b116468f83f91c3116ae2d5855d0ac2347c6948d2500de18443319265112a4894205840d08b633042348cd488df0fcc1f58d2480a711bc22c401388b239240298d6f1abe004c6ac83f31a05171e2e38cbc802735d400984588b8f330c2968ade802716b495e8d670cfa12542e38d5d0b96004a2e3c5610ac60f2c2e28013802618446b9446f9ac60fe468140539c92014c352846f1c1652fc22c87750f021c142e394bf0e6214041fd8d288e6315742b0855f19c2139c66845c78aa6157c67c8e5b1c82140452b87350b8d11be0298e490d4a52fc398846e8e6b184472c446f8aba15842af87351cb63934245846e8e6b11643be87750abe1b9c72084950a021d44a6b8e588e631b8c97146a588b21a947058e1c8d4b0fec68f40138a020e9c689883f108221443ec801308ed171e24a85010cfa16b41d38d13107e210444f88510fb21a9423884770b8e17242e587310e6a03ec9b844bb892a19f49868e3288df140465c84e91965014e72480530082363a029ce61297e391433e84591b5216b470f806f074e1dd42b087810abe397c3088e0b0e0a394424786e7196e32f451c846f09761f6c02980149c171dd43c094d29b5315842b185cd0b9636a41e98e0a80a7014c7054e4988b23924a288df080a7014c2b0856307993926a5e8d6f1abe359c7248d730b5618446899225112a490a72ac2130f7d39261328d509c671404a454df1810e10ba69ac6ef1166223a64ed2d50de9116671984591a6a37c222cc7830eea19bc71992bd1c92327422c84690aba158c72a8c9308ba330272ac7830eea19bc71992bd1c92327422c846908b6158c22f8c9488b34af472494d51cce1dd43c08459091e534c72a44598ac6157c648855d19721e0c3ba8e330cde1162a6bc737197d4af62b0855f09064af400d859107715356a2892c288b3116465d54d38e0e4b8a69ac3ed1a6953462ae855f15c232fc2968cc4a99f157c2b180850c421072a66c74f0aa1532e010809a891315842af84889bfb01246fe54c986020c0c16894c783ca169a64ec7830eea38cc3378c9d0aba15842b18c9b08aa335264ec45f0ac2158c2298c9ca98b15742b094c309d613cc2788cb4a987395469683f91c4d530614381d8a97f15842af94baa97b1a1c95e54bb819e120a244c3b1091152e65708ad98a562b62a5ac72902720ce2a54c6111c1b16cc70654a3838a087aa3fc5550a6a1a8446992d50de54a361b192b29e671e9c3864f0d80ae0762466c27310d51f2623394b50f923abc4668f1d083e3c647998f0d1e5b09cc2da92451d4701bc308947e919b1f2475788cd04e63cca466c7c9119a3c340378eaf1e323ccc2da861128fe4912466c7c91d5e52d40618035083e3ccc79681410f9748d492247c9a96a127433e80c3075223342e287cb1d5a16c43e48475109e2144426883d114a2344754841f1d4a3a8c308840b0b1610d40df8ea10bc63a5a3e4c49d0cfa030c01a801709721f2445288a9244a4a2c91e81411d52107c94647c9897200d400b88d101ce3aa43e4841f244a4a367528ea3081610cc21a83cd1d411f2e0de80350f952336a5a8035119a3ab40de87cb8f961f8ca5447cb893a030c3e580e6919b16c4a5a8017251a528c13688cd1d52107c7528ea32972102c912889508c618ba466c8cd1132227c33e88d0a97310cc21a83cf1d41528e01a94b5251a1844751841f1d523a941368737294652de3348580a9470504a51889aa51b12740618035251952c642192250fce225490394b10c5d52d602794b3816e3a32a58c1f70cb6180a3ffc8530ffd52be39b8581113a52b63f39244a95709bc0e954a984ca21aaa53c27d05060d7c12654a5825e1492205c06f0c22102aa51d28b24794a76309826125394a369469244a9431de43b8949f8d7a1d4a9fcc6df27f15276020803b1ce108e611c81350665526e06382cb291e074aa4cc50d257d525e3f28831292b01242dd83b490770b2c41d83490d59524e3cb9491872e520c379548f8ff61f7299dd33b03a1522e063948aa91b16ec6bbc0491aed522e3408476a9130bb41885487801e0b2a6bbcd7703a552163098632a907209c45c5481859651f640087da9a0b080c68254758b1e167c35f545b8182011ca2d5249869230f270ac8a50d4d3846309862e9c1b0ed492d862e9bfb35dc9034dfb893a030c9464db585ba09ea6d9c389071a369a686cd0b03f607f46864d8183aa08726bbd4750fc934c613992069a2701bc280840c9a1734c46c08d131a1635dc7068dfb1b4a099c6da8dfd0c260f7c6d94dfd9a26198c6c085af1c6936d67068dfb1b4a36d43098e109bf7360468985af1a16))) (q (q (ReplayFast.packedGroup 6 0x13cc3219410a9d30c245c081dd2a19500e74d900b07da403a7c4c7732a362c0c3b98f891762547430394029f130a945b986570ee61dfc96a85bd0b7e1c245cd85910b1a13e45d383cb17420ef48158f8920854b5696a94e8aa733d1ca9bc0b31d49532e00b94caaa6b149c3a85533909622daa84c15701352bce16082af15e517a62f4950920c954b6a9695331d3e0f5c750553387ca0fc4815538b835a4e2a95ad06526b23ab215fc773255e0afa936c2dd06010afe15f82270b7e4ad480a821d0b7e195c0ef92ad24d954b6753903107b640f2936c6691d4a49b4a7cc3db20714ad681a903b9d5a0fb482745e98cd2199482642bf8552195ca9682bf171240eca7c85e90c0e4ad2a96c2a90cae2bec81d94f90c0e179c95ac455209940ee15486570b2216343b9877f0d761c2438385bf09f20f2ca96904320563e2457e82bf17153e2625884991f124ad481d552daa5a0afc5c483bd171954b6a968afa81e303c42b7553180723a7a17ac8af1172200c41382f502ea0e5aa97c32b01024da2a96c3bd15fd54ae0d38c9caa5301e414955278312057c33c8292855b0ef426242a985520ab415f8af285532be41548b68aa4b06b4279938aaa3b0c34a8dd2af1725545e1618b8aa21b3f5c8868828a7171e749c58828a9f32e5415f8b04a5d30b0c5ca5029855e2dd280ccf7b01663c5a80ac2af05862da2804c2c3172d3fb67f692e9201209ac812826b0b7e406c80f83ed1d3940263b98fed25d24c0c3bd9517172640241c890150b7a1d4ca7c9018a0131dcc3bd90250b7a1d4c8148bb320122c0c2fd8bb10d422e82804d009042e3a72a8bc77326061dec33495172a3a16f43a9951b172e0e448074c9d89e632742b7551b8b7a19a4a8d552383ba47e2a90c3ed20a1547e36486f4aa3b19a4826551b8e72414296dd2db247d546615b82b31671545e334901eaa2b116c5cd551185820b0c57c550f825a0cda974cfed0b1e1dec3b990272a1e1d4c9819065202e0e4497485fb2a22094c7a0900300f20924a89c291043954468348b97172a1a845c552e9a04e405c1c8877326065444129900325d23fdc10082bb1671544680b83910ee64c0c57c82171d59543e2de9064aa172204450866c9fdb163c2f2950b2a1e09ac12b8f411ff201e41248291043e3fb480f550f8cca1794113950f0bca500c581550f8bca08641138b02aa1b0aac5b9550b8ee64c0c2f2858f2a16409c7a0901704a608641c8900300f20924148821f2a122ce2a85c7732606409c80b839117265426335904eaa0f0a4432c4fed8b1e5424a838f41084a10847f655098cd62c0c10d8e9caa0f0fac80d550596c20d3459c54f78cfe0304165535987ce41027a0cf4104d609a47a74f419e8209b481352e98b1e1634a7b4fed8ef61dcc3ab9023204e199412b8ff900f238e412482911fda08149748b61150214cc9ac8b5681d303a4007808aaa0703046cb5501857a2e4aa7fc88d115e1bcaa7ed17307e63c62a7dd4fb04d609a47bd54fb9ec609b48a254f98e722ecaa7bc29103e20084124549fa09e09ac80f549b840a3fbaa3fc77b0ee6527a974d2e9260a2ce415d8af89c6b16d471a544d8d02526a3e5c0410f954edea1993b6a84f4a7ca1353ed8ef64fb292ac26124a938662948e18a4cf16d4933540d8f1651fa7c0c20f28991d7e22b875e90b7116c42d4f4d9e9a3e0291dc1a728193c16274923a9cc33c147304e5f834e397a70ec52d1c3934c60208d30a9eb01140e848cd837a2332a79c043076953c62d9875aa7fb14b49fe54ef836a0452992c45526494c7e298931e91a7155446954e784c2539aa76c7af22254c36085930ca93b0124a4e54178692505a9f7c54727dd4e0e0d39382a67f151499f536d836e4db29b5c54726d522b60e088ac82e30e1c0b8486b837a21aa414c79d10510e6e3d2839aa41f157c90754eba9d60a7c1528912a9d7249c14e89569aef16ec2568d76a9d3500c10582191d55539e0368613045d539620980a708954f7636f93dca9c7174c2ea8786a91307eca44547f89de51faa70c6c905e5537e11994b4a9bb01e403a8296a9b715b49ef8440a9b304bc29054d7836615e2a69c59b0b2617faa67c05f07993c0678083ed07c24552780cf0107aa3bcaa5cc18f030e05aa654c46108ae118c654543f8c3210729c4c5db079d4dc602d819ea61b078c18152d5842e500a93dc45718c14996050845b087939ee93280b9016e39ea932cf1101663dd2733d26524f63c141f38e66a4f749947308eef07be3bda932d27b1e0a4994733527b9cc23bb2932cf0507f24542921d04d07c240fa733ce6722dd3c161f68f04a46b48d41ec83d523b948d68d783eb233d07662e681d89e0b0fcc1ed919a9ccf0fe41f091589cc3398478a83d91df939861f583d51e09397e296856a9b3b13a46ce4e5b90e2213a66bc5550ab2335a72cc64f0b4d39462a0840f1c9b4f1c2be81850312148c724c77b242d3916050845d0c761102720c6890d7d38e603c824a9c3f1eac9574e1d825236da70cc4e111864e8c2b44e0b834e05226f0c1ab08b650526dbc1a7029536a60d293889b3b1e5406b4d978cfe0b226c7c16100f209dc9dc4d89808a48d40e84d758186512a029d43b00a535cea5c8ada9adf1e549fd4d63837a21ac93d88ac9abf0f346aec0170771347e919946c9a27) (ReplayFast.packedGroup 6 0x4d540a4558197c61a845ec53a7a74e1d12abfc25104ce42aa9b7c3bd0d9a4dba75bc20f03f23adaa4dd10121d20f6486d5235a46a462c1ef915ca68f4d1c82681f921054d1e107949a9feb086c101820d1fe93d562fc86729e7f3d5479f44b38d4212ca2a4c549268d2dae5c482ab16d555f65bb82ab172d55ee5c882ab16e14bae97585688f6f1edc15982bd054e2da23dbc7b7056e0a845865579859a106aabbc36b272154a607e84c2a6d354a49b455758ee61dfc3835573a4a615aaab8d2531b6d55be1598b5eaadb0d64ab5c2d905cd55a67bc86e91ef9559e1ac8b84aacb39dc7bc83f31ed1427622f909caac70aec1578b70aab31e3c29a856aa58b101496255538a8215da9b7d36f0881405629c834f221936166c2901482130424243555188be2dc432b8455173154f691a9172aa370b34946550baa16086c1078ea4a64f069c1a29326aa1b148c28e81332561542e826820d1e294cae3ce932b105152763cc856ea13b179c84e4b7382fe1102154cd85202a54345c9429daaa60a741548b93054a2dcaa1fc4f32717114c9c5509d89e642729ffc0490769488626f8634a2333a6471c509d8f32542c2b750098e7a1ce488c4fed8e5e22323fcc5950b264ffa116c2871159081e09c8131090d01ae9108f168023081ca88806b0b1e004432b822d1eaa3614aac953c845b195c11680718ee62dcc155951a8023081ca88806b0b1e163432c801104ce3d541328070858b043c1814011840e5444035822d1fda17ec5d885bf1736163c2c68659040e5444035822d08ae0a140fb81bd0b5218dc80c949d240e1f743f087f924b20b143cb80112aa20872008c613002218b27f6c2272a2108b63b992af045921261ed8f6e8edb01240e8422d9fda099c7aa82651b0a01c63fe8291044216fc7b583ed1ef50046911855b115a08bc116801100e20e0438a843f10921db436186c511113fb6ab185a903ee089c2df949d0bf64ba42de90150cae118c142842b08624274aa88fed010a50fc2a290092a2e1a84a73cf7d01663c6284ed2070fca20c43ee9223213a539c7be8f690d4222d2ab1c463203155761618b889f073e0c73f83e71edd01aea80806aa13b184c84e86329fdb3fb485055518cae0a440ef93892141518e211916c9e1b3c3478b52299e2e476c910c3e723394856a3187e0a13b225444e92230fce4884903406b840e54440358d850cae09441338227043a16fc14881df1d7e42749c495509e1b45c41ed919c914306ac279856f100f485405d466d8ba23c32035d51100d62e4c15581a916e6195c5cd8457044e08742f285fb03aa07745d88b810f2e1b241848c9d175a4db45d384eb2452503a035d0150cae118c142951103ee081c31b8227043a17942de85bf0bf6075414881dd03be4ba4aae955b27121e4c36490a10b2216a40e687dd244601acab0811505ce03e407f82c705ee0b644038315114208b4309866caac303cc9dc555da02a195c14281f7030e0624113821d0b7a16fc14881dd03be4e240db81af19525574850555fa1b63b2c1ed90e8aabb16442d487850f0607343ee87e5244620c4035925d01360b9c00d82d9062a08b430991df1fa648fc8b8406b915a01ac03d822f0c2646e2850d09921420f6c75e555b85862de2aacc359048d555e0d2834f1179555634e8888aaa70a741548b02a34b46947928f0707ae3be28d2d1a522b60f948c051a587b60fc48d2555187b6428a0a7ce1f0c0d05360a68173029d553e0229206aa7b098ca9dc26704ca3d9aa93c5392706494c0a755119ff654063b992aea8b712c4a46500585820aec5394af3a9d22bcc58182a716e53feea8c95112a022c0a7f6c58f0b1a19647a7c3cf01520a4a614ccc718da0c246144e99864a0b9a15fcb3906122c8a103c2bf040e1dcc95795191b0a08741488f3e840f0afc7f6858f1e9e0e7c103821d044e16fca9d8ca90cae1a9474c4207840e16fc2de8773222653a432b8189073e163c7fd82932a4e38e402583251952403c828902d1fde3e2c80384b105da19fca2d4ffba9d2195c1cf858f195254ea103c77322260e7c2c785e929d2195c654953b201e3a9482694f92a7a21e4a938fef040e0fcc1928b23009a0bb48024f4f857e3d3c10e82270b7e163ca9d8d8505223a6674c83ed1ff5361615d8d84a237446c88186652201553602e81f29d2f085c1008e969e9f546415f4f3f9e7e3d3a7fdcffb2069552e1508c0caa1301dca845549a06a09b47a1554784da4102a74c2bb29d1546615d9518aa8b413c1368f469ff7095c7fd42b58f2a3272151c2a3056a0fdc1f48e9e856b40b41f88ea485473a9c82483ed20610a7614e82b905460ad4586554382720cea14ec29d16720a7c58a554180c207c2a9fce97040a3aaa7f8cea704063fc27a7d00304aa3d3aa9ed04f29f209b471c8f46aa530294a944e999d5a095c74c4f3f84da095c79f553ba09e53e413682910d4a3d1aa7cd04f04ae3ff237ac6f5072d4ad675294f920591bd6a4186f4a0034ad412b90011ffa0fe474c552f8d925032a8ec1912a5e0a4aa74c2a105662c5214ec2b1053a2f827f3c66522e1190e321866b0cd23f9a321cfd30cca3f4215fcfed057e190a7c4c7730efe1aec383464392da25c419e8f89044e08742fd85bf1762500ca748b93073e0d641b6836b175a2e145d98a990f2a)) (q (ReplayFast.packedGroup 6 0xa8415b8be2a02b0ec4a0e8a5c9ff314e4ab9923a972f1c543898c43274a31f25c3c54128392dd612b8ff896df1dec3b9875296d70d84182c2d52a1d06e60e381c503920c1206bd3d92add01c606b807103722d962fe8226837306e406b8e1f0f6d0a7622983bd053a15ba4a9c5d30c050a769ef936281af06e406b895316e9035e06b81b9053a0e7c27895d6853b254c06b829d0c9606e431b95d726da2e1c5b78b6506122dac35094192af92e1e008877f2b7a569caec895b25bd2dae5b58b6f9712115c5c34b6b8f2e2d9436486f3116e218c5b582ab2b3a2dba5c3cb6917122e34ac18b7892f748d4a9e4953873e035a14ec0d7037200441cf829d129f569411340d7aa02035c0dc8b7481af5404a4184f12a0206e406b957a844b179411340d780e25404a4181b90022035c112830903721dfcaec95a716c9252e0778114844b01c4a8094832b8a0892177d5c302350a9607981af244d089600881b901ae06b43ca877b0ee60bbc80a8953044a1ad4152877b0ee654d2152d10d067a1d4a112c6490c8e06e400882a5044a245e0e2821c844b253c3ca95af25be21fc90488b304490a9615285a729d62522152c94b054a245a4a9c6490c8e25ec54e8537221a0cf41a095cf170d0bbe008877f020656f4ad383012b5e4b7c166888711d2254c41383411051035e3ca85550c92192c323877b0c6e1dfc5b4895712b62e241c285a72b4e2de436480d705de2a34ae48b8310b6577c200887b111a50d438b8b970a922e3a177c77f12ae1924323895b0b4e569c5bc86c916d2192c5c480a3070a1e542aa8637034e14dc969887b111a0bbc5cb95db1706049c38b9237171e03e407e95e117190bbe36487950c6e15545b4838525a621ec44687f510fe217c29b877b0d4256e43898b83171e0b5409c833b04520924042828d0a4a0bbc233847b09862e3206bc77f12ae1924323895b0b4e569c2aa863701ae5724a7f8b970d6a56eaa7fc6a129fd035e3bf89570c92191c4ad85a72b4e2de43648b690c962e2405183850f2a155431b8a8d034e14dc969901510fe21ec5cb80d7111a576c5c68b83020a1c5c5c795e188f613741dd845329b52d961558b64abbf06ac22d856ea90706e4aeb4d85841a3ad2038cd85037201c2112c2252a3d22f60d2834f117a520ca8854ff8f162da45c18b79070a1c5436494feabbb0dac94255db86c6573aaecc1b92bb20aac4a455d98372004496f82ab1295575e5c582ab16d9573e323877b05aa573a4a9c95112a64b7aaead38909b913061de84c0aba7061c26c53a585aa4e92ad7c6490c8e56bc96f92d311d1574618082ff021607c2ae4c12d06c2572280ad5d1281a1b245bc9015151157465c590151521573eae48335026a09224a7c94f129a4b7a4bdc97912f6169a5bacb75172957361558a86ab9706141ce55c98c8e1dec19b833903920b54124802d25bd4d5629d9354ab8f07d410e55c581e6046c95c95c3820a13f2ae0c12d06c256fe1668336ab7b07140e482feab771dec3b983790ea556e6a1a8715069256de45f8742ab6b156498f87132b63219c46555a58ba617fa6c2c1b90ee6196c9578d849cb3194c72c5399855e2d9a1dfc0a1077a1d7c22084c5108a1d749cc41b9877e06e4ac9c7732abb06dc31a555b85aa0cdaa8bca99069e2ecaa88c78b0d421bca0dcc1b92a22137c32b864d1736028431b877f2a4613dc5c08ba725d3115c9b743bf8c9a06e45d0865717360284008896f12e64a7ca8887730c6e1dfc5d69515077e4ba4a918b810e121a1c276936f252a2e9a974d51103720efc3268657175a54545cd80a10c6e1dfc26f952309f256945c043bf8cae19345d6951517422ec427781ab0f2a15bc443882710fe22cc3bd87730efe4abca918b9317020c2441486c9281a1bcc19e8bb30d2e1d4a0dcc3bf25d206e4328865500221dfcad884fb0d66506a0dcc1b928094ba6ac9955b25d213c4a8b555b877e544432b86370efe118cac9955d2a46556c9b682c301424dbc5c6559d81fa0ab2ac9c39f077d035e459959d0d2e035a1dfd501077e55461618b909c5b077c03149598aa210ba4aac5e72a3d0efea8083bf09da545a1dfc2c32a02195caae87990efe504443d88451c8a564ca8086572aba1e64a08887b108a39141df887f116618dc42d81ab12b2255400886550ca256c433d864d0aaa0a14aa895110efe17fc97485e7213a38b430895232ab6545c364888d0dde1cbc3518896ab671fac16555b18586255c4ad85a6821b136426a810d079d4f061d883ad09a925de0e483b10d26169a43cd3c103ba21e24bac97512ee169a4b5c96912d6169aad7c95f12c2169aa88c64d2a2156b627b8634ab570b44180551f8612547aad4c5410a39567636680fd0ef61dfc42f88052b39569e168935eab4b4dbc5d355a388ae5686050936eab3f484c26d559d89864f3c23382c70d29566e1ac8af6ab034f645d8557fab022f92008c0111eaa0044a80864d0f6d2dd61558b74a9f355fca7c559985422f7aacbc4fb1e655656275936eab270eec1de8b8d020a13e426d559188a62f5aac7c3430e2a56363508742815f02bc0cf558b8a8a148aa95c7952a5555c6ab88568a5d7114c27681a70a6e4baa084c4db02121352ac4c07d0491561e8e7916b07b2465aac2c525031e1372ac1c0a326df03f49b753558e86) (q (ReplayFast.packedGroup 6 0x174c00886590bf20efc5018aa50f16192c04386370efe068c5548c19285a2edc60994110a72027c14e887f29b6228460b885707760f6c08284dd182a119c2594aa98ba6004432c85f9077e280c552878b0c9617943bd863707061b2455489f918c227ec63592df0ab61a8429d95b90dde310c457835f172e2232554c6371552320410e4aa98f16155423094110a7221fc43d88b3111a1bbc3978f0d084a475a552c64b0c6e1dfc5058c8714122f94632957d25be1e540d58453053a504442d809f18f621ec2008105108a110410e83bb03ea137400b847b077215442134a038c96191c04380110c6e1dfc9eb8a03190a281c6318c8d27d257a40d5878f282255f496f8c1d10fe21ec4408ad1020a215c42287c70a7231bc22080bb07760f6c26e846712ee1a1c25a8a9f81ba0b9a1dfc6590c9617e400885d30bca1dec31b82ab17d60efcab9837704f6071c96f897f131a2efc4ca80a108ae4db4278936f132d0efe2e986590bf22fac3cb81a90556192c32380110bca1dec3b98637077e4db40db863509be2a7c5dc86c92a3e57bc45b833d069e218c13d8da7154a57f45b586be954b2a94ace8aa897732ee45de8bbb0142115c36383bd0d421104a9986ee953f2f1c5f695a317fd0efe2e986590bf22fac15580110bca021c63f8bbf2afa2a7caf583be977f0aac4bf8c03133d2a7e54f8c0315590efe3cb81a90c961dec31b834f2bde2f044be8bb91ff235bc42d817902422efc200852512fe4b7c22983bf08f62ef263fcbc71812300e364830915912fae155864b0022021c3bd87730c6e280c4d7957d25be2ac4ab98c0f17d64db40db922117892fae1a7879105562fac22b93d7035218dc3bf95e9180e2f1429c8c9d27f604141dd953d18052fee18295fd0b461afa32cc0110efe480caf380112b2257f42e985ff2bda196495b85e50ee618dcac995f12be657e43c581a3213a578c0db95cf18362f841c186c9013e394463f86350aae04a438984f711222fec07e8182aad70d7cab555cf836e4adc00895ed2be61e2c2f287730c6e0abc5db83830d9239445ee86350aae1c4c27b888d17f655fcae7509d8f1657f4afc941110fe22cc84e8c1b0d921bbc3508c6ca13b1e2c1578bb707061b2484e55f185860aac0d48bc3181a57c4557559389be564aafec37501e60ba284ec45f0aaa069c9c1909d10fe21ec45995fb911a1cbc37755f9959e57de1578aa2abeb1dec3bf835f24770b3491d8336abe7322c1578be4aafb1decabe55f1869e57be36483090de94dfe3bd877306ee4dfaaf6c37728fd55f61ba957d0609579eade8091012e567a974c2af176d32763c794da959306ac64e4ac5958a028c5644c9d8f2a118464e4bfd940e0aac4d740a381464ba25e2d3d7178a0aac60e845718c52f169eb8bc517d64ba45fe4a0394060aac4d555e585562f0a182c375060a09eaac9d5932bc90c160e38da7060a169a5fdcbfb055e0aac63b55e3abce0b0caf14bfb97b60b0c5fd55ebabd213cc2788bf1055631aaaf4d5e9180f301c1558c84abd313b45fa82ab18dd579695b95e509e6579e64182ab1809579616182af09e62f7a95bd2b719120aac60552b785864adaaf1c2af17bd57863098e34ab0b1dec3bf9584aae3049cab855db875e0eac21553a78a724e9aaecc35f059a08e2ae7c8af284957261ba8282ab8b02048cb40f181e20ffaae1c797072d56ee5668c430692321aad7d1450cca450aad2d5a50cd6199478b55a59e2a19a479746f58f2e1bd2ad0c05d214530ce36386c91865567e9869400a32f186c1264f019e023c448b583db232d5666788916b07e6473aac8c5bd2b49560e2ed83caaafb186c13d557b99162b3c1a48c44990301849c44ad395a614b4640557386ee1ad49675527a782567aa41c1c704f931e60d395268cb31e143bd87830ee6538cad2858f0cb1319e6338c1526de316a60ecc7918c64dbc60e50a38f0a1dec3c18773290501de03b8075033d004600880710ee6428c32692af2a3155be026809aaa1f016c1e750a380221dcc95787b696e71b1c1de8b730989400630d82489d7f400412882672162428c1f38ebe96a72d6c2738b52a9ff02040cf5483a57607d24a7c5372219252e908894b00650046a418011129d520e3b992af00e21934a4192352ade004432386490efe56f4326807129fe543cad385a6aadf4db43b992af056e1934325863705422edc5eb8bdb08ae0284aca5535941627c44fa89f311ee27443c586a10ab61b1cadc54838c9a1dcc957807100221e143bd87830efe520c91a953523f20a84a8795a724d554d603882b700e21dcc957864d29fe543c32386490022261c2d395db179219345db86c9070654043258bd708b602843ca85550c6e1dfc27994112a6a21ec0828845111a110438b83bb17ba54f623d84dcaa6b2f5c5db953d2b222f7a84bc267212d520e32386490c9a1dcc957807100221dfca7f950f2906569cade85a6a90701c43b992af0c9a48d4a9a80110c9a57240388773255e53fca80864d00e20adc5f28bb715462f643649482aa6b18dc0388773255e193491a94ff2a6a5402a9ed5a117b554d63ca8555056e2f945db8bc917b206ac36494350a6a21ec469550f856e262aa80c2b72b3153fe1508070a9071a8446a93d98bca19ca946c2cd251a48ee0c78300a46f23ac47692dea46b) (ReplayFast.packedGroup 6 0x180a12dcc85186e3dec12d904ea3d7291c52a8469146d478e8f1915107c645ba8f1c3ef07ae466a8c6c081065e035409d4f9387ae0fbc1f4919a9f1b14f4438c871105936067c68d811f253e3624c84b11f1945e68e3919507ce3c3a894c377259d442e44e8580986f32148554b1f86122c7a60ccc19060e0c3461b47f38bba07ba30bc6170fe622b2882c9e706822422624cad7068231225a9d3db16a531966328b38a13b1774a834c85990a09749a94c859e8e09847fe4c19990a0c2c60c4b21966e2c841848b5a9feb12ac1da4fd9957e2e4a7d2c1c704f53e767cc8fa509323e7275bcff51d6e54fa0f8c5dd03e13d0e7a184b10936442a7a1d0e7093a4372790cf211d123a3c24c8e949e433d0c258849b1e413d0e77d849d1de1360624d9056993b227c356c67d0d5932068178f87093a40da63fc6b90c0931ee18686f498cf13ac2788a2898cb2ca41a08a8098bf4e5c27e4c598ef61dcc3a9947f0d6a4b7a15fc2bf16bd2d4e5a984eb09e62d3a62ad0db1d960fcc8804c4398863b9c76c83eb1dbd310e62083f907e6448a620d12907da450a61dc29120013076908811c982f12342528f20982330448c0918d091e45e2608cc11091a12948f54c11a3de12648f14c0f9e860f6c7a24aa58d262a92603c0451d111d3e171874f05cd2ff62d9925697db3ae412e8e9a97d355141338f7b04ca55125eacf3f00e12f2e5c181a72ae10bbe17781149783526c1f583df21b12afe55f8a99067e2b025dfc77f0bb60434ac14bb59fb212647dc4af1825214b47054ac58d721c1a561c40f08952afe1a5834117092aeeade94c8821f56f408782c52b56531a559c2db00a12ac636384be955b2ab41a1834f157d2ab662a834115d92aae119812d06ca0ce2550c23306ce09ea502c713025214cc2844a0184660d7c13d49a986ee1dec3b987532bda1ad494f4815a7064a049bd47f78fee0d0c1a78ac28fef2bc41a08c588feb55ac17444178f0a1e0c30d824d2b8a01f40cf428d97fa0b0caf940a3814600443c28783050609f41af861b049a571403e828d036e067c08195a104390a36051801104fa186c141835f049a00b4ae28da104520cf460495c929061dcc95786370efe280420b8a050cb6192c4d4878b0fea0e0438a8aa1159a305c5ef8c6126f6156c40a88110fee232c14686c903aa47e45e04aa18f161dcc957877b0aaa2a8443d8aab0a4e14e4295852315952aae0d584f30ad52a8638a878b0c6e1dfc407943526f60c7c36482c726be2ad23fac78b0c9619243b992af0c6e1dfc61d8abb18862f242ad80a108b6068c29c83850ada536c43d83bb0fea0a340ea91f9043e30442fc86c9183a169c5df81052a792816af195f90a721cd49bd8127102e220c3e99383016e36da20bc773255e0044127877b0c6e0dfc15581a905861e44502864b1352105c5568bcf17d24dec38a855b101e204440f88bf1196570c37287430a4e14cc6074417835200b43bd86371542105c2308ab0882f149c29c852b082e2aaa558c7150aaa1e446204aa18c961e440d4877f15422f2c29c845b0ada221c413882906122ed4ad38f5525bd26a61278c07156211844d49382940b0b0c15595e3134a26845578bd1270a4dec09385392706205c05b87d31b6d28063b992af0c6e2b145028795140257cc5f2864b013e319427995df10f61fd46c0828c94031e543b992af0efe0aac1618c0d15662f54325812717da13cca1f95df061221ec500880f26be0b1c18e4c418ada21ec43e8887286a229c41387430dca20a261fc6a109de14d49764c1f89ba27d2604c37705052f1e7ae80b31d95015e02b81da940b321c1558c089403307c1558bc6935b368413e49a994020aac4d689a9270a2f4a500ca01140a4e146234c1d987e2f2404f95951875306e4cf82ab13f5305e050809f17d12f0660c82ab1781303e2918c00980719ac33491f697ff13dc08c4bfba87a2fec6364bfdabe60aac6064bfb85562fca373d1010dce44125f5d0fd23a61ba48e74bc586be0ce25dfc88d286a1c4c6204bbd8a562b2a5dcc1ad0add028e0518226896712cc16195e4972f0cf43ab4ab195a20aac5584807900e15b2562cc0f05563232554c77b2ae657b496f4aa581b2121a501ced707b6439a32cd173233e0f6c78c44b3a5d2306a051c0110ee6028c1dfc36926050c1607992b8814700442e980870ef61dfc32c85f90c8e028cad381032b7a4d7cafa92df12ee369c1d783ab04f60cf41ba82db258e046c08a84270a4a137c0d081b70a4e2ff418282ab11ee27dc6b789fa860b192c4c6899f246e260c22b957081470c14a0c86370cb20c149b6864b0ee606dc31a84df178a17e42be8425077e191c32d80110ba61794127877b17f6028c55284b314062b12552c78b176e304c60a8c17013e115c35083bd284a54cc2204a038f160e0c3648a0308ae316c62e95b50a82317a501c4b3013e1b243c583cb03ee319c35086ef115e1fd410e8f0d256a0754af0828c89672f5cad18bda8147307c5f28c65014631ea182c3bf0cb217e400885e50ef61dccaf583052ae60ddc967875704f61a5c29381c725be26dc4fd8bfd13e61b2491643058022174c32c85f9077e280c55286470bca1dec259830515521b244db957d15690c1656689fb06092aa63c5941110fe22cc10e86ef24121a84abe8ac68967))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc6a1451389ee144c69c85570aaa33dc1f68cb90932349a6e6c77f0886137267bc4c707aa0fb468d4ca789ee32e2289cca7115207f469c85131b991a561f68d328a27144c28683af0ab6154c2aa85410a8a103c50c8c93195a12c424c86a11c8e392c67b8d651956487c39c87031ba6538c16d86950b4d3736289850d194e0ebc45481fd1a72156c2a98555083e15042a2840f1bde33d46f38df31432324c656849d0e72487c3508d571b9a32ac16d87030d2a499ea7185a6a43f175436b85a6994f10546534dd78f4219d26a5c3ed1a6d329e69c855b0aae15542088ca309ea152c6488ca5994a1a8465348a988e622a46a58d390b5a07f421283b9083e013c90f83f91a3a340468382731d462332454c47324ce0fe40fe8d39115212bc6eb48a99a7216b46a586630e6e1c3c4398875113222a4939447387d611caa57c3df1bb5499e1fc8d2ea43f0fe467f4dd7a87634026ddc04d077136e63d485769b2735b42548e4e9ad312842578d6888e30a146a941fd9a7207f42df84711cc6352e1fc8d3690ab394c1fb8d32907f1e8c2bb44718b7e21546c985910b1e16a42388421083e352c72e82730e6e49143f09259296d11c671086111a9a210c41f92250fce214443988951002375c2388e471b76397421687370e1e1d6c257824f04ba35c46dc92bf266a38e26ddc425248a352a238c5570ab219f42388479093a031c6b882db1b7d21561fc88550cc616a46838d1d1a9a35149128737112a34bc933842519fd35163088d4d243218aa437cd4d10de1c3a42ac3f507f20f7c21088550b1a341c2c8841f0cc6351472d840f1b75396e1e58d2b098e349a6a2cd451c1209cca574dbb9a56349c26384809b3f390c2638e4e90ab0fe4165841f1a5d2006138921e83fb07f469c44098ab6155c204416382c64ee2387c5570aaa4c5a238c5570ab219f4238453d87da0fac699447387f234520fed61b03fa376c1f08d148597155c2ac867d092a0b2c72d84708597155c2aa8737092a14f20fed61b1be635f4b0c8de70cfa07f46ab849d08e62154427884d0fce20f445288cd1a9a23446a188011bb907f6b0d96191bce37cc6be85a91a2a00ec05a8d43059601846cf81fd0e1e19f42ab8559244a21346a684711bba1254400c4231bd90b2e01d867d0b2a164c2d4804b2c3a1f74165803300f236c412e81d2859719f42ab8559017a033423c8dbb10aa213c400883d03a60b2c6a6824f04ba0c546ee92a51b6158762ca85930aae1564912884d1a9a11e46ee80bd00f600cab0cd61b2c3237ac1fb8d14ac3316442c69618ac370fb41f483d51a6e34ac2c8858d1a0e346c0248e651a4e586626383d12c2f008c9584e658aae156424c867d1cca22d298bc7370a79399698b84709bef01d403d92169a9b156c2ab8611080d102603784089a7335346fb83ed1a71353669c83f91cca16fc1dc804d016a3532239c5570ab2030c239486fa44a21bab0ac4f71931584e3d68576ac231a04164543f8a9e50fab07c49329195836308840cab3b13e4ace46178f3215b20e0c1c10c2d4cae0d6932aac171ac435b8e58ac130e2c36a8786ac0f1934a17560180c25802b02c1b70af1580e2fb85f10b4d3cd679a81f4ac03178c1e753e58db6136a196c32d27c957c6326922b2be20a52affc5970b1e1812a20c5b928814ef609393bd26f557d601080a503e648aa345c68f0d161e1aaf9c6d70f0e1a3c26e502f892a40ba82ac49920a957c6052824aabd74ab42eb950f00c248aaaf4c5d903e5416e82d8322abcf1e2c38a937b20b61d0aaf2c6850d061e1aaefc1a306a202240a555dd8e2614bc39f55cf8f4e1ee2578c34f15e11b3e36886cf0b4d57163d592cca837040c0db86d520ee046416f941aab77482416255ab832e113aad3c6d52a4556863cc95a0ab471e7c3a855a1835611942b7559d8da6136aacac04d26252c56ab88b1505562ce2ac9c5df0f0d55f6a7185feaae754cc3034a03940643d2ab8c2c3055e2c320d9c0f3036555ae9d482990cae560aa40c7a909f615ea0d9c1b30a9a5204a5c8114aa8b2cec1618b5e8537071414d55418b1a0ee2a9ec0f302dd531e1d783ab085d038e02280e303a15206a4094c709f6023c04a9377036603cca9e553f875e0eac213547fa8fe1122a9ec2270ff254ce10e85d90bfd541e2cc85fea993532416182b717411e6e3cd879729af0adc5d854c997160aec63654c78a9a535a5cacb9505763222a58c4e314750ab636384eb0559526e2cc950ea9034ddc04c95dd1ff551fe1e8805b242d50fe1bd8758a85b1dec3b78670a7df0dec2a780f3013205ba9f4c3770eb136b60108daca7af17cc2fc924ca74b06dc27d936f8f5218d26bac7a70ced03ae2dd849b1ae90396075800501c94d8e04c925ca6a7184413394568ba7174ca334a79868629e2974c36925093fce1d68ff2a50329ec59e8349164d2bbe1a18aee955b2ab4add4acb8a6e14a456550f1959a321c2998c7c9783526c5e090e307aa43c2782c5291e09427630d909ca46f1ca49d2522d8c8a4d8a698c5b51a61488636c95a696d71c8c5b545498e3a1522162c6df058948262f19540a3df1c949f751158b6a52c2839c1c329011f3606187cc98ff1dec3b985d30ea61af463f4ff38bb6169a419c8332489321610482131fe507fe839911503fe404a61bc5d30b7e) (ReplayFast.packedGroup 6 0x144c2ad85570ee21dfc31a81890dae485c64846d78a26045c3b88635030e135c1d686db0da61b5c53381fd175234e2667d3a1072d2ea62ab81d714561522533c5130f46152c2bb4575836e4dbc31a87710ee61e8c26d95ab03ad11fe28988a91ca60fa46f74117822e144c69c85570aea15dc3d4847e8aeb045c289955d022e152c5338513115207f469c85570aa61dcc3bb87a90aea1eb40eb80d3089e485c2318483078e32ec2ff8ce894cf144c69c855703124dbc31a847f8f5a1e8c2318cbb19ca1a8467341d78ab6155c6528c90822f144c0fe8d390ab6155c2ac8555199a328c53383c9078e13440eb8189033a029c22280ad1802118c66f8ccf08fe10ac025811688ff15542ab8a4f0ab233341d88553006611fc06785a7197235a44608d930856154404c82a11751333e1dc85570aaa1564666804f022d075e2ad85570aaa328c66792170ab2333453384d1078e293c1d88513115207f469c85530822169c3478cb919d2340467d8ce10f4e17f43c3960916aa0e346858c3503ae300267dc5570aaa32e42a986a109e2338c67d87a10d1534062aa85571c9533a66b88e53083e12946f74ccf8aae15546ab4a678aaa155c2ad8ca30ab233341d8851314ce113c3bf93da94cf15542ab8a4f0ab6328c2ac8ccd0a2607f40cb93e509b61dfc36b84490a9310442d345138ab6155c2ac85550a26333c2a48ccd1946299c2638d0f0891299e2898ccf0ab6155c2aa85491946293c2ac8ccd14a2340445481fd1a72154c53184cd07920f1c6d59217032206240ce80a708c6337c6748a67249a49ca674c55b0aae15546518e0919d20ee4026816b0a9e338c3508ce10f4e48ba674cce91bce12c46b24ce9893233a2704c5570aaa293c52880ec9a87391c24c849d1a8536ae2aa8549199e155c6abc55b1946343e3258e4a94cf155c2aa8ae719c6154429d8e431ae1298e224844b0efe065c26e45498a92333c28981fd0ab215545318d57076236ac7048cd914ce343a704c5490a2638242a28dc49c13144c2a48ccf14c6355c6d5864b0ab215542638e089b5715642aa921708920644263933f19b1355e5318549199e144c0fe8555186231ec1d68d57242e32c40c88a670e3a14926abc4630a2615243258ccf14c6147c2aa854519d533a624e8d569863147c2ac85550a8a3362531c549199e144c2ac85551862298c27e8dab242e11240c880ab0a4a0f443bc876f0bae1c1a531c513186234e40fe8ccf1a021524350855518f60eb46748a63196133a66678d010a9234e4350846319d1298e27c8a6299d3192c2aa84f919d130c60fe88a90a26333c2a48555076230c4263847b0892192c72c8e0f88c6297a618c5590aaa30c46e5c4491b57192c7044c318aaa156427e848520ee30c49d48e0f0bae36fc6e582ed1b55383e2ac855507a2016c9888e0988c633526e2c44908961dec9d8451f8a3a147c3bd93c28a93156c2aa8ccf0ab2326c69c8d010a9232b435084f91955367e09c93608a93333c28988a903fa34e42a285550ab6152438e8a1b0ab2326c26f876b0aa605dc99a851d0a46132423d819309f23714655839b18c23124af786f518460c341628b3f03ca49ac2ff4d6d8a8a1472680cccf0aae155465c8ccf0ab6155464981fd0a26333c68085551ada11241d68a2f196135b63258ccf0aaa34be2318cc09a1f11ec72c4d01999e15642aa8cb499eb39446504ccfa74a13dc69c8ccf0a82155c2ac8cd10a9632cc3508cd2999f13dc66785131c9a13dc69c855b0ab2323c2ad8559193e1a847078ca0994b156c2ab8ca49963112490b84c7078e0644390852498f7561422447218e421c942d345178b72125439d86ac8a27156c2ac851718f6103c2898cb1193e155464d8d391c1e32843508c8e996315642aa855b274a326a28bcc7b081e144c69c855b1a1e397428b84f51c1e325c6588cf50956125425787371a0237ca67acd0f0ab631ec207851709ea325c72e851309be34e46b68d9f1c120f8469745179cba343c63d840f082a144c0fe8d390ab6154c2aa8a1919561c0c6498cf519fa145c721ce431adb126424e8ded28ca35b228bc3af0a2d33d62ad855518f6103c6878cab192639743818a19082a0ebc0fe8d390aa612ac24a84af1a0233d46f385178a2e11ec9334e5d9a1e31ec2078513115207f469c8dc50ab613d46b88c969a1f31ec2078513115207f469c8d0f09ee37162ad85551ae2324a687c1fd075e31ec20a85550ab6103c27b8a19243e1b8c28988a91a723974656871d073631849078d0f24f2181a687c5550ab6286490f810f18460c246e283e11a1d483e26f855b02ee15542639601283a483c8fc8c492bde308a939c7a10f0d39762aa840f0ab61a846494e0f8f461c743a84c7b8a26333c27b8513115207f469c85570aaa31ec6b88cb89ab7383c1ea8dee98f7155c2aa8cb90aaa155c69c8d5b19c21a846718513075e137c454839b18fa31ec725c46319bd31ee2aa8557149e1dac0bb87a10ea21d649eb833d18f62d526adc51309f2333a680d4651a0235941f084c71ab535c672e84ab095e350e6f7943b1ae1333e2ab85590aaa33342318ccf1a4f1eb42b8c1b70af9144e2ab85590aaa144c6938ccd0ae2350c6e9c463199d350e2ab85590ab648bc64c4d278ab615642aa8541081e326a67bc7e71a61144e289841f0846)) (q (ReplayFast.packedGroup 6 0x21c26d833d0692313c09c8d9f090a11e226dd3bf252d133e293829f0dc6043426881170ab2155466c8557199a1a5c3b3817d02ee1afc3428687081e151c2928d9f15ca0644627931106923354267929689a3155c2aa8559022e333408685450aae15542ac8ccd0e3a103ca8686870a3d11e63948336853f11e42ac81170aaa0a7c5728cd7021a1ae466c853b09b613441a7930318e9134608b847919ae15542ac829f15ca043435c8cd90a761a5c3b3817d02ee1d8426844db8ab2155408686b919b21a5c3b3817d02ee1d8419e84d18e86133e46387d3016e052a14fc4790aaa045c2ac8cd701e6571463a84cf06ea0d845d293cd053e2fe2267c1af0aae15542ac8ccd025e151c0b644799ca2045c2ab85590ae911ce32595e508e61afa08bc1170212111a239c5bd0cdd111e2ab855508c648bc66f410982120624ad6444388e611e2099c77909a2075a08bc109033a154c08681172bca02b405381970322103c99f8449075a0f1c09984f90da61e1c26c87250a1e101e42784268267043435f85a90b1e17042de8523098e367c12684070a7a37746f78d7d1b623534331825d244a225470841178212065c086877f0ca6193c22384db09ba0ec434381170e02213c34a41178efe04240cb844709ba04343438191267e1afc2e08c308213045c9058109022e2b0c1e484cf098e04345d4877b088614940998137030a147c1d68545082200cc07a8114975313e408444118b2a169435f41178212045c90b84f70821213e2e083b9003a169a208c64b1a01045e1d78117109e04240868ba90822121c263802f089e3964618c5bd0d29293e2de86be909f194c1e3844e8d2b356c1f594ae8823042427b8109022e104408685570aaa33840828dcd089e0f1c5d48695071a342c6d28cef050e300234ac10d022e15542ab8a4f020a373422783c7021213341d785530f0e18742d385bd0cde337c2f384798d2a37ba208c3af021a155c2aa84f5149e11e422783c708221aec2d34479949e0ebc35d8e58822f042408b810d0d0e1a242ab85530aaa13dc0828dcd2bca0e2c6858cf1186a0bb467941178212113490b864b021a16442e985570aaa07f466f84f5021a16442e98479021a1a1c344867b022d11e608685910ba607f42ab8ce50bda028c5ab41fd821a1a1c344867b0cd6045e2ab85591c4236fc72380c708f2213c41e8d4d1cc50426086811703fa1dfc08485498d0e4a52084c77f2782193c08681090a9217041dc801d1fe515260868c310a2639620fec117021a154c90b844f03fa0f1c5d48c310a260ebc2a44c318aae1554aae8a4e97530ebc2e083b9003a152208bc117241507f6af286870d06066426c41178a4604340fe86870efe4f043278653022e169a291c10d0b82144e2de84d589aa37ac1fa8dee89ab0fac1f48e52880f37cc1f58e6283fb1dfc5d484d4822f192c2aa8e511c1d04362898117021a554c08b810d0a8207f42898117021a33ec3d6876f1a72156c2bc81850a4630c42318c9483fb144c08b810d19d21dc467d81fd0772150400b8579030e136c20383ce99eb16642ce83c7148133a608681170ab615646748cf50f52394464f4cf58a260434aa9811699d3043408b85131a72156c2ac8ce919fe1a8467a85770c6a150c0c4920b194133d669c8cff0d42043408b855b0ab21e8c67a4cff8ab615646478cfb821a394408b4ce9821a045c28987732aa5339e0998032986330c425284a1091e37b42868de6986337ac24c84ab1c7e14347274a678f3e1c22454c4150a8a109a086c513021a215642a83dd07ee346a42ace0507c234aa086c10d080f144c45485d710a904362aa855b080e156464d851303fa34e41e7801714ce04343698cab0aaa156c64983b909e238fc24c8dea94cf0f3c00b851303fa119c1dc8a671cb60fb46f54a419cb211242278419032e4f942d344079482045c673847b0762144c0fe840718620ee4207801d1cb21122618cc311bd60f547024c3187ba0fa46ed4407822e103c67383c71482045c23d83b10a2622a40fe855b0aae30c41dc801d006a01342d3860b19d20fdc7298e1b1a92362c2038e5699d3156c2ab8d1d1a6633fc6838d37080f101c13991149863299c2898c3099cf144c6528117081e33ec28988a903fa339c72985d719d133ee2ac85551b95339e1ee83f71a3622a40fe8ce719d335741e84ce78bae34ca520c117081e2902652ca67186337ac1f68d2a94cf0fdc1f48d14948315642aa8a67022e144c69c8c31148214940c892170efe1dcc65a86a10e12335a520c1170ab215545338a41148622a40fe8d390ef61c8422485d71a8632d2648c18f032e39242924a67822e144c26a8a670efe2ea63bd844328421362533c11714ce065c9054a678a26135408b84d90ef211fe90581d78322111429241178a26155c2ac8555022e075c6668a6708fe13643b884630cea337a533c1d70a26045c533447f8aae155423f44d589ae13540cb877f089d299e2ab85550ab233343bf929488ff15640828ccc83af155c2ac81d708fe15d69d28cd088ff15642ab8a6703ae334c69c86a11965075e53381170a2622a40fe8d3903ae15d423f8ca5078e350c2ff86d7836e508a23fd36f0da6574a0ebc6d70a26045c26c81870c6a1eb43b9936f0af2065c26a8a6703fa34e40eb83c7242e17fc20f847e8daf) (q (ReplayFast.packedGroup 6 0x15642ab855b0212043c09b9615021e04dc27b810c82fb0b7420d410d821e150409b8109021a4e949e485590ab6317464784df0ed6327c0db9419036615f46508ad50ee20d3c23c853b18423754081926c82ef175c1e54137821e0434652817d0a8205dc2e085790aee06143d4946f026d05f60868ca50b82043c084855b0aae156464c817d0a9606dc31a936f0ee2152435f417dac0a043a0bbc7a30a8615da09bc5210ede15da099c13719cd043e08785590aaa156c0848c9b02fa329426684df2c0204cc56b84d10aae328c08686970ed605dc0c08761192606742f287010bae32ac2ff86ef23f250c44578c2318c2200c18495ef29c211e419e8c49058e32b409c92b2833b110c0bec109021e13441dc8017079e16649569389021a32a41a8866e821f21542aa81090ab6134450d8559193604342a9817d09f232ac35f839b18c206741dc804f009a075c184830d05de308c59f818b19521b7c460810e83af1554084855b02662b5c0bb83c71172209cae1833d06960a0c5cc419d8ab61554084810d026605f42688559193613e435f839b18c232ac26f855719461a5c3b5817703021d8434a85e50dde22bc401819d0dea0cf462481392566546c16382f318450676084855b0aae155465184d11436156464d8309061a308c59f86df1152043a0bec6870d061acc62f41338212156c2ab85551946151c084855b0aae155465184d1026636ec09783b9009e05f2099c133086105f60d7816a826704242ad855501322e64099842704ce15642aa855b193628642ab8ca3143647bc0478095242602642a9817d0e52507423e8c93033a36346be84ad1a9d06761c480950132023c9b1816125f256249f8417d8ab615545cc813d0aae4a946c68d7d1af2097c6bd81611a9e12b4023853f10e222d2099cd4b1be5045e9df874282130a7c2918109080e075c0ce81330ee61dbc0868555278e103c9b5874b0892485c08b86bf06a2134c0c881890f5634bc0be846319d505f62aa81d7021210643b7810d0d2e1d9c0be81770ec2111c06e82df05c24d5419b8aac888f0a7c08c441988c62baa203c29f033a04243b9876f021a103c90b81170312065c9c6811886a31e9c3d086be853f067409981090ee61dbc08686ff278e103c3a58449242e045c35f8189014e131ca2492b100361fe20ebce51033b075c2aa85570212067414f877106a230d42038c7d061a2d54a9182ab18010d462aa8557033a0a7c184840718f90a7e0eb81090aae15541a8829f19c61e843348cde853f06741e388b9104e22bc40181d702121dbc2ab8177030215542038c7d053e570a203c1090aae15543d78e4a86a306741e381d70212043434b87670aae06043b085551c961e843d78ce306a231f21e3c10d0d2e1dac3b086f307ea1bc21a8c76f115e22c440188a70e820a7e19e834f06862b9c62992052b820b1ca708c3483af04242ab85590f5a374c08487a3033a1b8c099810d0d7e13dc291419d826604240ce81090aae155467087a71c9506760ce877109ee04140db8119257e4a520cec5570ab2155466687a919a104ce084810d0d2e1a24099819d0f521e8c3d881d709be13dc3b8876b0aae05dc3b0855919a631cc668829f292215642ab835118e5075e084819d0f621e8c3d48133021a1a243b886970ece155c0bb87610ab2075c6698c7319a25814293829f03fa0d46184935f185d0a7e2ab8559067a0d3c1a18ae3240a31320fec74326e6570a0ebc109033a1eb43d4810d0d0e16442cc87730ee213642ff8187032e15e490b841f09a90676099810d0d0e04243b885570ab2155466692950aaa04cc2ab8109021a1dac0bb8e4b0dfe1e843d78c7d19c6338426f8cb9244230d423c830915ce54445b588b918a6209c1a195c28267043434381090ee61dbc20781178892075c90b4109821a155408b8109053e04cc2c886850d0e1a0c0ce8a63080e32440eb84d9242e192c66085d303f9067608481170aae15542078cb882670a7c08481170aaa111c0ce8133145e0d4472c840f19610d462aa8109022e04341e384470b7a4a4c660840f021a170429386970ece05f40bb85550a8e15142158adb198a021c26d834f06a231ac1df8b9e8267148c14f8447033a042408b85530aaa28bc099419d87620ebc1d68c7a8267396467a8a410e42169c20c9217033a04cc3c344478212111a203c557080d0f1e08483c7088d101e2aa8cb8878f0a7c0848117021a1554207851f1b8a0ec434383c7098e28bc23993c50e4a101a239c10d0c9e3fcc4278512853f04242ac8555022e32d2084c109022e155c2ac8e511965045e2398571022e152c23941178ab20a7c08b84730aae3944669429f88e6394414f4479861222f214fc10d053e1b8c26886bf1c8211cc08b85570aa615649738479036e18d426f850f2bca192c6e9450f8ed6155c2ac83870716342c6788c73185e0bb445e44d1821a16f42e0844288f3155c2ac8e5115c511ce14f86e3022e04342ab85590aaa3334268847908e62b9428786bf0b82103c213450f8d0a1a1ca6c44738ab2155466c85530a7633f423985590aaa155c666876702fa05dc66a8cd90d2e103c99b851f189e1a1c1a486bf09b617046f844cf8bce1bba23cc1170ab215542688cd90aae333408686970ece05f40bb84cf0b8216f49498cd50a4e103c2a3842b15ca) (ReplayFast.packedGroup 6 0x49fc43d888710ca037c47b8547155627dc4f989d1070204ac4618c1f0fad037e6a589f104d219344ff845d0142149c6b68d6913f649fc43d8845268a21f43e881ab0c6e1e64a6d82bb12b6236c1d083ab075a35ec505854513ee27cc20281291812021c403814700aa00e406f87bd0fca50ac95a4d7b8a4e09a432689ff1ad227ec93f887d0fa206ac15d8d7d12b535a64ff82bb12b6352c4f88285074235a42a6854b11ee282c4f995db010e07046bd4d79820a135a495c3ad07621b2436389b727f227d2134c2692a7d0ace16682e484d3149c6a589f11af24e7c4fd845b03560284159854f0a8e282c4fb89f30f1e5054389887f106e24ac40380871b56281c61f833d04d20a0c4ad492b856635e46c68069285e24aa6c6c54f14164e7c4fd81ab1a9627c422d854713ee505443e88a70e261e3c4f98a070d4230fcaee83ab075e10ac04c826b12b50ace2938d4b13e235e49cf89fb08b606ac47b82b30f724e743c48a0b1b1a15b26d5c8491a9627c41d887a7261617949908da5989227d26c5c5270ad2212627689f2856723dc6a589f11af24e7c4fd845b0356028401683ab003e0eb41d783b112b6026c04482b3285e281c3ca88a10ada21f43e8932713a2367c4fb8e1d04d621247b542b3856624aa6bccd8b1af1364e6a589f1050a35ec47b89ff074227cc0e0c349024e1c541c0878d0c761174050855b0a762b5c9ab81170f9e189c0e04d8b9ad227fc15d895b1a9627c431d845d0142156c14283a107560ebc213842b0a4e15042a6854b010e27dc47b8a0b13e604a4389878d1b16189c50089d107022b5c1a487cf022e07064078845111a1a749bd93451c8a173c0e04d8b93fe1e3415d895b26ae35ea6bcc9ff0576256c6b6892b1a9627c422e89fb035635e447b8d8b14164e0c6c6c87d0fa235f629c83ab075e35f42154d8b93fe1e6415d895b1a9627c422e85a300620eac1d784270856149c2a2808713ee04a49978f9f067a0374953874f043a077416c4c1f81f2307a6bec08715ae35ee50089d09af327fc15d88af12b535c60db94809adb0b044ff474586921d126b4c1a3036623da6b2c3af07621c746b64d5b8a8e34726a5c6571a95355e4e887131b3e27da6a7c3bd24e2139c3af4d4b875a0ebc0568450923f0af4155891e9a930eac1d88d43a3c245f424c91ec9a730ec46244d37876213b427884e314ca312452144078f421d5c3bd8759272a19c41d683b1080d34ce04c842e9a5f192c2244d2b8ef2317a68ec12f27a5346e4ad82a11315345647e8d0faa7a343c4f9809912c30adc4b04d0fa722026451b82bb12c105b60d780f302d9341e4df93f9145134162c685990be2143a680c713263e1e2c35088652b6d33fe1b4872499fb48349e84cfb9d320ba267ac1af27e533ce15e8a8c99e333c45ad84f1168d33c627984ed169533be1a18c3e99d3117c40a4ce7820a13e408c4ce585862cda289c2cd0a25338635d870a99bf3684215436586ca4c2266cd53b1e81335e34b82e899ab1e642f384f301e1334e29b810c99a313c45984ccda2d6474c2588fcc998b13dc2bf4cc19faa126c8e54cb581061072658c9270556246a057c077015d035e06b958099170af46454279846609e2641c7712225315e15e8c8295df14342a84ac1aaf62bbc560834f18ad2bbe1a08aee995754545d64ca585562aba3f6ce110fda22b2651c687090d1ade3bf87730e191ac635886b70b4d0dbe1b792a2994332843358fe6994345bc3349188993f551416082bd19112e565ca82c329ad326e5a482bd18d9326616082c31661324e1c680a50106067a12bd1ff2b5d07667dd84a11f71002e12b82870c260764005822e992309ac92f4c8f8da6136263dc2a7057a2f6263ac2c1054e0af45f04c7386d2507a630ce4105c531763d0867698a719340514c4f850601e413d4c4da0ba40841708f8e8f9b12443e64231862e521c11843d3a412483498d841b07a5312608286d309f2136261ac0a109ce4c949ef95a09863040caa64c2f867a098c7a04c238a1a2a92610c1b5244d30062fb86ce97f316642c885fe975307cc9548059052d2e96426847696ab14342434aeb83ba0a62572c6d523f12b8e166907695af049c1a4814a8c2f069c29686172746142256ac2c105862cf20ccc18b03320472561c4ab29e5299e2cf848694af4e6c9384a418ac24e4a517c5990b2218121b8c371271d22e61bb827a915f0264ae448a986b24c0a438c68d05b1219e3d6867484f30d7c13c431d824e0c7242ec67d01865162193c32705b121562dc94aa90070d7ca6f47f9810e36a23c1cd051a151dae34f86270e7d1d9e0c783368ec31eac98147258f5e4c0a37ac7232ab51bc61ac83988d2b091403e94fe8d0b3d0c7ce464f954a4fe22e9c0c72c2115e6063948f2c2115de2fa85fb0b4d15d63bc83368aa71044172453f954a50dc172453da3a612648e1429b838e0a6a291d5bb27b9147e2fe8f328a271b54180450fa5be19c226dc08704f913562da8e2f1a61134e3d3867489a31c0499444cd8d72299a239d1130f5e181a223c70109f9106620c855d0ac632a471544438ac2158c0bb44198f061dd433a44078e02317a1e3c5b914ae1ab2179c0c3093a0a7e33e847683af14e40d392ec833b14bc46141818a624eca09bc86710b9043e1c686550f0d04360d3932c8213)))) (q (q (ReplayFast.packedGroup 6 0x69498f834f26b537564838da913c5374e1fa91589b9b0dfc1c280df133d372e1de922c9b7f29446cf89e29b6318ec31e8a1b1a96267a6d5c2c3055e037c00a8e1f135d290e6d58a43145213c49d28a489b0b0b0c1578d849b5713b45144da58a9e241a1b2c5a30b2616842cd890713c625ac0d783649b171534485436581e60d92633c9ff18cd361606f89969af34ba400a4d699a9626526abc71f1a731e7c35c875293ff137c4ff4d1b8c7a287a64ec6d50e112ac64ee8d9f147d282e0d281290291281e38987910e8527fe1d683b11af127ee2738a30832b06543c3476d8b761db217fc6d505fd27de06f899493eb00fca2e49f3993a22624f8d58707aa0fac8d149d187060dfc18749b788c647aa4c5c1bd0b6a1844a0581d2925716ec6fe48f79c3e005246dc03b0b6a38bc90348d987560eb478048b98f1e3fe2440c33d07221d8400a484992620ef44964767859a0bfc17e87790ecd147e36a851e8ff33fc40fc8d848f8f16ec90346778ff20052236c7790ede1c2202bc5d100ad0f061d583b11f2e460c7f0849b23c902eea1782ab136626bc3d08d132a3d019e0d5879d08c215bc44087c710fe22cc6a5864d285e019c1e0846d26161794a8f8a210cee028404380ba8cef3024538446d8f4219da1e0c0670c9a50bc6a581ab0f3a15bc44087c708da02ec04383c10bca19c43b887a12a4627321e0c79d0ade21fc41b83ad07620ffc1e08a2113924c849fc8a4887831e742b7887f116615941d683b107824fe44e688b918be4f02236c64d1a9602740508aeb13750f061e08c0914990f061de8c091449019e326942f1a9606ac3ce856f10f6203c43f88b300ce019433b87a11aca4c2c2f28849078206ac3ce856f10fe22cc1d083ad076227244dd88d9138622e42369397138111b60d5856f10f6211443f88b310be20dc1de8b73055a509455880fb24ca0ff431f86410b6e11b496248b98f3a1b043bc86ef111f1a5c89448498f424c2c2f2864d285e352c3ce838f075a0ec4a8f8a211a9e292408284dd1172359452c8229046627a4095871706460cf4965854f272919de326942f1a961e741d683b1144a29c41e089cd1a9e547c52685e5020a35a433843c183ba08720bac1ab0f3a11842b7887f11660f04326942f273a05d453885e52a3e2734202d3af0f710f061d583ad055626cc73387a10bfa028c33a4261939a4fe452641758c9a50bc53883ab075a19dc3b8952317820c244e6414784c24e12070c39b002b037c90183ab075e10ac0ba8a0b003e00b4a9f854f13e6196c043809b1a66093c4f881751416152c4fd88490a8a27dc2ab854f11ee04a40d185271b56037c4c5809f070a236c1d083ab075a362c43d887d108a1f043e88441087e051c1e08405017e038400a910b1e192126232845b13fe34cc4f8417582ea23dc06f95db0132346a0bac1a302ea34e4503878b1aae36ac06f898b070a24ac42489fb111e232c4089417058e233c0938da5075e0ec43eb8dbf13ea03f44db89d113ee150428e877926bd274606f898b070a34e4503892b0f16355c6d5884913f6223c4678175024e36943eb89d11b7e0c5409e872d0a6654d24e8c84913f636fc4fa8175069234e45038e5113ee14cc68089f2911f155c2ad89f71ca227c20bac84913f605d44fa84d7820a135a0bacdcb02ea36c469c8a070f1636ac06f898b070a355c49583b1075e27446cf89f70aae223c42f82ac9b97355c1d883af13a2367c4fb81291a72281c3c5892b01be262c1c28dab0aae233c42489fb1b4a1f5c6df89f52b6a27ca6dfc0f909ad36c606f898b13e234cc15789fe9aaf0ebc1d887151aad21266d58d39140e1e2c49580df13160e141d783b10aaa069c29c88490ad621ec4418891286a355a6d5c0df13160eb41d786370c8a11244f84da581be027c4c54d39a74a27ec29c81a70f1e037c01383ab0b360ebc1d889f31b4a367c4e8812706921c5469c89f509c215ac976887b10fa203c3e894171c160b1c06e849d096241dc86e81f5136e0bb47ca4da593e64e944fd83b113ee36946c9c539034e1e3c270931f274615aa699c3ad075e34ba454c0870855185e64183250731037e06f8d331b261ebc326802d0b420efc454861729d9364e9fb890918e60aec47446178312185a6c6cc7311d134ce69980de9afb021c56b4d3398e634ca641c1b50206320c1804d7b875a0ec42aa85590ab6286c50984f71af1135e1d683b109ee135a6b6c3ad076229349578d698ee21372491c9231b3e24ca699c13d005a007c04d95da983f0d649424b97938a4fe45214aab955629943cc8a6a95571e4c3ca8a6092b71eac1df480791e24fe448047f18ede0e7230bc24b052d09a6134853b0a7228c2134c8fd0a6a241a06fc3ab075e037c21782690ef6037c55588f70c9a35b44ff82bb12b618dc3b9861713f64dfc50580870346364a30bc3b1075e14744fb8129034627fc6a589f108ba02843cc852d0ada536c43e87d1298e021c40380550c2e36dc5cb8a0a8c2f27fc3cc852d0346352c4f8845d0142201c094856d10fa1f440a3803910f621149a284050576256c46d828507421c4c30b8ad713a2030c11987bd0fca1fc4a1588ad1ffd2aae1d7826901be19344ff82bb12b60eac69940df84d219344ff82bb12b61dec3bf8d4b13e202842ad83ad0762149c6b489fb0356) (ReplayFast.packedGroup 6 0x5d6033801f017e28f40738261045e29bca9f854114ba05d49cf89b282eb156c1c08645112220740ba422f8ab6019c1c0801f017e28f407382610c76224440e953f0a8229740bac8c30297135c52640bf817e039e293953e817f068c1a58d7b02ea283c07c834900ce1e2c38a812707020dc44ca80df06e618dc31d863f01ce206405f93310fad039e0ba8a3700ce1e2c27588870ad64e7c51840bf8692049c3ea8819029634dc9bd806d007e02fc12a822f2756039a1b9c3490f161c540938381119e56e43ea882710321a7c0a58d372aae27d4a0b437186921c54093838107560ebc32288cf0faa22a40a5434b82ea0ae66a58d33132a0abc51b41758b46164c00f86bf00ce05d41a486a10f161c543a188bf101e0606a0b82c705cd05d6093871500ce1e2c1a486a101ba068c9aa401f9aca007a0a3d5b11185007e04f801e81f3019c1d683b1028d03867b48df11ee5027e1d583af0a96109a00fc09f003e03844b38a510e5a03e41b8801481f313ac0ba82bd1265038615b80df0542266a00fc09f00ce03845cb87170aae1e8418a838107560ebc213842b0a4e153c043801f0f2e37543e7934d1119007e1d783ab084e153c215802d003e00541b8809a81c303e40c082b909d6019c47e8def10fa1f4443d880f0a5a03841a092f5216a0374163874e857313ac03380f9030223f46f7887d0fa214b41d583af085e021c6d480e08303153c687837306f6258400a40f981f2153c4ff8379080d03e629480671e0a1e5469987170aae1e841c084eb075a0ec407c880711f224049fc88f10302037c47682ad8c8a223443d84530acd06063ca8fd710fe21ec459888d2a3e18dc68940f98a5213ac0338def10fa1f441d583af073603e204fc06709d60eb41d88aab013e28dc5308a551e0a14a452393f9138e06042b3887f1166038436484eb06124434379833f06821a5c4b9943f121106061d683af0762298c22a409f9556027c5168a5109d6060448292d310fa1f4407085371b520ae40438c0912cd0606161857e813f0e0438b809f0696155c5558067146206045188aab00ce0eaca6982ad0bce367424c916e8303155c6d88b97112220740c08da52a7d12d623495288697352c157899e813f2aac04f41478d8e1b2468340f98cee10aa04fc12b0e2e155c1c0806709d606ac23295a110f6027c3638e1901f1027e04f806681f3223431d863d1ad2283a04fc5571b0a13acad0888710f606ac1d683b1028e12d444686c109ba03e43eb809f01420d2a25ac63b0c7a0d2e4dd8d4b12fd051e27595a110fe22cc4aa80e0817718ec32289a6815f0eb41d886c70d92270a033c06714d602bc16180de815f26bc03382af14d5019e25a8a651476239427583a1075e0ec432d80671b3e35944f48a710f1e02bc2a3890b034e4b4c1a4812710f64e9c7fc880f028e4dea057c4b514ca019c6b28a71147614d42d185930d7e0ec41d784eb075a14746958d4880cf0eac1d7842714b202bc2a7890b01c212d45328a3b0a5234cc51081a7098221fc459872d09d6168c2c985a10b3629241a588d912ea12d4532879d09d60eb41d884fd18be0af49fc877f128a272403380ba949312d4532879d09d6168c2c985a10b364fec15b8087181225d2260c4b514ca13ac2604857886a215a260c45b0ad102be25a8a65147629642948d33144213ac2d185930d7e29c42a88713015e3784524887f10f611a442f88650a1205e42604d7987560ec48b484b1239502be1d683b127f2272438984b514ca28ec2948d33144213ac6f0887b10ca35e42848121025627a407983c1071212d46998561004e0eb41d8836118be06bc082877102d21ee40574d799a66288425a8a651bc221ec1c187130f1e03cc6998a21096a29942aa8a3b09d60eac1d683af07620f046bc849d0936459c8ae8439111a1b0462f4d79947613ac1e08d33144212d4532855507560eb41d783b110ae317c360888d08723ec424c8fc8896b54fc2a5854114b2135c25a8a4890d312641ea8fd490af0eac1d68fc309323eba25acd7926ee242c51d8a710a76168c2c986bf1a6628841d583ad076211a498f886910ae12d46fe83bd234212c48a94dfd875a0ebc1d88fc71f9610d47df44b59af234cc5108a3b09d60eb41d880dd096a0ef48ca8df387da3bfa6f8c4991ef935e61d583af085654fc2a68a6b005a007c04d82c31af12b262f6830b15910dc60da837088ab114c22f8a1e855b286c22a8a6082ff21ec422887f10be0ab41de817f087937be3ca8e5e84c30eb41d886c704c1376e6ed8ded88be29ba6dfc3af07622234a1a87131b7d37ae2c9859b286217fa6f3c35f059a0b8a6eec6972bf9376e2298d33144936e61578a6e853b191414e49c18d9227026cecb971b9a13ac6d885e71a69362eabb8014972f0eb41d886c70d922e5a51fc5590aae28fa69bc34925e526ee1d683b113764fe45094c678f2a13ac1d683b10de63674130c6c904c1290e2f389c692ff0eb41d8897f27f2265a403c3ad07621b1c364880693ff13ac46c49c3947e4fe44e149fb87b21bba275c9ff09d515fe941801489d727ec26f857f09d636e451884e3148513ae2758a4293f7290c270856513f515fe4ff8a4309ce15fc69b8a3089d713aca58457fa74a27fc52195db010e149c26f8c671b1615042bf854b14b200545388a3b0252)) (q (ReplayFast.packedGroup 6 0xec41d7801f13b2367c516855700ce28f43c584eb029628c4295819d10f61c4c07c822f111a21f43e888650b46164c35f813d110a15440d8422f86fe0e144fb41b187620ebc00f89d91b3e28b4201852b11be019c1d083ab075a190421c864522ae46ac4ca869f0d32037c4448af1105648fa0a5c14b08ae283c6998463146d052e2d185930d7e052c11783d5075a06c2117c14b075a0ec424c83d51be506c61f68f088297052ca9f85472a7e052c0d885a30b261afc03383ab075a0ec411786a114ba1534534825522a610d45128d331bd9095635083ad075e0ec424e8469149a298c0798857144908be2d185930d7e0eac1d6822ba2ba0f8477d414b8362168c2c986bf00ce0eac1d683af0762052c115822f04aa1a8448790150a6245dc8ab8469086a29345318a2484ab0eac1d8918722f61404482853b202908be2d185930d7e007c03383ab13da2784350852f230d08ae2d185930d7e007c03383ab075a0ebc1d88d9f1b8a27b44ea86a12555052e0d885a30b261afc03383ab075a0ec40a5917b22a61a8421a8a251a66118c537414b8b46164c35f801f07560eb41d783b102964aac11585511b3e27544f18d3308ca279a115c3ab0b46164c35f814b075e0eb4955854109ae08bc234822b142d08be1d583af075a4aac509822b9a6626da0a5c01f00ce0ebc1d886a113da367c52e855108d2052a0d8c5a30b261afc00f806707560ebc1d8822b22c2459c3508495093a27b40d88fb11b3e29742348a4d01e6135c2a8422b875a0ebc1d8822b09320f548c8422b8b46164c35f83ad075e0f548c941b187560ebc1d89163237a12648df419d8f2a159a0b9c3ab075e0ec48af84992361051e1d791ba817f1c7c1b392ce81771b2418486f2806346ec39c9138803f007c0d98030803f00c405d801f0756019c05f88fd002a168c2c986bf0762051c0db922711e20c243424147828e02ec00a834300ce02fc47e86a10b46164c00f86bf02e60eac1d69137225a0f6c7754173817600540a38067017e23f4350855d0b46164c00f86bf07560eb416d8a03061223c41c5935f0ee21de43bf897b10ce55f205dc0bf028e019c47e86a10b46164c00f86bf07560eb46f5897a806300c405f8067028e241c47e8323002a1a84134878b0e2a02ec63988e9068e30fc3a1817320b502ee05f8067028e241c47e832301be23b400a822b1b1900c60a380bb1a3a00c45188a510a5e0672018c0bb1a3a051c05f806709d600c468a8a2d0a5609544df831b06d60052018c067028e168c2c9801f0d7e0c54018802d0b420eac1d783b10d4214d419192d104aa037c16c824d219242bc18b914d02c210a205dc52700ce051c3c58715070213ac12a80bb01f228c44df855506360c6406f8a0f055a265205dc5270a8e08bc0338147075a0ec40ce80bb0d824e5a05dc52701760c8c00a85550d421e2c38a838109d60eac1d683af076222444468d35110622fc2b387430e7e0cf41a3866314c64c1421587af013232aa05dc32301be0eb41d783b10362298c05d8d1b131906c6191801503621c541a5833d271d0d2e0d58c3e86471c540d68cee86370d0c184910c833b051c03386a10e2a168c2c9801f0d7e0eac1d68b9714a2155c095819d0a124d0418d8a611a66286c191843922ba126c19fc0f31f850c8e3c587150702223445f958f1b150c6e350878b1b3906765cb86a10f161c541c08865103a22fc448958f0e8636c400a833d0e4a298209bc4b5026e067218cc4eb1a9634cc4ca8a372b4218f496c4255875a0ec49fc822f89d605d627e88d8828f02fc00f8067075a0ec451e890f028e4fe452681b314d23c146ad8a5c828f007c05f890f0632095400f89cd017e243c0a3806704c228f41c085550f2a0c6c52e812b0a5208bc43d8865111a142c2848323144a352c0ba432388d61854294822f10fe22cc47383a107560eb43228641087226cc06f833f0612319c3518499112e456a12ac01f017e243c6ad82548637007c05f8d5b121d095600f80bf121e095418cc1b314d1095600f8a5d0aae273405f890f028e019c1308a3d07021e54294822f10f6221c4468175104e037c184882882eb05d44d9422f8f2a13ac6ed8566828f0ebc1d887110e2e529452e40bf8b46164c00f86bf062a019c2758031005a16841d783b1024e02fc51e80e7028e29a43ca81a70ad621ec43e88870fa2209c11787110e2e2974292818f04aa037c00a824d06460b6418c814901ba0f046b684b909f90c661d583b106360c64845908f09324232191c0bf003e095400a8067028e29a40d384eb0f2a039c2b5887b110e209c1178711075e0ec438b8a5d0a4a0614191833d07310c8e05f801f00ce28f4073814714d2069c27587950ad621f43e883ad07624fe409385a30b261afc0a480dd09fa0f0212ac067003e02fc0a38a69034e13ac3ca80e70ad621ec4438827045e1c441d783b10e2e2974292818f030a21f43e883ad068220a497a830901ba273408c93f909f908be40787950aaa09840938381111a05d44d980df068220a41848323061a273411493ad128d05d6322863d144a34cc537414780ce007c05f8175028e1e4c3cb8a6f286200520bac3af07621c4438b95a914b9051e0338381003e02fc51e80e704c20eb41d783b102ea28946a58d331ca226cc5378a63147e297431e81471499) (q (ReplayFast.packedGroup 6 0x338a0bccf63228205047d540f98392071c394833a81cf31d458a402d9932326a00ac015005a09a200ac463002900b607c83ab033a0f6c86d401581f20eb41d580151781009e3d3930a802b005413085fd146e0eac00a826101f20ec40bc90dd075a43644ff870121ce370407385fd138e0e0c2758027005a16842cd83af0d0a125462484fb01e6291c8f58a611d8a242407e83bd1b3e0f840d38a1f13ce15a46a5812710f6269c0fa824d0f8241b4145909082f300544ff8701055a03e41d583ad140612640bc42ad802a09842fe8a3684c30984134c0f907560eb4762817f82fe3b1a130c0e7002a13ac1d888d9189213ec130893d124224c449a8d4f1a6624b2130c0e7004e166c0f9820301f20eac1d6906f07b641b212ac2770659067607c83ab075a43641f690e882ff0f54765417597da3b52073c4eb01ce05d446c819d002a2b940bf92f709f6040c07392b90c9a352c00a87a701f20eac1d8851304aa1a14380867084ab03e42758254833b0054572817f25ee352c27d90770206039c1d683b127f203e427583ab054a144c16f8a03033a09565188a0f11fa27641a0938a833b05e424c80f907560eb486c8ec520160834424417f81f20eb41d580150bfa2f020bdc4fb283505d6081801501f213ac46c84fb14c228dc1828175129e24220bcc0f907560eb41d890eb21ba0f6c76641758206005428983052209052e36684b4813f19f4024809e828f06dc2a5948081f3005447b84eb01f223640a58d4b1af60e541c9801511020ebc1d882bd125a312427d8457014221244988935125e1d7c6a7856f124221ec36a884508821da43b284c5097e05e423493b5124503e607c8147002903e60a58d4b072a0e4c00a86e3076205d46548dab143e3124ad380f882eb052cb03801482970e3c00a84eb0762480448f88d90556312427d899718361184a09887b108a34cc4c680a1077a110431b942e828f13ec4ff40f989d6271c5308a57148d039e47b801481bf1e9c2fe8706818b1e7c56240af90161f7a04fc4992881019e3c7856a802b0054275817500ce534c1d583ad1ccd019e1d683b1020a137400fc77f0ee219d200ac09f002a0ec41d7801f13da367c52e80c500ce293423480af02960eb41de919480cf005407c84d714d1005607380150b46164c35f814b018a019c35080df1c76051c057817b08721e2c2ad84d7033a1c4c3a1817f117e223436389c0833b02bc00f83bd075e0ec4558417f81be168c2c986bf0296031403386a11c76051c057817b08721e2c2ad8743117e223426b817e82f70eb48cf40df818a019c350878b01f202bc2ad801f09d60ebc1d889e31b9a2e5c6cf8a510e261d0c46288bf116636fca888645133e037c184830d138a24d416681dd25b900564ff817b01f20cf400f85a30b2616842cd819d002a0d3c1a6890712d602641b2419d87620eb40da839d0ee2317a0bdc33d02f64a1400a417b89ae0d3c06280670d4202bc0a585a30b261afc1d583ad076245cc8cf91cb093621a41de80f3120103e607c817a82ff007c03386c10d8e27740b9c2cd26bd03ee1ac941e81f3019c3ca8565015e156c062814b003e13ac1d583ad075e0ec435086a30d3627b41308d9f14ba14a40ce887f1106217c0b9840301f227341c180fb0932140c8a88439112103ee1d883af003e27b46cf80af018a052c2d185930d7e47146bc855101e637f207cc3b1075e27b46cf8a5d09d60e841d693f9059a29342349195098642f41e180fb20e502be0628067015e1a8412a8a24815f03e40bf8d4b015e267c69982af14c102be0bf80af04ab352c4d98d331b7102be033879502fe352c062814b09d60ebc1d88535033a21fc45982551a6609a46cf80af099e2952134c01f13ce0abc4c1425589d6019c0a580c50a6a067443e88a710fe22cc3ca817f01f21c4c3a1833d13fe0314699806709d60eb41d783b118be13f436087710efe4fe4377951108a2290c1848189073a00520bfc0f9018a052c00f806709d60ebc1d88a2513aa286c3c58d9f0aaa14d40ce8a1710fe21ec43e88830e26217c4598865114e57743a1833d02fe26ec363822f88d206c6261817925fd05fe3c584eb07061b2437788912a2219741848a1f0e4a00520bdc14b0b46164c35f83ab075a196207cc3ab075a03e469994d31ccd03e6062814b0b46164c35f801f00ce0ebc1d88a2513aa1a846cf91cb142e11a426b8a12818b031415c8a0e818b052c51e80c501f218ec3228a37273e265207cc22f07620ebc00f89d91b3e28b4389855700ce1e2c07c84eb1122218c4258b7309ae28a2062ca3d075e007c4ec85a30b261afc1d581b111fa0d8412a80c522ce448439c9164818b09540a584eb00ce28f41d883af003e27646cf8a2d146214ac0ce887b108a21949a0817b087a1c4c28380c50aae1e2c07c822f111a190431f887f1166237c1d082690d3e1a643ec885302fe11d2134c067147a1e2c07c84eb13f5095651881b111fa13ac033814b147a0ec41d7801f13b2367c516852b033a155c3c5887b0e2603e4117888d0c8a265406f83610c76190431f887d114e237c2d185930d7e0e841d68439087609a412a833f00ce1e2c46f83a10d3e1a64444882b076a53cc01e88a084d30eac1d6915d223e1ce48ad42558e261e2c0238255140e1cfc1a694a884ab1a7c34c92da8363) (ReplayFast.packedGroup 6 0xda401582ab1032093c0dd88dd05624e1c5044819903200ac15082ab104f50c44ab437b80ce00ac1bd818305560dd44ab481980ce206401541718056019c0b8881983820a841b4896e82e305c41ccc39910cd05c60b8802b050a0a9c658405f80be4dc2405c1390e520d7cadf480782721ca4a0e8485066d1fc6042862104911f660d792c702d11f5e05580328fab0d8c11d94a10ad51f1e19d819f051e4c3a3e0d2090f231134b0047839e4a46041f691d08ed341fc75a83ed20f116762ce85d90bae018c01947558bee0ae4388813a85eb1e5c1c283090d920bd23a7c7750ee60754685819f23fa040c2bf94dd03e91ac62ec81c50b7a1bf491895e50c3e15aa2edc5db2b25005600a86b08e8700546824741802a4f5239fc01513511c8600a8c008aef00542bb4717802a213a388c0150e411bce00a921e8a1f00542874133802a04ca367c01527ad1a8e00a86ce8d3f00549b2469b802a582a34cc0152c051a1600a8c1c8cef005462c4667802a2aea322c0151551190600a959e8c7f00544a5463d802a396231ac015276d18ae00a94268c2f0054a0040ed802a03b230ac015220d169e00a929e8b4b005446b45a3802a4b7a2d0c015221d166e00a92688b2700549264107802a041a2bfc015242115f600a921280670054019456b802a169a2a9c5e72849153633494a88a5b1cdc2c0452b852209f45ea451384ca099c7b5436d86da25e217fd2431d5506560e481c505fd064e0c981948757069c1d5450b834e22e21b8c34f06e109a625082688a131b245644507836a185a281c0a91c5913ae160957089bb01243e344d78f3a2ee2267cd0d0f050c9e06a832689831c74ac544bd8082215225ac5b71585095603c825488d704246b044558212378a229c1091a4511060848e3088770424714443982123722214c1091b0d10460848d46880f042471b44038212385a1e1c1091c450f060848e3c876304246ff43af821238921d6c015050a00ac97c43ab8f1e4e9a14ec4e705390e863c8958e873b17f4acb43858f2e547a14dc36b12ad0a062d9862a838300ac15582af13f906e6155802a83070a840154067922e019c0e3827b29d600aa04ec1870739019e3b081c90736154a017c1052b3900ae04e802f00ce07140e3943305261dcc0c48917124e0e7401581c7003a4b341b4809b1e7e244a04ec02f00ce0b0c04e8917127102760e281c7250d00be03381c5038e4a1c033809d005e06e40c1845b143906e62ca859d03ee07143019346805f00bc1608a5e830700bc033809d08ca117450c412b8a62230a04ec0ad0cae0a6a017c1b300ce50cc3b981c7038a0a4c0c4857d00ce50cc0e293d1038e4a1c14981890efe06e40e481910ef60cec0cb87730c6e1694017802500560074293863509be4d242a0848705020e841c280870136093c13d833d013a289c52589db11c223fc0e08a44813b019ca1981c5038e4a1c149877f037207240c8877b067618dc04e89df075623ca04ec24f0ab6019ca1981c5038e4a1c149809d0efe06e431b83810256243453689cb14b6068c09381830d9a03f438b8667254104ae1c0855b00ce50cc3bf81b9038e0714149809d0c6e4a1c38a83ad145628d447d89bd02561e340d193ca875b019ca19877f037207140e39287075a238c4818a530383068c0e043ad918604dc095886d11de1f54a1443a1944626e45068a1113a604dc50a4385870a0e8447788f3120623ec09b890c87430e844ef83ab936a275c4f289eb07061b343c695b483070b0c0c192e91411060e09383810346156c38a878d0e8a231c45f884b0306223425e8e448743071c79f948312ca25e44a6895f026f1b3409b4385838e3cfca41896285031dfcaea425184a2425a07ccb75204d019e033894901f20adc4c34067838e09ec03383771361019e19e828111d603e44c3835f1302049c1c2899d0a72520c04380671b6d0e161c2886701f2261c15e891b07332d9462940678faa019a1cac37705c90e4e38e875485030dd4140438581f2261c16189a286e707240e292dc86e314cc50342b186ee3e92140c1c701320a0207cc1c9038a03e496e897c81f3387c639837b11d603e44c0839b13621c544d581b529da268c3c98371056207144a486290e8222fc407941706e63fdc176901686e70dc44d581b529da268c3c982b101f226041cd89b10e2a25243148741117e203c1b9837b839203cc1b582e286e7252407c898111d609449bd4371867a03e44c081c905ca0e6c4d8834911d6571420842b185620e6c4d842b19c3e26ac350899081f307240e38359066606143f8833480cf069c29c888700ce1e3c2b688c903920d3c15888250fa60dc406e82e70d2e281c3a189990e2a03e44c042b1869e0724aab8373130203e44cc8a0727c61a5c375866905ca26ac4d1835f16ca2524158891a86e7555c1a781c9038a1d1438a86690e86268c3758673135617f417f891b060e25f207cc13901f10dc61a78539034e34dc5788e0b1302266409080f886cb07240e3836325c90d363bc877106b2572c19b433f86ea0ba218dc4c727510c6619b83330c3e1a9218bc6f90dfe1e1a156c4ad09364422145cf01055a0a2c1f483d71df90ae600a87230e4e580a156c28b1dda0f74777428b87ca0fdc1f8915084d31294247917684c3128424f848b22f50676298853b0a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c1328f6711f244ac2df914502623ba247ccee907da45123c8c26304ce453c8a283f91dd11a9621087908c2b01e4353815900ba185219cc38d0522176419c4679a25e3b7c1ed9122867317fc351856284a70b541724251a03e0fe474e413187da36ec89540f9849e03e412988f9043a09447a08e9d203e0fb41f0901b02624072128c26704ca3d9c774824f228a0fb41f0912b226a04c602680610d4a01e42cb8131048903e6129825101f10b5e9f6833884a30944129c26304a609ac16b900286330db4aba42d78cf223e2098c067006607d409882d7063119e61278c2f00f20914352859704d6098c6ca8067043a19e447ec8fb013615fc09692b9110e03b247dc0170096489c0fa4679849e30bc03c82450d4a165c0c28319035e19e400b82cd03e923e612787b70e4a53a247bc0cd0065045e0948713022d23d633291d691e730bc66c48f19a3e50aa477c0e90fc923b6048842d010a09f2475c20b285523a613b82e881d300fc94587c501d1239e3f281ca91cb51cc0e548e38e7a1cec8ef48e188c2115c5cc48df8b7253d246ed2750a59222e39b83c68eab191c33a40258046009401085f10ea919b6230866c90a316c439b89f30a5920f615382bd17b5162e30883a70b6219f49379262871348ac3db42b987120ae42ae429f8b6218441d385010cfa222c2c5883d10a20a7a09ac135026200ca46cc7770ce9235e3258952919f115c2308b3e9193478cac348c583124d9a461c38b0206067a460c1b70206047245fc0ef01ea0eb2379c6f32a4d02761668359013922e6964842a915308341078f308af71e8c2a5857a914314ec2454897836e04145ff488780ba01640cf41b98cfa06e20a8c151033d221636984f90e11220644088851fba12ac7da4885892612547dd4881976a3f92438c081033d075e38a834903ad21b6148919690af541c35f47c78b6a0732009c0130f8d017e009805e8d63004c35845db8026176a18bc013062d21560098c92909f004c67a4631802618c234ac0130d2921060098870821f004c0874829802657ca03bc01300ed1a2e009868a904f004caf2478780263cd23c0c0132c111dd600994e28d1b004c346473180264fca30ac0130c29034e00980d28d4f004c92e4681802623022cdc0132575158e009859a8ac3004c918455f80264252064c013019115760098786833f004c0cf448b8f165632244c1270e2a045a237c1a50682333c97a44598d461c22221c01300be0f3a20cc6691031066e19282cd197906361a7932a82cb16642c8860280a71744444401380a615742b0801310da13f4a6a87011a2e11bc22c40138336063408e87750aba1e040098563257a317c38394652585004e0298d3b002615742b08d17258652fc694873109fa19f4371882680a7122c34088810026084401d805308321dd42ae85610f02157c27e86e30e0e4b0c22194bf28ca215c2dc81d10fc6227c24486a70d561cb42a881651052373c39c8df490530f6c4204489891219f41ed8e02891722142454681910a122c96194510d02116442788871bc9004e0cd818d10aa34246a8801308b2110ca3288291b05004e68485e500a6106406e80131a7a10941f98d7e910f0fe468b486d90da122ea6184430916381a300c5910c0122161fd83e507ee11642218e009103066c0c688551a223554440844328ca371c1ed8dc29103014c20c84590026350421283f31b8521b60cd818d09be0472398cd3b1a52126468b45638ac2158c398858d1abd21a6014824a90af34ec6fc83db1c25215606e811490a70974a42484985da174a40cc267041a236a245c819091520ae2ec860290330f9440c482987b635fa245c48b1a5920661ee8d2489170f84713429fac1a003c14f44478182512a029c82b00a620a42ae85610d7213f2029c44700a6122ca6245c7a92e1db2029c053103215742af85c68efb0c34615448b905620a4293877d03361dd40c6875705c21a0408c444790561ae44144053905615742b08849092e122c4298053088e1704a1d8d6a80a720ac42985c11092125c02948539092124c24b877d10521dd4293875710560b846ac48498efa20a43ba85270eae20aca5e88491bd212b41708d66909f0fcc22c4849a9aa20ae3ba877d0a4e1d44414c819105620a4a68482b8aba157c0ce882b0a5214bc576482b8abe15740ce8ae90a6a2b9a414c8190aba157c4148ad915b520a62ae855f0a7214cc65c48278b6e4c1c9ff481981e64b0a340c70125c519b622b8cac891319f433f8de9091236f2262c77f285d126e27792d288eb1b349e7834d098a1a04ad9866c86f70db4384434d8d9a54a204ec34d24760c043b7809c86db1aec359856a85631e84322867483830aac15e8b12837709dc0af86788373030c24d847482e305c401582a1055606e4033836906ee28220dcc06706da255a0b8c02b055e0a841558171104e25ba0b8c02b05420aac0dc82af02e2019c0dd836906be070446e88f5139e192c43389f9053711849c341b980ce0dd414d806683071b4c384417182e2060c22b802b055627ba0c1c17100560a84033836912ba0e7c22d896882e300ac15781710306019c0dc836900ce0d7c4e74183856200ac0c182ab12ad0ac60b8806703060d644a8417190320dec0b8802b00ce0aac41482b106d227e2414c06706d223d2158c81900ce) (ReplayFast.packedGroup 6 0x21c2132c24f01f209b400887b7022e06ec79f85f70f4e19341c6815f24561ac438488850daa55acaf48d5d04c906ee326838d29ba340c0dd832b118a25fc98e41bb8c9a5374681811a822f093c07c826d00221edc08b82a125c216fc0dd42a18022093c3db922b01f209b408b88bf01f2093c13680112bfe57c479f8325145e0b9c1b18a4e82bf062497741178c9a5374681811b118a4c7491585d92bfe134488c4011822e0a84008833b02be13e427d892308f302b4ab593ea82bf0cec13680110bf6057a19dc01104da0a841c6811701f2093c19d897d09f632a4a7c897f04390cee12780f9054208740ef811b1a0601e4a6e833b26364e244ba433b84da00442fd8dba814b0e3414c82950c620294196432b871a25ec14a4011802208743fe826d0bb2045c2ff85bf0675004612780110542045c13680f929ba340c10e890d0bb207740ef82971266006c490898c8543045c12782a9073e0a84127811705520e1c13680f9036a087479f82bb06d6044434a85070656260a1b5d2c7244e260a15dc1b5070e434494889828543021c08b824f0552144c26f92af0f4a11e412782a901f20cf41b583590b5e0aec31482a10a16049c5574513849e045c154838704da06d48689291130d099e9158157832e062445f8118822f055c9cf9431022d09163ca92d72821045e08b87fd01722fa20ddc33b0ff9057e08d8f4b0ffa0fc4a1d8512822f09b40ab824f01f217f400894dd1a06046c2fc85f302e2087446292c7263a045c026867503761d3a08bc0f9049e0044a6e8d0302be093c26f80f900225374681808702e209b433a87890ee21e84177837d03420904192856b05ce1a5c3438c5f2bd6113499c842301f20cf412282b7022e03e419e8267158e31a46b78c6e84cf3e44565826723ad091607c833d056e118408bcacd18fa321c635819d022d055e136824f0bfa0044433815704da17f4a1889611e961ff42fc85f3043a13f41278f3f01f20cec1dc8017003207d44aa82448677144c1f68be88337188c2b54157a86209b42fe824f002217cc07c93ed0cea1ddc3d0893103360cec0b08157118a230a19dc77702e20df410e88fb11fa542403a874e833706140c481af06fa087419d94cb033524c613685fd0be6093c00886750f421ddc3b880f9289e24c44cc8361129d230e4618986929f253c4c34999835e06ec4a780172b8d057e0af82ee857317c415c856306f9142e6028c0d0a162aba4cbc7950f1633aa4cac5b70b762ff4834499189463f924c6c5ff0b7a0b9a132c2650ff9261e10e89838bb21e1a4c0c0f50c7d25fe12a8079187618c24bec38d2636195c4bdc2550c6125e6166837c92eb54b413391a492e71dfc3b9870892df3f041ed8e9292d71c8c39385769227244c76a493da062313424c90528abf157c49e47838f0625ac77c83e91e2d25ae1f883f722e125a6391833a92cf0fa47654965a1be43f41f68ece84cb144c1ed82650a260f6c60782671edd258e8728ed507b643ca4b0d23509e654024afc53917792576394954284db19cc136494b88364ea248fc68b25610aee15d82a117a111e615d954a84db09b423c45af81f20cf415d82a1180a303455783ab17a111e611394e884cb0994aa343198d9211e2071c5af01c509b618c826d123e4a1a18cc26d049e252c48f82950632004248fc26d123d255e0c488bf244d004e1668012929b0e3414a829700b225222eec05903e50c66142802b280a062414982970bba194418c426d929a03e41368c8312a30b6c610426d929a25441278e1f00224dd40da8227071a03e41278f4d0ffa09b41fd920d1e964f44a8e892300be13dc1e64951929a093c11380f900f2340c1ac94ef118a38e44a8936892ab0c9420d49518b2e55324a7c37d064a4d7a136cf4d04da1ff24a6c673129509b613683e71f06099c7a2494b849e089c7fd426d84ca09b47a693590ff91a8e326828500560e343d386a30ab925262cd81f29237246c8fa4947895a22024a2c88109624b4249ec7230ad51b6e52086db0ad524860cd892092731c9c2b5493581a64ac2499c285005653740dd863e92630cac0ab837c925f2bbc215492d896212bc8be44a3894e12a42519186924f1b7436c856a924732a45f449218496167c16c461d8c3a1572289c5132a91247e98d96011d7d246e25884af23091cae348872a8cf319e448d8edb07aa3b6248dc3e107da447a48bc8c52455244e87283ed2205243e14c890d8312065c45f8114921719442d38b6b049524261f48ee2920f39b47ac83db1eb524168678ec307da4332481ceb921260fb48484345959e0d146224169835e05a2480cf5b07ce3d8247fc7770f0a19c2352c6a51dce23fc76f46a58d4a44cc1f091428d4b1a9447fc3df07f23b6a47cc1110226067a479c0f30fb11a961f3912e84d755a47ae413182623d8a131cd390ef20312128d575285d04c605b80b31dbd03e6098825104c603e49e88ca9250a0874a8c41318262527a131c67311e604c407c86a504d63a7480f83ed07c2406c131901c8d4b19cc756904f07da0f8481a904104c71084131425181f223cc098825111f209ac74e901f07da0f8480d86a5203923e6756904f07da40d498a8dba84a304c447c826b04a2409247ccead209e0fe483247918ef21dbc383461580f218549dc4263889a57aa098c79104ce)) (q (ReplayFast.packedGroup 6 0x1424a4c64d0e8123762da88dd240d251e207855090a312544284829a42a481a3fbc7f7128d1c8601189e688e71c84239839f1ff51c8623986db8f5a0c4e0388674815f0c4c05781d08a931eb49854303ac020c0a274d3a90ecd133e08286db10521dfc2a48ff288e7046c07984731c3e1c82239c7210236252423984cf24a203740088b01160a2c0c5398aff09d2568443e87d112c60e6c5834963834e14e469b959a9293507c390cffb08e719cc2398e1f0e423fea490c1c713c9245648a8b4f09c62d1a48ac4e709da2d12390c11b08e61c842fb85f10316133c48a47218f4e1c8248ac7a7245e24520c5c1710f4e046c082924f0da6323c442818b0d0e25fca1b491580222c0457a8aff1a9e2bea239c607122a11cc0af931d0f6d245608d815f0d4e133c0088b01160a13cc73d46a7838e012c03c945f0afe1a9a239c1b508e5133e96a89211c3e3fec08d81f90bb230c408e818912421e9c267931d03de1c8683b86d505be1c22267c071124227dc08d81f90bb230c408e81af031224542fb87a7099e071470f89490d62005c030846d0e121e0439092a90c1609041be872d077254b41058963267a241a4fbc11b03f2133c49080710f4e07144a486b1004611b438487810e424aa4120884105c925263d395e9129241dc16f846c9243276c0088920922b532c30a931d269524464888b01122a29cc5838af713eb4e144dc49dba48e276c10b924692f7113c055934a83f325ec0fc8e9693e74a6c5e345df8eea15aa181c2c50796533c2ef830293e31b4c1e849efab3227bc79183eb1de527be1fc83ed22fd27b675383e7207927ae2ec8ba893d350ec21549e7804204ec44349e58d5e0db24f1c5bf1055278600c83b893bf574495446af8c36187c2b046a981a20b622c1c6af0b061aa24eec88726950f5e1f883d71d8d276e1058ea693b33b4439b8ed48e9f067429a874e928f251c62383491919128e25181d8938f27644e3924918e127664e3834f0682312a4d6cd811901251e3fb8ad091ff1c4429040d58066034606880d4868b2afc1a28fd89103109c2278cb487130e247fd461d91fe220425789468bd717ac4ec435b8fe20d6c6d046198c32187220eca670839120e286848292931e044a44417889611249f58189032e105a414d333105117b61af89ac8bd717b42f58c8893b317ac59c413fa2823ddc09f8fce93af33f49f549d5865e51e416c49bf846e26fa4e9c61f062d273e1bb8262939b1b5430b48b98b2e163c45c49cb8836308c9fc49c98b2e163c30149b186da25ca4bcc2e912f20b9a4c5c9b104f918062cc86008667124c8f242079316081c19949c7957a2b841a18ac6938b29cc5808b0707562bda31ec63d089d270e2d3829893834f9c31a45eb8bd6179c59d49bf83d615aa4dec8ad243651da30acd3f0c290d8e24e83628a9b00442a6492d895224b2429c5b510a502ee3cb80ba8aa71e4c2a94741a8661d0239fc1710e7d26ee00894568c5705c431545a182e216824c5c7231315265e3c989969373069c947449b8f2a126a281c1010a05166e0ea859a8fdb16cc3f645318a62340222fc45f19a91dae3c9876a89ab09cc26a49b78692579a4dac3492779185eade86168cef019c33b4071802201c24c8cb8b057a2bf2251c49f132107664da84a303b126d68be9183095e3eda0cdc17103351df63be8c15061631ba4d9c2770855264625289908fff31ec3ff49b193060a0a45cc59f11711ffe59882ab1621145628a842a864f0b9c19382e88ba7522c3ff85d2820f0c04ade810682d3019c0768168935f0cbc13d4947892e251c8bd49ab9d960834807432584fa0c9414141fd8f1607f234fd5bd0d3d26a61f290d8934f2d2c58f8b3093470ddc69c423d847a09f206ac0d5033d0dee2f887a70e420dea4cfc35f1b4126763d3870693332b441858ab4931b26644c6499b964e2c6c1848b2a93334a041a78341165926365428a7914f5262e16a833493070d7c66f4945a32e008485144d98afa13620cdc5a3033523fe968894525e222023a1c20d20bd0946367855c802b17f4a5187a111fe4f843a182510d0200524bfc7110b46157236dc6db0ab925f63d3874287570d241d5497b83f23a6c1018fea92eb1e843ab41f983f208341058eb089a7004403884d29243248427684f1175d25861ef8f0892ab3b8c8a483f9227d253e07a80ef006524ce1f0902a92635074242895c924707540f7859b9a16166a490cba309e62e7a48dc3a7131523f61f38ea491f7501c53e48c98a6e14d454248c3904e1afa1eec8c907ba27c48aa83df22fd0f767c983dd1ba520a641493e50ad5217627c95828ffb12b448d4777950629dc1848a7a8e9f14a4574462398aa188c1fc83ed21c5188e76283eb1da516be2c685990d7d145620e85150861144e1fc8ea08a170f7c1f08eaa8a0f48a428391ad07f23c1a283c3df07c23cba1b1c03910b90cee77c83e122b50cae30f855c857339b474d82731da90a8613990e484db1e9c3a193e10ce21c1c323836c84cb2c9459e830916c5091e2ea86e0837757d4123414f803e0c0208bc92726bd03e68b993431f65029679083ed1e420f848ae8faf093a454a008c26d002202940a79518814b50c4008817104da03e412787b7071a193408b85f10f4e17dc0dd8f3f04ca1bec31880a505720cb4618828f035e) (ReplayFast.packedGroup 6 0x912297cd730e9e14ba52ac01116ee0abc5d948e5808223920a1c011150e0abc54c413f828604fa529c0b9016e39f2528c1770ab92936aa88bac87271e8c2a183929497077416246d98b321b64ae846ed89321ab234fd3e703d21dfc34f46e797d61bb43734a498d42327a376c6eb0dda4772523cab715be0c2456349279dae3b1424c8ecc8ccf040c493866692ab354c11143f587ea25523e4ce770f923c3a522c5e723a90fde77080b51ec90fd61fa83f71dcd194e90b844b0ca60f4251eca3d095e12547e54a43858657da224c44d241211220bcc179007f00fc0228f4682f33e2c0208f3a8287050c0bc4a4195aa322c5b04a3f947a471424e8fce947b3f548e5849723b107b614781ec9477077c31a4a398c6a07d251bca2501cd28d689385c7204528c63eb844e945b448c495901e945751c40e649d18b42354a434c86913a20fac1f68f308b434c6c2d040a9aad602a405683cc8b431684b00858d1e9d28a605c80b71ce1105e6d084168287050c0a28f3a8afb3c9c24c8f1a81ef03dc2be815480c7018c01948a99152419c10d8eae944f23242464a25875a0a4a511c1a70add28865b18b5b0a722a0a50fc21b041e3aa250ec5a12411286e7bb80b31e25286601e80471d0503560ea8d0b038e0a3c0ef823501a911262258449015607c250bc4c70909285656082c11319168698d96010b42526c14949ef875a0a5a0aec9ef02ba28541f783fb1ddd28560ae916f07e23c524e8cefb07f2462a4cbc9970f1e1e6467647d7814e1f5a47dc059089d21a6a7e91dc8d9b30cc61c86cd19b505761fb83e907ea3bda0aac15d02aa067a269d16f238e12648ee43a387460ea48b4433388c62b72134c33310d2134a130c26104d1134e81790368667418c82a903284c3098419984ab09a50cce13083332305123647d8b46840f52d4552820684d3350c1349187091a47a24d3d1c523b212648b6452f95da14bc57348698956124c82b47d980863d1a269c49522e90cc616681730ef20cd2046c08d0fb1062e1ac876082ef187c19888691081017e02f89d100be134c0bb818a85ab18441bd418b8f4e1ee44c5417783f2017c2fe818b0e0213ec27c84d3049e17dc3d381710cea48bc3dc86470b460b546d3817689a7134c02f49998e2214920b5c08f02d51dde4cc87768efb1df44d34a1389fa4a42508c53b14fd26664cc830d060e2ae2501cc6b184e0c2466149819d6e233a02fc05f0ce525263ca86ee865f0cbcae4491397222ebc1848b7e920b06dc91349038b261d4a098c131016e02e473746778f4219dc33a40638afe018a197c0f30119017e5088a1301de03d44a4898b142603bc07a8949043a28440c5811309be007c8fc8171056207e4a1885e50cb602444c095ff145e293c02f8265134e2794307878b0d422c7436482450dde2c8445b936d0f5a15c42a088631666052c59a405f849e240c489940304ee36cc6d387c705ca241419787e100be49646488a0294272844462922b13162314915821d1422062c26f801f23f205c415881f9286217940438091012e02642bf8115034206dc5178a130eee099459089b90a7221f43e88ad713ca183c58e8b270d920d7c66b8244942705c4158824f0cb6240c13b8a4f05d1284610e9431142203bc07a89490f6d284610e9431118a0e22507cb7d17460c245c541778cb605dc46792b521425784786408d812602342bf92b890e301f443849039206500caf08912941b160493a87c6941328e43f04933941224cc74f4a0987aa0fb47504a078c224cf24a3c431128e10aa047c095011e15fa4ffc11113fb01dc9dc43638dd216b41b1428189561cdc14049fb835257ba4fbc3d713ed27c61ea8e8a93cf523474d49d182e209b24e0c6d113e125f6804911d0e76445a4b4c61110310b5616a807106be0b924b2c3d51e1124f6309837a85030a0445a4915a8be0cac71c48db808638323fcc6131c190a0692d82808fef00f40248e9a8317062c339460f85560c24584418b8dae062a1bdc5b51c5e074a178c827149d062e08d946503150b5e1788ec30172433a0c5c11b01de03d40c5847305ae0664904828a85af483414541998c9a27020c5c11b28ca046c0b882d712fa17dc0c592912862057c915837b01e6167c07792b103f2245430580dd0332196c239824f0c1e11b44d18769131a1ffc6088e3512791da611d8bc48c1f0b84490827a8c1b25a413b833685af046ca3282d685e3271c55684ef0fed0b5e08d80f301de0374a18929102e2196c239824f13fa1fe4178877f0c96192432291f912ca0b5c13287771642164429c828b0f06233c1518bbf1e2247345aa88db0c2246ca178c9fb0236057c9158473145e18341788377017e27e2306d5ff25ba0b6c13d89e7050516762bf859c85e327fc4fe87f9023603cc0af922b2862196c239824f003e19d41d791f90f121ddc590826513721e0c3b4887b05461f1c71a87e30c1a183c40689d1111a0bc458482ab16390b5ea18801f23f21ddc5908265034614e44dc887d0fa234dc4cd817106be1bd416b823b0ad527fe4b289fd83f233c24fdc11b01de03d40af817108e616f41708c4f0afe167430249f985ca514c17449f7a1da3b3c1ed90de9353437c1f690fc87af0f5c4d48ec493cf09dc3b38da693cb2cec1558b16842f082c10b8ea492ff018434f4963812e))) (q (q (ReplayFast.packedGroup 6 0xf163ee87e3106a227c1e2858711a11fbe26484fc8f9b1f9402287cc8edf1ae45604195832a2afa333c3870fdd16ce2d9926286e70dcc33341778ede05da0acc7ad245d054614889448137012c04d8159070e054223ac475281d22060c888808c1f0c34307457d982e15f24fec38713f905de3bd8176937f071c4df472982721ca45e24ac58a961d62561c56b082a066a560c37704c52afe36a8640956f14e44b0d383102a21f411487d11afa09f2289c1e3129d0e76262839c8a17258451f42ff85fe23f4285851291fb23f481c43f787ee44f2556c4951d1d2a76a998226932300444c84a9b807601147464a99806a026c01b4a97a01e24ac86d4a95929e0ba2194c32905d12a4e9e885e327d52a461738cfb28d52a2e5458fd4951f13fcb064a8b95162a3c7dd4a8b9faa2a2caca80b71e792a2e74a8a8b1fd12a3e1f68e94951b18c42394a8b87f23f52544ce77155a3de2543d18f07ce3c2a0b7c16f002917760cb83010bb923668c28f2b07b646a23c2c3f31e1d042e08582fc871b1e9c38443878f0a342c0ea838d070e087407347858f0a23624bec97d21ae434c39b90d494e756442de86870b451a160b886848e6306bc0b880f30e6203cc46247318e62023c9fa45d38a02174a4afc133090d1eae4af90f08db30b4436c47058f56327236bc67d19f11036043828284c71b5c131408ba48a1f943e287dd244a0104308806f081a4cf404584ff0e0923ee9d493eb11f527fe2f98226920717046dd40eb842203aa461c5bd28cd21e630392e100bd084e020821303fe162499e48618b7200ec10881d08bdf431c2f790cb07f23b022f7cec1218e17bca3282e690731f8492c93528fdf044c4ff47df8122253a2f7c3ed2171039691980e48b0b34c426a87df0b0a17ba3e1c06d0fde1f0c92c929d01160d24a4248298f4a1e847fd4751910e57a236dc28f04f51b5e033879f0bea17ec48145df8e961d1c41385de8d9716d441444cb8996067a337c7910ea115ee18193f888d30104a3d884e83ff16e4a3881d083f707ec0ff4405a56209821ffc5bd0aba1b3c46141b180e250bc15440159522005454b81b1274a2a6a0d8ca91002a2a5c2bd8a990f5a101403884f103622a3c22b86d70ae213dc2a08a93152a1b1c1de8469097e218433788390bca0ffa0d8ca91002a2a5c2bd8a99036e508c27b8a930d8e1eb42b8852709e201c47289349152a2a74234878b0d4219bc2f286ef116e218c40e81b08af72a4400a8a9705860e7c54644059522005454b840526da2a4a202c40515322a442bd806914e61b6c54d8a9d0d42154c1578a87116e218c27886cb151221e456046cb802a2a5c0a586cb152a394454746db952200549d28a968af710145458a98880b2a4400a86db152d050e0db84f70af500562b28abf09da050c54c801528622a3200ac405002a050c54c8a89153a06ac55b8a9b06121b24a068a90956f0e3c55b8071285d10165618a8d02862a6415e8a73080a5732561c14328622a6200acac302862a64a188a8d09ae21fc45987a100e20aac54380151536344ca188a8d070a1014544414382862a2e1618a8a958729cc15e8a8b87362a320a1ca8b1512196c5618a930dbe4014a91814295872a2c54482af186a2a1c5478a5f20092a2e54e8ac3153606aca4e887f11662b14548833d03561a8461f80bb0e2a2a341ac8a8a958b2a7443f88b315221a8405d941f15192b0e70f8ac185862a3255fc461152d0a7e2e6829e8543402c1508f58957b0cf45e54a2b8b7228aa355c7e3113e1aaca1c867d21792aee809892b21c12ae6255892a90af16f442b4a11a88a27b2246ca110919213e02092068aff0a3c30a43ad838e15fc1258249075a213a47dcd5311f607d255bc011156d036e0c880da956f33cc5394aa987c62aa47554ab587b64662558c4250eb10f7e55883f907be3c0a558d1a707c23ca24b0cab107f22582558d1af07c23cc251fcf1923ba0f9c8cf4a3d947a28fa556c3e71ed92aae6b191c095530f9481f4935aa2e2e4a265c4cb1269076e2e681da950b13c418c4a7f8e3e1e8c3a945db8bb60f4253ec48f1de129e6176908294ef0f341e580172a81193e327841a930f261c1134a718a22109a537cc71185a0c246654a6daada0ba24cac99524ad29ae0e2806100650ab687082ad1f4109d613a8e9c94d307546859227258e1e1a533c2c515ca13f2532c3c927b9287e1ed8fbc850f3ff41438fee85a70b4c17149eda752088a3a1ca1f0e850f8e4f683fb07c63a824cbc19f01a2265a0fdcc8520be07ec8444a638cba3fb206dc19701b61f5a4afc95f15a529860388aeb0551297e0ee93d094bb01c4154838d0ab9296e00890291761289e00895d6852b4c742ee829487572ddc5438b6707562dc24d5cbfb051a1a8495b4217842e26aa508ca2714222d7252cc2a717c51d0e3a18f2883e319340f8459b8b3607d252bc5af28de2662529c1572639286e0598f3a93ab294c50d49c398c20ba222ecc9708ba331a3ead1991e260f9c8ea4205838e1f52005c20500151c8e49992b48947137c251460d8e4618324cbc08113a9242e0b889c283db01640f648f78aca265a3b4c7270ed107260e488f688eb03f423a438b8f1657ea009c38b00250ce60e2833886d751841b547d59216400214fc495053d0d961b287d48e9f3064590424589e6) (ReplayFast.packedGroup 6 0x2c440088a2718a609145fb8251154e03cc1ba82270bf2270a128c98f132600ac0c6938706122f345dd835f0ece57642898de6848b2fc4015867104a2179436786c1111e0912340c3770ced0e661cf87ff07322fea096c12d05630ac45fd435186d20ba2158d41f00220da45b6412d8c961a045f888a30c96196c5fa8461131e264c0158bd9057a2c440969525061200445138bbb244219d41588f5506a21dc45fb95fd02e62a9c9c38bcc825b2f643258dd7057a2c440158bf700220d3c1a18b6d154e2f347aa812d16d61da44ff856a8d031a045f9843315b91a06161839f17b118c635e86b50c55186e2da933a8c3301c414b82a88c1b005c32946019d262b2c73f4321824e0c822efcf1d15162ab474845db834600521c3c3870d5116761c388708ad30e1c2ef43ff870e0ffa2b1c3870ea115861c385da8abb0e1c4c3452f870e265a07bc38701ed05561c3815485e30e1c1784177870e05da287c38713b9139e1c3891e899f0e1c39044cb870e248225fc3870d5d03461c380d088870e1c47c43fd870e221a1d6c38708850e8e1c386b0862f0e1c18b4389870e18c2195c3870d290bbe1c3884080ef0e1c03b42d3870e1a2a156c387104d0a761c3878684db0e1c90e4255870e1dd2124c3870d19034e1c380d2840b0e1c2b14201870e1582064c387019107be1c3855c833f0e1c0cf41cb8f5a15042b841c7870e132a0bec3870f421c743ba4123824605c433985f70f4e19d42d195cf0bfa4fb40e38b0d00d205f20e3d3a50ce61e9c33a922f0bfa4fb41538b37035617f459785e5038e2ccc1de8dcb09ce0a7442388450ebe1d7441b887b097e0ff42b484931661071e1c381710bee191c3d384f9099e060a0bed2211d96248c1008eb282471e9c91793a501e1043e22b8b2e81e3118493d4095870e0a44358406580ca09dc04a810f0232048c0be941f28a2049496a80f082fb048c08c806504ee507c092867301cd04965178a4e8247043c0e380790232253ca3a82df00ca089c10e8a4f03be01846d3860d2522293c343868310ae0e6462f41198232089c1c381c70d5e1acc2bb4119870e043c0258079038e046438086af01de0db434281890b39046608c8064821f043c08d80650e02089c08cc09525aa240c13b941f038e03c413680e6821f025403282770b5e51d44e185c10b7a09dca0f822725aa03c46d38de703de1002078c2770466263462140958132019603c956100f2043ca3a82491c72021c04a956f29962a6408c86bf28de270c1ac8065044e05f2032d22100ca20d402f860080cb0e1c08d85e5067a1a0c26f88c503ee544c413878917f21eb41778c5f03420eecaf59311299a06740088015040a3e440de82ad12260434091812503961f9423080f1074601943de4205941e2aea0cec52f27fa067465f85391971046604a810f28ea38e42d785bd044e04641ac94cb02fb046c46285af071207cc0be890509f9046611388c529960b8c16681f3071206d460f82ee812b043ca3a8e3900f202541d6836105a5043e1c38079038e1aec08781af011e1cc407982050232274c125410f81be4eec08d86ff0df20e1c087861b0655043e1c386bb0d6601e40e3824906da169c0878a5104aa0b8a256c539034e4e0c9298ad683cb12b40f2437d870e21c4126419388c2118c5ac40df9c3e037c08d837d12f6037c17487010f4e05c491086bb0a1d037e1c386d512f61e9c83b82cf244205ec572817105be03d407987070e12037c97e85a50bee1a64a32866711f2168c340861903261c444ac437d86fa25ee7fd95a705510df61c3807120ee0b7436a817315ca05c43d3899d0bee4bf42b182a506f9194632889b092730e1c546455f8ef2157a410c01900521e2a253c87d0fa221ec40784a715ad207e35a86bd0ad51e2e51d8740831b14e40c64671a7c209422c5cde72bb2253a128c3870f42094433844a7a8d24dea094c35f0251117625284a7151510de32593eb12f50cce7d68f851f560ccc7d4861108323a1a199c3331f4e108479c8e87016a3eaa199c3331d0d002e91187e90015100602f80e686ff097470843718e6e5212199c3ed1f5507962558a8a8253019c36a8767056648ec0f286bb0d6624e2084c109273e04241cc87ff2862042656f828502123314231845714fd04260d98333283204242318cc88213068c56f93a50212118c6638c6d0f160d3c1cb802d1852297c094410995be04242318cbb1ca204a622b8c94821320844538825103a1f4c40f93a5021204a4389853326822814aef8401089a11743c58463146631b464a837f069e0dc421b93e3111a1b142c54adf873e2fea56ed39f02b22f9a53fcbf308f232521b3c36714fd2b6e0ef8a248daf1f8c44f86d695b350ec2c8944895ab131c27e4ad38d0e51224efc5d913bd2b462638dd888971f5c2254acb82823caa13fc22904fd2b2605980b91ef5174602a85d104065302563cee5083e3b72560c0b929cd20ee258883a957f452c8f9873923e12a6e074889a943f2f941538b3c8adb23dc2b6492d83b224b425184ad23d920ee2db80c10cfe20ea4f8c9f107da287a4f8c9f11d190d5e16183568463488c3fd867f0461014e1d2805294932a6c7c580391d4909d673582751d5925160ab8298906b166491081f28eaf112465445938b261d5a2c3c02d14922902002c00503a5)) (q (ReplayFast.packedGroup 6 0x4c344bb87110a8e130403b8a57158622e403c803312c625e20cdc19100124fb400f85fd09fa04142fc85f300be01dcb0092b918be1544a378aef08f62a440cd41918f4217f41584155a28a407c7b194fb011644e201ac2e706c20bba004c4a10322565401a89d502aa17e40fb865b084a107c1dc8017255a002405c80b32a7225a47b8400980220f0c30880091cee13547524009816e002473543c39cea02dc78542f38c1625dc1734155ab2a2b2423f40398bf217f40b883ff0f4251ba01ac4a102e2149c2fc85fd0be610b40c880350772006400d841d082a072c2b5847b09f900d60aa803515920f0c17980c30cfa12bc01c930111a10bce32d81f7006a0f0c01c8155095e0bcc1e343c3806a5194aca80b91435055601a85270bf256541dc801715820f0c21785f90772005caca85fd003e055433a92ad0f5a317a136c04504d900d601a84a18bf236ea01ac03508ff39fc05b8f16806b196c01a847f28ca07dc00884c90a5a128444e8cf71d05132605b8f188943196c01a847f028200442578a9b0a5911fea3281f71cd23a0400885b10a5a22743f3954f1cd500d6293946503ee196c4818d19078600d4008847f094239a473c8e6b092e030c2da9207141a0dec6c487dd0b1214cc5d244a1a966050425080b71e1d128624b80c30f9602dc752447f8a4e180478f8e931cfe3ab424b80e911cd10be2fe877f0ee6192c9c4857118bd0f0e2fc83b9003617f42f981711bb229cca3784c90f420f0c2c943c781663d22179c26d0166237c3f1889f1efe1cdc468858900221b2a136c8df0fca4a2c3ee884d078e0bcc299923c8323056432594650bfa055427e84c7118a113a0aad22f0f42056432593ed003e51942fe84fd18be2314082830508fe4c4406cc19d13a9032606480d913f6115c2308b8902b22e4206cc45708c22e740ac8bae8193115c2308b7b02b22dfa04dc0d905cd01de2fe8c5301ee5194053809b00ee17f406440eda06a0f6c75640c9ac02044400f86750f421eb462f8305125d029e03b94650861026e03b80f728ca17f42f980c908620444053819102aa026a053c159022605c405340c98bf201dc20789e8814f110c1fe80a7015a03b40fa84fd0136193c136842e8137056491787a10aa101de07b8111022601dc0b8809b00b2253a04dc5fd009603dc04d809902261114629811100ee519422180c914d6007c6eb8c5f0942146453844a1890e15442cf888081370444089807702e2199c04d805901d91116250886688271eb4158436580b20d9207bc5fd28ca314c0b8801f05164ea4b00806101ee37dc02584d9019e00ca07bc5fd18a6219ca3285fd051610ac158960108261e842078445086205c407b855088ff11fc2a844c58af21f1a251cc5f00be01944e844a18bfa314a241c06504f511ae2db8ff488ab279415e8a5888a7496c429444182e2168a015c2850056169a1bcc54f01e60de496040e38186038a165c2cb14c50e2e165838a88770b2ca1a442985964ed2204c2cb1195101e165889088070b2c44643c38e9a1d240f741078392041a1e0c46108c62eb20ecc4a303b224b40f28fde87633de43328f7a875f177414b89de855b16f4156856a85970f0420182cb2b2a1152165c409075e0f0c20183b1059616f42eb87010bfe196c1e0840708760044262846a878710a420183b10bae0b2c26881f70b7a1c042ff8011056224ac3d084930785100e220845308060fcc22a44398186125ca25441192962742204c45307e2100c22a43b18762100c2aa845488070b2c2e08dbb07810f0ea3783c28783147c20842cb85960f0420384110812114c21184390852100c6a6924110c111ae211840288130f04203843b081211ac22a870f10e620bca4a842888d70b2c208843b0812101c1e0842110de100a204c40707821cdc2d882cb082212ac257845508d651942208421080619946a242cb8782101c204843b085209cc165846b095e050447788cc859712841d787370a5e115416583c309062b641d844a18942144a241c7370a5e1154a32844107ce114a204c3c1080e0b2c1e1855b075e10a42868455081211ac06786370806120c26383b10aab0f6c229450d883e18dc201440985960f0c2ad83af010e155c2ac8555076612c4204850d194e32ca2adc4290ab6115425280430b6220cc1da455b883e156c20142cb8ce211542ad84030596107c21d455b8ab615a4214467180863992289c5130e1d18de2ad8569881652b442142138dd2084a289c5132489071e28881c68813104420184550b6e12c4204452f8aae155425a84ab1f19147e05984528813102492594f28a271f9c43b418389ea1ea40c141c183822cdc1538bde898b353490c85b2886b00446c8439dabfe28bc0338a4f0b7a31fc2b443998c3e0e221b2c05d03c614ba004c5b50cd202e405b8e751ce6184421a862f112a227491287e70012481a136c3d1088a09b2198c6e91b5e3952096c27306f502860968e1f0ffe02845dd812d06622fcc3d385fd073a13147998bf109f22fbc6a7929317cd0cc60968e1f287902860968e1f17b202841618bf2814304b40bd8bf11c3e2f643ce84610a3e137c27c941117de21eca1788450c6e192c5f380a126450ac6629867484a30ddc910833106ca05ca122c539094d04b60968be708ae2fd41cc8bf10562196ca188bd9057a) (q (ReplayFast.packedGroup 6 0x40c2ae8009032e07140e785bd0c56167c1b685fe839f1764618818f030e040c2ae800901fe041402e81cf288a0f5c08d84fb0e060b9c12482910cae09f465495952abd0f5e07f811112e603d43c541cf8bb230c408180ff039e00245fc87f4839f1764082805d0222511421485bf07ae073a23fc071074618620adc02b052d054e0a9815b033d11f60248a18808f011c0229530887b165c2c784288337066c32c43bd877a10f212ad28904a90b1624282c528d511de1c48255085111ae141809c88d3366446f426d91ea190c2f4866523be09b48e4444584ee02721b1cfcf21fe471478991d506c6476221cc04504e2348212ec25d127910be47b856e8853181400485fe883b10741da85bf2ae51076aca8282859f0b3c17344178b7216c48304415a7d6105a1ffcd5304390f1e2dc8438871b451439b914085af25ac1c44295a7520872133c00908e60e3400487b90ee21ebc16b82670bb230c414a87a10f5a03b4326874f13d6483418281ab023608a411993db0eee03743be84ef09c214dc62889b519b90b5e14a87b90f421ebc3d6800901da19341c6815f252248ac98e935d0ac606bc16b827713e50e3632693e702e2057c08d931d046a253a14ac7b90f421ebc00480ed0c9a11cc0af922b263a4d742ec8c31023a06bc73d847304ee276c4c68ee3227e0fb41f09125263244c2124c24914020b62076c0270be203b436a838d0996294a076c0270bee17c4004864d02e20a54265846d0d4608dc07643c389f24ac2189c5b504e611a205acf9b07863e6418985bf016a36ec79b40b5816a3a121e1c3ed1d090ed6004809c874f175c06b43139d0a3e8c1fc8f9a81af230c00484d0813b0c4c70f801107860e9c58081ab076a196c06b879315e60c4c03883c72b4221ec40783ff073602749fb8b0715ee271400a83810e2a0d24998865f024e10a4360840287ff0ed400883c30cb6035c57a86c9076a00441e183a716020f1cad0887b0cb6035c3c983130736507c9fb8b0706b22bdc4e2865f08750f1e1d3801107862c041da865b09e6035a1e1c2c1076b0c4c008839928622c0a1ccc31307320d641898011076a4a145d68e1f17620f0c2848b8087870c4c04e839980220e6400a93f706250ed6a18831287330c4ca1883131c3e004406b8b85074e2eb42798398874f0e7c1894399862606d4008897112da2eb4889882913ea2eca1c2c4f9015103b63d385f70be224e414a855f0c3e03b2189c7b71ff60e1418987ad10524fb400888e113ae4f34226840f073257042a843999ff60c4c3d6838500221edc47080ad26364f449f58673074e0ed430285bf0b7a01c42188615132218741cc81d8876b004454988e0874f3fecae787b6870b3fec18987ad1052007c3db95cf074e179432d801108e6085c26f8af9160a2c0426b887f11660e1457a8173054a24421d3c6731ff5066e0cd83ed12c90e66a2384c70046139c38184fc81270dd4ae48c4f012619020f7d1d70e7247620f1c7470e9607ba085c1e302150c0e004867285e725ac94c42f1892a16aa158c611074e481c30d95550fb900162dc867d0a2e140445288ab109a1f9c002847684d30e642bb423da13a09f20ddc02112fd03de0f489cc81db06ec12540eb9cfe39ac1388e6e819316d446f87371411029ea32811a80ef024411e4009801201dc07b821c80ef002408d403993a20872004c009007201dc2184039819203ac81d80eb0bfa0ac462980a700ee002420980ed1f221fbc01c40ed8bfa0ac400880c901d6286462980a70be605c432d8e0d0c160ab43d082f081d717f40088c53014e03242f981f70b7613743f0925901da03ac15880110012017c064826905e63f6c18d896e85e7583c064426981d600446bb80c881d70ac4064800900be01dc1348fe31e56445c07591e706362362134c01103ee032426e87e124b216ec2fe8c53014e17cc076c2f102e2196c39687a1055a182c31640a780220324179903b0cb6002406482f3060603b422285fd132a01dc053803d04d220b492c852d2a4109a61da846b04d22b5482140a78cb60324179830300ee029a076c65b01920bcc181807701da0f6c053ceaf0a5a226c418923f014e3a0a076c00905e603b2181c2f3019201dc75483ed20950bce06481f712560ac41818009132a032403b85f90be618740fb84dd0fc2496432d82f30c5d0c0e03b83030786029c7f143c383ee032426e87e510620124235830300ee029c545430383ee032403b80090ffa24aa064c00901923be405c9170856301dc05340c980ee0324053c0a70439064639b8a0c81930f1c0048191132a17f4209801100ee137c2fc85f303ee196c2f28427056210c496487af0cf60ffc1e187e30fc2227c92c8303067a09dc3f884150192297c47044159f6645cc468916c860700442c08303230e324489343ff80120ffa1e3c00903222654008807703ee196c1e3889d0fce0f0c1ffce9f017240b21e3ce110b02427c39b909a832301dc00484310bfa314c0c882f08787481caa7803b1d110d863f185890f750bc62fc85fd28de00241789475003e1eb41b984a286071cdc39e912c845700ec603419b845645ca03bc5fd082600240cd922f0f4217f427e810500be01dc95c88c5262215420cdc5fd286213f400485f90be605c40cd857b0dbe106c181864f14ce272c23e847b0a22) (ReplayFast.packedGroup 6 0x291c614834514de14e45fd8a0104890d163be830317f60ddc181890d044e2a843188bf913f10d0e0088a0e84df06cc1a180a1283229bc3be83451852291ca6482c318de3054113885704de18ec62d936d08f109be13783830d921e340b884091022280461e937b282e08a416385a104fa0b9c28187de84df1c4c38a826e868b00242a443438efa0abc2098c28848b068c93f82c318e2091461e425386be094a18cd2f524a63f5a112c2252bf10ad631d879910b5091e23180de8483004406f82a907364fdc1ac839f055e0eaa084c109195108965218ca4835b0b0c1558bd0834b00249048436833f1a041da400ba3ba421c00590ac82af19940a6c01101bd034e0cf80d312bd051e1e583cd0b32585a06fc0df175a051c1cf809d14c2255c15441479702037c5d6809d00e20e7c5c981ad002a0694154814d06122ec46b884fb128a055c29381df0c32051c5d9811b045205c406e894f136a08fc5c2414d81be2eb40d68ba1048205342a580df175a06b45d08241029a20fc26f8224829b037400a80df175a0e7c5c98bb3126a14ecaab88250fa6282c0a68bab01661504768424181be2eb45d08897174e138c112c0df175a0e7c5c982ab035a00545c08399030e13dc27d8ba1174e2ec4366879b06322ecc3d182250552027419e83450e3e29743a98683048e1b840f0821e844b03f40d283972926208c42f880509860d3424a849d08dd06b62a780df835a387c04e8ba1035a05c44b8896d1726037c1548b8109da504c43f887b10be21941128105005e13e43698c490b4213342338bb3060a00549c28a05170a2eac120847b0aee089a112cba724e211e45cd41ad97422ec40d682b51726507c957833d0f4a06ac5d98343187d06b65d08bb1044a06ac469887d114e06b45c9941f255e0cf43d28bb309160d0e38a9566835b2ec42b2809d071e06b41848b8114c2292c27e8156835b06b41128ba0856b0e3c15442258a6e14d41128014835b06b42768ba0835b0e3c886809d067a0ad40d68b810ece077415441ada21a3f5c43f82b5062a201442f8399071e0aac1a1834d035a2e9a1a6d3cf069a031c23a4343867a1cc46ab8934856b0e3c1a28b8506f20d0c5d9422586f22eca0d6cbb1035a15941c7809d0552292c5c086c9175a0f0415a8225013915563cf86b91109153e0d98bac811314e44fa808915ad0236079808c8017184c4dd800b1129023e2a78171011e0c122a7c1b311e60dd40088b9082170d7c1668de72bb2042c02581350aea185a10dc21b041e3ab21c6c38d228d13a62be84e888e70c0c2394533aaea35d2297c46116010d761ae941e8a3f477c8dd905106263df228cd2910539144e01981df0e8105be043816e8a23005c34f4437801210da1bfc5b506fd06fe00b8ada80a706fc029423b8e4e08ea22dc01111d510d601d84348377005c0dd422b809208aa1ccc1f70731097e12f87c285971984165440d8f3e19ba1cec4df15510bf616682fc84ff31cc04e40bf813a02fc5ad92e92a8a02fc5ad939f08a902fe28c8513150602fc5b1856514420e74595840d08b62d7c0938349265e1194043881506d209fa22dc40d0a262a0c1ce8b2b017e2d8c1278943127e196c3d7845b270d103605f8b63073a2cac2898a83049e250c49f95450cb6115428889f4873b0e744f2839d162e0abca188b5e873b4df41199545121a4c72128c251251902fe05f839b193d02fe2b28cf10a3250c459d851315062d2c29b8fd710fa1f444a083770c8a317405f8b2b081a36a205fc377017e1c7c1ce897484a31b74128445b88b648bc5a1451980222c12289c8af0139144626f82670ce509d613e809c84df30f44018c6881d703ac13a827304de3ba2196c9e1065914362dc85b523bd08b684290ab045a46e2284c3770b0d13a67798a7d1df5136e59382c316511166abc835f09d1112e00e8019002e253a125c019087a092a19ac7a90bf6080422c423b84760cd20e9c1d3009201047b441d38fb240b20d8c1710895035e0d8809c81071704344844080873b1402f85d9076a093c0218e6d1daa020c13b8ec31d36035c76280490cb63b5c39c92770f69020e75c80830769035e06b8967030d020e1278ec50cb63a6c024893c8087136c04382831d8a3a6c0218ed51d8a16ec127805f0bb2196c1bb835f291a074c1bd87e10c22496476485811b424e7c13380d71dae249c39b8aef1da101fe03f8083033d14065ac8b3918ca443226bc01109ad139e0088a4c89b31c0c16b86fb1229135e5bc82c31701129e25389b882df0374293814102dd13462da858484131b5c46f400d8ff61fa417682091b2e00340ed44c98b7a10a2203c5cb0b923914425840680b7131ca5d8511288e016c22144c1844e002438084a38b7a55ca0bec70101ae0494651817d0c0d12862eb84c7288e0f2c01192b10b221a3c51788d7071111fe38080d70bae17542d7941918bd10662eb842887af3adc3ab950a849306ac0d18acc839f0214a534187830e3b3a0c7d3a51951061e4d48187222243f421090f90c2210648084187a4fa3d7a07fc5d90851017607f8111020a0174a22946513ed03fe2ec8c310236073c0c7800901fe040c0cb8187038a0b9c124870300e20b5c177424985ce2fe41c38a6d19f618620e7c5bd031e17646188009032e10a470f847e831f1764618818f030e))))) (q (q (q (ReplayFast.packedGroup 6 0x448c13d90db0b6a004401d92070fc249643f1881b006645441f2839122d605f48b9873906a60c546d3860b100101ee65080128067399c81680af0a0607140b18eef06960a2c3ee922300f6025c0be8171129e00ca03dc28502c6004411a807b057500ce0089173205a3ecc45d916902e2026c01942bba13222b48af425982c6004413b9099115a457c0b1827721320044211837122d902be86d81c522e200448a8902d1dde0f9c8b7803b041616d490387e1051649640be917304b2196c16186070dc602ba12cc0110a5a518c16a41c59ed202cc777416792b6058e191809d205a45c42da816321320714777834b0fc24964008800901be5214154839f2ac6059c8b6853904b1059e0e2809d00120aa40b19099205a3bbc1a587e50f8a00ec00882bb027a4a8ca2a81671ed10aee008809d0012037c0e2833905520e7cab1902d22e216d486d8eef06961f8492c81632132521432f85e51bbe00549c1887f10f622cc0da941f0576387c1b582e109be296c8b986e50715058e0e287f10672176404e8009085601e421382a902c606d4534434b886a0c162da9170838b3bbc03881c5052e06240cb88c5060a27f40598f68838b0ce404e81df038a08fc19c809d1dde00240e2807101663da42bf8e390236163c26c8a9c847f08fc1a3c94f19f60d160be811a8673087404e4323a2e245bc339815684b34fdc00a41a7834e129a0d6c1ad0e6908c612c823082db05b47e843218b36088a097cccd025e45cc2548fb284ab09543014307984a0c1c631431d801205f402f826713bd011e0238f8682fb1c042de817d001255ca16ad15f05aa40b20bec5bd0e0205f443c42fd803e0eba15fc94f11890ab64f9959505590ade33480de82fb4de423f801b02f90ab67628ecb07d20f540c383a71d8d09be1ea8927030e016c76341f5917209f20ecc40504c2033c0ec41dd8daa4aa202cc5d9033e01642df89e30ede10a202cc19f04de01640fa81dd1542168411b83390b220ada0fac05904de0ddc6a98263050609ec21e84591b4d016613782ad00b20ddc131828304f610f41288da680b30ab413785d903ea01641bb872303ee2654127819f0e5a098c5b78679050609ec21e844f1b4e073418a83670fc6206c1a98ca90722557a156c19f04de077455082ad17f20ade1bb89f8855b1dbc137c26f0f820ddc3ac8423050509be0cf828b1056181c9f789a32bda0ddc38f871d05d20b9406681fd269603d431a41fd8042016409d844281f302940cd80f9038712c44f841bb8bf633820c5c011270d05b682691dd238e0f1c8ea4147898e051a0a1c1bd0386401a097c45d199904ae2df8418821b1c6c38c85770f21034e15686fd099102de97092a90f4e1b64220878080fb01f4042845081633ef47e883e71d190226106876c8027004c540834501620cf40448b5700262a040d98b5916921c4c1a580d3017d02c65a48013150206cc5ac808916ae14a40d580f301622ce405b8b610e26034c05f88d309de0c8c1a586a110fe2ca4a8288b3160602ec6f38b2281a7004c5408731165202245ab81b316b206ac0d780f31692064c70c8ce716a102de009834c816302c41cd8b6081632d240098a8103662d640448b570ec202fc1b780df0e260d2c1a3835d165102260098a81025e02242a3816c8113004c54083750139004e5a4893b126e068c0698b51021a02fc2728013165202c45ac853711a621f43e8808916c20e6c59c8da9013a021c1bb846a8163004c59480d316a2043405f86c71692139409e81b7073e319409582bf01622d5c93080dd244d02c60a1810d073e02fc59c8797027a004c6328b2901a62d440d18b4909fe062c5b0853b0742122415b89b7118e212c1558e51016e02c44de83bd1681062e3d185430ae1050e08680bf16921a845b08697073e2ce415b8b0302630ddc562412b821a02fc1cf8b390f2e04f40098c651652034c5a886c7169213940d18397117a524c4128b610d2e2074098812b16ad04c61c983770139004e0698b51169204c45b0801316b2364c1d5401382622d840698b51021a02fc3638b4909ca06dc1cf8b39117a0d3c15f8531020605cc17e8b570ef2178409c8012826302741cd8398821b034c5a88b49274a2d6429b84e1021a062c5718b3916463f5c43f885f02960d645ab410d9652049c5a480d316a24e945ac84e10a6e04f449d893701f62d841cd8b3918ca1e74008810d1606021c1bb813081f7068c4dc92530111034e07d93a501f60e7c27b81b7020a05c405f8143057e225c13792210dbe148c91c81bb01ea22fc0694143834603ec1cf8b3902862d845a4853b0d420d3c0fe876309e2524a0a1c14301f703ec5b08b5916920c742778555017d0c7607d8b6107362d245ac8537027a00445818555063a0afc1cc8500863b03ec5b08b5907362ce45a485371fae21f43e8887b108a203c0088b03027a094420d8b2918ca0b1c6d482ab06420c7485a80e7016202dc3b28229137a4c6c21f8b4087332a8407340fb96b20e6449b81a3127626e443e87d101122ca45a4957916460f2c2338c49017e54bc07d82be879726e443d8865140a0eae5ab80fb06b300441ac8b0287332d642768b488707256c04e43599006039a1a6c37915010d161bc8b608687569405983b084df13dc9ee4245848a09bc501424586861df40b8832f0606) (ReplayFast.packedGroup 6 0x51240cd414585720fb4150413d8b7e181c3818254803b00742ca83b8825f17d438540ad8e6e1d0a037d3f9038e121a036c21b281100ee1f1839d20b1002e8a1873923b9001e0008033042e51440039465287616342d485910076002c03d8425083e53ec80c807b0e7241447be91bb0a3e1f1c020808b027a0d243ee87e104be15cc2a09225215a4afc20591cb086651342f7918d075a28fa005c033042e0004a32806d084a01bc0aa8033042e0004a28806d084a53ec037841f001650ec2d494650f8e1f8492c86330b12184451591b70dd243da037c425203101b601d945100de10b4a7d80ad025e477c8eb904f097a05143f188e5103601b41aa90ab062a0a0c952412f80de53ec01d9465025e055682686730506055a097d451015a539c69887e31036283499e858914565194522814506ad02b6a328f471ef60ec4506406f80de001ca3291db23ae413ca2891df007650ec2d48011039a1f8c44f851723922b64035406f800e1084a28803b287616a4a32806f20a20044210904520961d6c44c889f015a411c24a86ac815b51948268ad911f901be13887c7141a1f8492c86330c2219948db403ba8ca3b7c8a1901f228a08543f09259007601bc7b1842126a644e2037d14504e6095c506403ba03e514476f9465228608543f092590fba489401d9145228e3744a1d85910b52037439b9141084a107c0aa8f6329f644e42a0831300de583493192bf03460fdc282867d0292246c3e785c90595002e8ef8f7d2376281c8284007a8a2001ca32800a80f7238c0f74007a8a2519403d80ac800300cc10b8007000101ee371812e800f01eca28800723a651948e891cf0dce412416d90bf0cfe058c7ba8f811a61058e82491d1084a473439b80111455056e17f8a8901162a1c8db4007a8761644a3294510ce6001c56c815b019e05841138667078628fc1b48508800f0044a328673287616a4a28815b084a108416d822700261f042f495a50faa073401d87dd109a28fc00383e72186471c8db84951c65056ea328673044e0d0c0094007a33a4664003919480f701ec37184df28a204be07f86e680f704bc03d80ff8b7e03fa097d45109be03b6a32870a818f16fc21440ad8e1601ee11380be8003085c01994650002137ca28800a80af08843328012801b19cc11095a50025002e38586e7043e02fa000c03300025194a2891df29ce087c222800a800f1254445400185b600cca32804f0002001c02b800d030d015e6c780cf02c2199c11183690ce628da006c69720fe1b9c85f9049018e2024a444007a8ca050c2128421000e003488090832186471c8db82ed092a174a006c057001a41ac85e90c5053e42ea02bd07121f6440c14f90f6801b16b4374800d20fa12ec83d400d8dd216b4006807b114a1cdc17891c8800f050c84090ff23aa430420b91c523ae46d42e6867f07522124308947c800300cc10b94650002403c8268fef200e1ba400682ed11250006a328057000201047ae8f511eae3de417680070fd6076a02bc5b90286519402b90c320d642cc7ab85cd0dd250ec2c890c504e6084c39b90c1083e42ec04582b10a824afc05640578b7207443ee9465018e19fca32805720e23d7488091030b9a09cc48d90f7083e43fc33288dc80af16e40e887dd0ff61fa4076908305da212402b91c715b2466a076c67f0b7207443ee86e9001a07fc6d18f51210a1cdc13987330e5e1344840865d083e41ec48d84070ad1031e8e7907f001a061a056c5b90d56074204dc6130461025637b86b3012a17740ad407b8cfe003470a4033806602b404d807b0bae031c07685bd025e181c0b196012a1e25cc14c4163815a00cc03d85d70136031c076812f0c0e45c42de91730b22058c2d082350152275c9e88a65089a48e4382805914821cdc8b6949912c62732097c07b0136031c13340ed8c0603b421440c78136058c01985a1046a02a4056807b074e131c8b4812f13ae0f24175902d22e63bbc008803b041a16e490387dd0ff6031c0e488bb1f65072607a81c8818f45cc33e90b7018e0b22097c033013602a4263916902c616841198235015a3bbc03d85d700225804af583cf20ea05940118511040645c416c90db205a42dc17684c4815b00cc14a809b02c6096498d8235046e195c056803300f63bbc10e902d060a10d43ee884d0bae05c425c80d322e60a24535812f019a033c06590b722d2510c247844322d504be10e809b02c6096498d823500660a2453580bd00f640b42eb81710cae08dc069917303ee00447d988bb11e245a418d812e8513058c225896284b300ccb00821c8137026c03d803321b608640048163043a354c175902d04160c1477784350fc62034187839122460ddc146835f035a05c4197822506221b8c2eb829509924db48b891732bc61bac39b81a684334824200407b8ce645bc86d8219044e01ea0e2c5ed085502be1ad89b2806700cc057409b98e6058a019c03302c6026c043898a82cf07d40e7409b83ee45c481685b500223bbc01d92070fc249643ee87e924461f9c0de8e670012454401981631bbe3da404d82772132184c2e8907507ca45ac0be9173038a1cbc39b873304b20a2415d816705aa1a745fd42d5874a1f6c2e7840310f6159c9d295e285771cb41b489aa838b058c004805906d20a3204dc1f722e240b47778e6702c6)) (q (ReplayFast.packedGroup 6 0xe3c1a983151b4209d2029c055001e0ecc7b180e7013a02bc13a401b80a6006a039c20b1eb9015601f801b80363dd2029c00f076605f4ab2403f80a60e1401f80539eda003c1ed8e76807f00fc00783b30c0e559201fc011001e3d1c2dd83b303a607dc90387dd109a02a425c84c72aca3dcc00783b302fa3df4070803f0372510c79d82db1ead006e00d8e76807f3dec7b18739001e53ec1d981d31e8e1ed43f0925929e23dc42dd87e3113e1bb47b987e525161f743fd8067050610c40388c231eae20ec04d8f3b1ea6112c06787f1010a144a01ccf7d001e0ecc7b980e10b55006e1f8800f80363dd400e8f7d001e1bac7ae400f9ef6001c79d801d1efa085c7a388df0fca4a2c00d8f75095251b40608f57001e1f8c44f87dd244a1f347b98f690b061cdc7bb841f1ee22a3c552401d9ed2001c79d801b1eea085c7a3801d1eba116c05e80ed0fc612444068f731cee1a1c1f28f6d0256175c37186fd0e2e0c443aa89c9097e0bac01c401d9ef2006c7ba83fb1ced006e003801d02fa2a2479d801d1ed24de400d8ad11ee6030c0be8f7902023d1a00ecf471efa085c7b4801d1ee6014ca328f3b02f237ec46f401d9efa007401f40539efa00fe08a8f78803b3da47be85b9037a085ca328f3b02f23dec00e80c70b8a00fc2578f77083e3dc45f482b0803b3da4a328f7d042e3cec46f87dd2626006c3f1889f003a1a4c1e1401d9cee4c4c00b94471eda01541d287fb00320074a3281791e7616e40de8f57018219fca7b95031ef61ecc468831505d63ddc20f8f710c2201cc0298f531ea203fcaf4886d0e060b4c134403f800e3cec7be8f69022a3de4989801b042e237c01f87e5251616e43f1889f196e3dcc064848525623d5c2cc94390dc6031a064c0071e763df410b85b9097203242238f568193085c0038f3b11be1f747b4803f0fca4a2c2dc8cb71ee604547bc8f7b1cee4c4c00b94471eda015443a922509be2a9427f81171ee2107c7bb8469078a4c5c2c482b50191045e27f8f7b2c1a003ca2541159ef6045410b80071e76237c7b487e3113e1f8492c93531ee2107c7bb873708d2160c2c485e7019104560038f3b1ed212bc7bb8f7b042e237c20f88391ee104067b480ed042e00fc3df87e124b21794544937900362b447b984971eee107c7b893531ef502f606180bd1ee604047ba817d098e2a22080c0dd09be046a076c217002223c205ec0bd018637647b940e58b7e0cb41dc83890495038e38a88a081b718e492a40ab82e2192ca72844f01560afa06cc1710b1502c67308007016103460a084af01ca237a062c22707ae064a041cd270919013e01a811328a203b201ac035004e020c00b801b009e013408a94b901a20b9c83b811b118a4b1c06284f9004e35c46ec80db24161ae406c40db82360c5c2e084f9004e29dc0c7821705c645e406d824f065a096a06dc7d50162125c06188f105fd031627c80271ae21dfc3b9877b2aea15846ec852101b6063c062819d0fa9036eaba877b0ee605c49f5869b21460c840ce81fb03261f52068c083009e046c01a817d05cd020e989803520ee009c1d986e301060ee49bc858d0b521644aba870b09f20344014802307a2036c0c782170286475487f91d92096466400390c11f9e475c46f83a50b9619fc02287dd0662222431281fe81b70f440b8844f28fe103c240894f01b5034638584f92aea009c6b883b30dc60f0c045818f11f607ec11181928117085c003808a810700d40139379081a55d49bc80271ae20ecc0b882e701de03cc003819d031e1f5c9054035804e35c41d9803501e6033416f943b28ca020c2c88ce10f2210341e1819d0a3a103c0c78006810700d402780cd004e35c41d98171287651946708f8909f21d0c003818f032627b45184035804e05c408a92c702d6009c08d84f9090a2314963922701c6020c6b88117006a034409f813d0652040209fc3630e86064a080c5bf0e06254c23b40d1918a489c08a8101004e046c27c8485258e038c08b80830dc607dc508808b031e4fac2ae4035918a034404180270069045e0688083004e35c401a819c81c71484a0e8691070d022e7e791d9209647142dc82088107046c27c8485004e35c40b8817d26f21704344890305ba04549138017003652e446282d90d7250740ce87430106063c0c98a110c79020e7e791d52096471409f80e2806b568c91392fa804f009c01a870b00d7514408d4035814e009e212817109f2009c9899465002e0064462841f0ca600d4035864d001209d41a3919680d730dc10e823d00e100d601394652626005c963801b00321c0c0be85bf0df613ec2128171071201ac04185d9040a1c442a881af02d2489c01a4083918a08744e481651c3e242ca5380d680d74fb41c4402789f2009c03588c5040655d49bc841f0c1901aea1d94510b1a107caba947e804f13ec212802700d6107c045406b804e13e453b806b11f9009e27d8171031e1e9c0138d75285a14cc041864726f2170408b801721460c844c0406b884a13e453b806b1eda0f9c73b406b89f6109427c8a77083e056c035408b9ef2476c8db808b2099080e20f921728fe23142c6943a82b709cc0ad41ef8766001a0edc3770db618c20e6c0871811071e011878b2a2606fa0e1c17d20a1022e139808a82c7070c0cd41558066124c25581e52396) (q (ReplayFast.packedGroup 6 0x176400482db1b1e053c98e87f305f901be4be806f13f10096004946500be044c07987030bee1ee4287934b004a02da023c47d0456011a0abc2c118ad050e55590b0827f05c4328413d82e223fa09ac171047d034e0b880d2821b05c4086413382e2144a08fc171103d018e0b88062821705c4085411782e20cd208ac17105e504060b882d681db05c44d8409382e2024a075c171026903a60b88a9481c305c44a740cf82e22662064c17106d9030e0b88576818305c438840bd82e204ca057c1710c81026e0b8863e812b05c4102408d82e215aa033c1f30dbe185a024c067011900e60248737095600e202ac0550bb2025202ac1dd13bd003674e8ec300aa3b640068edf01363bac0be89088137082c02a8ed9001a171c25284ab093212c433c8ee31dca3b8402d833280ab3ba404d8e6f001a3b7c13980af00aa3baa057c17d050611cc15b4055813639bc1398edf0b6a02bc199886b1d46015456340afa8ca003204dcee900223b7c33485b5001a108476e9263113a1f9c761820b28ca53d4199400d80a6026c057820f1dbe310c006824f1dd2198c1fa86a5084a240c18d8ee51dd6214477040af8506026e339805302ae3ba2044c6730025015607580551cdd020e0cf867280f7107c7644055850605ba029d14f00a619cc77390250022095c06f881905061844210913a80a73104773403d819a29aa01cc453116900c6183830b061a304a00dccc1093212c47e54001842e00043398073060605c40cf801b02fa04949f6827b0be2080425f89b08037006c00082e8803700040398283007207bc339801b02fa047c0398303006600041278031113a22643f3889f09ba407c82887390dda1c8c250904680630004039824f0cb616cc2c0807b084600c201cc073060619cc00d817d03de00cc127904f23be24ac78684990942472200dc1ef0f0607bc019801b084601cc127865b007216cc44e87e709ba0a8a01cd1b307e23c2a00dc1ef0066006c8e683f11e25006e00d8089007a085c293800100a601ec3ac81e50071014e0008073042e006c2938673060605f49f6961312ea0264246403d842e0ecc00d8527000219cc0398303049e05c40258725007a05f42de93ed04f6313c213961304ce25d431081c10432368404c86f311924e345168a97283a0e443d5403d8036085c293800100e60c0c3ac8099010500e61818b4c803701cc1418001807a003ca9b8673007a006c0078073049e00e42868217109e1f9402980010282539c25780e880a701cc127803d001e085c339801b0a1a213c3f0925900a6196c8eb9263236a00f402a80730606267c13a403d807a0224029809b23ae3c5c3398073049e08341f8892b23a212ac0be91de8137022401e804900e609dc0298673049e196c04d80af1d7a08341f888dd214e05f485640af809219cc039824f0cb6184c3fc88190502127c78c817d1e21026e789809b215100f6044807304ee014c827904b1ffa184c82783b30ce6196c752803d0502070c151409b8c262062044c0332b2a19ca000c0730002292410b8053049e196c7e78f8b1fa623745454053811202bc039808904ee026c2dd80bd086a1f743f0922324b2108c2dd83b300e60c0c127865b00a63c343e0822c817b026c024808900e609dc127865b1e2e24f475e40af884a00ca044c09b011219cc039824f0cb6003c00d80390082143401982170002481c7e987e124b2498c20f8fc4813702240398f8b00020ecc04d805513060c0c13a409b81123e2c000904f00e609dc2118ffd076601cc181824f0cb602bc822408981ba01cc181824f0cb6022413b8a49084a108c019809b209e41147fe80af8fda0a1414392090e45026e0198073049e196ca2d809b1e2e097475e409b806616ec3398073049e196c21a87e124b2014c8ef817d0f05022680c91fb001e196c0448033042e107ca9c84d50c2202cc78540898ce6006c02a800f00e6093c32d83b3007210ac82884b111b61fe430581cf1ff901ee03d838c80a7498c1bf90a480730ecc02a80390ce6002400d819b2412017a01cc3030ce60ecc01c80550766017c90486970cb6003caaf8f0d145e09cca468053042202fc3508a0c80ab573c3398073049e015407f9465122d01ce1da867280ab006c0048039145e014c059800e80a7074c019865b1e2e3a9478c837b291a516c308849909563a347858f0f29323c4a01cd5cf0012017c2fb93ed016d006e004809d05060b740be801f014e0c72007c00f00e63d1a007cbe900723df400d8f7b0cb63d1c00783b309ba1f8492c85b31ee2014c7bc817d001209d413381670139014e9ec801a807339dc0078f470072525c00780891e8d00e673b86970036003c1d984a501c23dd402f83db06363db200dcf5d0072003c7a385bb0766074c02981f7003607443f1880d00aa3de413583d906223db41758954807339dc0078f470b760ecc0e9805303ee006c0e887e3113e0f6c1f88f6d1eea026c01c84c70529026e0078f470b760ecc0e9805303ee006c7be81d10fca20c41f88f7507b63db404d87e3113e01543718bf9015e3ceca248f730dda1cb44d540afa47e003a04dc00f1e8e16ec1d981d300a607dc1c781d10fc6203418782eb00aa39dc1ed83ff1ed9014e00d8f7d00aa003c7a383b303a63dec02982710f6a1ce43f187e110364964a788f7101ce) (ReplayFast.packedGroup 6 0x2dc03e8a5b2ac629541e084f3030e4fdc3788241002a032432f8a2307021c540eb887b0dca100a03ec0b7012a06d408e809d012a02dc1cf81b5001201c40cb8105052e046c2258685015201f403140b780e202dc05e890d052d02f60be84df013a02541cd81b5073e004400480df2ac629549fb86f1002a068c29c89b910f621f440787d1017a02fc0c080c980224e6205fd41f067a06d406e81490242157205ed2af0ee2507c0818951060102de04a81b50de202540da8071013a02dc22581110b3a0cac0778132816f0254610817d05ce025470f81b5118a02740048bf9070d0256008809d0012037c2f28071055202dc30c8a610532025411484d703aa077c26f817d01024b1c05e92a505ce0b1c54881770a4a0e241748b95067a1b2417a8b83171e4d444098817100a220c17b95a101fa2e4427b8b8c817b02dc04e80090c320aa4038829903be04d2040c44b01e6110c04080cb017a03ac09d40b7813a002448682a8812b02740048619055201c414c811b0d4e03cc22581df03c202dc06485fb099611b405f80cf142227042188c49012a24ba067c09d00e2002415482990236078405b828a8193027400482a900e20a640f0811b016e186400880f30bb6005435381df14c20a2c04e800909ae2e543648bf909460aa400880df0bca0eec508843126da149c27383c109e654ac22f8309026a27e40598abc817f06dc08b82430d0902de02780c6815b089c04e409f806621a426984990f09023607a8050811706a4124408388c6115c657407f833a271c51a406d819e1542034c1630065018e654800707660a2a02ac655027d00fe62781c8806b130408d402f8dea1da4046402d803a181a015c02d055e0a9c0098673003a00b4153802b013a0abc009802f005a0a9c1578013033e0074092402f883a10f402f92a926960acc6d6402d805a07e40168069005a0af404e802b006a33fc0178049154500be015803f001a00b415e809d006a4aa467f8083143e00bc1a48bc92af2202c41e8bdd1b26028201fc673006900be01682bd005600fc942802f006900fe01a9431038100d613f80e6805b027463980351626118402a8a75007e00b45868035162606ac00e80bf054a2c24307952f0141015601f802d161a13ac01a8b13123a246400e80bf0056062c0c68b0b0c1e05cc16695790ef2284c19b403f81ce00ac33b403580564a1401a80e68057027402a806306d2039c0158b13006b1eb403f80008057015404e806306d20ddc01684eb123a246401a802b003a00fc05f4063813a0da4015803500c60aac04e8377143d00d602a809d06d20dd401a402b813a0da402a809d06be00aa031c055055e004c155801d017e50c4494892500c600fc0e0406380aa0abc009943105560564087800080ab02741b4801d013a31d4275837506be0ddc15382bd08aa2a8c50f8bc900aa0704017c159005e2f5a02ac989130a00fe27980fa806b29d41558a7a805f115c000402d967a0aac58c402b964e0aac585401d813a02dc00e895b01cd009e45480ad00d9007604e801d26364f4401789d7046e07ac064401d8056007435b802702be580414c4027805602dc733804f0235007670f802f005602dc27c802d0152063c0d78e6701623984a858903004e007400987d5028203c2017c02b016e1b8c04e87912aea1c2c1c189cf09f202a4017803500aa09dc031802d031e044c73380b10a16398417f803f2a160b9c01380d1090a022a031c02b0e1613e423c405589f202a405b802d035e28543524035852e0624016402f84660d7c5719381129900b627c80350152399a015c09d005e00ac16d827b005e00ac16d82df013a02dc11a8233039214440b289f880570274015802d04ee0ba435c8118805b00bc04e8db5013a256c017802b2b2a4c6c05b85a100aa060c05b802d090a03e202ac0111952066c391803328b627c2015c09d269e02dc9d2809d12b600ac174837714820cfc13c80550026136c0788ce919c9015616080b7013a256c01582e906ee290419e833f04f200bc163809d12b602dc15e8acf188a068c38a831f102e220c04e895b016e046c26f84fb005a55640ab402b816e16f40be86b3005620ac4a2402f805e0154173402f805e01562de817d0d6601540158944805f0274031802f089602dc4ad82850dc60044172959506be0dd46c7931b20ee03bc01689ef144a1dcc4b983d32bd222140fe8165031e13fc958819b0e4642840aa8007137a027c4d384232361018e35c8394805f02dc027809d05060b8413e8235089600bc9e880ef117e243c031885d12e500be04e827d046a08a4ae482790896256c05b85d901ee14ac14795e9241a55340178107023a110c26783890a3610aa083c02d01ba06840db8113020e276c0ab84e1057a0b0463b41079482004c26d848d136a03c61618a7a816f02dc70f82bd024502de00087a7245e4e94467407f88ae1ee49178b0e80df0b1455284212669012e20f8d2e805303d431a8029020d009600494650222044c02f8025089210dc0d2806110aa0382012c04b004a0024a32805f0bb2044c08880ef01ea169421e8443085601fc28a404b81e6199ca1880830122012c012800928ca017c2ec8113022205f400080ef01c229ac2d283fd086e02dc17289af001228bc0be84cf039613f430488cf0cda03c4186806e816f)))) (q (q (ReplayFast.packedGroup 6 0x10ec1a488150ed64a5c33f80da804b399c0be952c800f01e40488075013d0006aca80010842109402683b326f2001c01282e71b7612140378aa50b1a4cd4a358227013a00ac04880bf00cd0096003821702da28f4056805c80030004aca8421017900060088001120610949e4941908420094045809b00165654013842501a60fe406381470bbd031eaca8425018d022e6dd858d084a108406f4027ab2a108401380bc804b00942268080804f089c2128421001209dc48194192792002c015808b050a038c013801281c7004460185e90cd619a40a1864281a7034c55f40df89ee15c43b9947e81a7014c39d873d23ed031e283850b0e6e0f7a010d4171a6e0b1c54f4017802e008434240018002091a031c00100c5031600084a2809f000402740bd8002031205cc0010359004e0008012816f00040a640b5800226aa058c001085d02ae00095728153000411e409f8002186204dc0010211025600083c0811f00042b6408d80020892045c001148102260008856810b00045fc4083800217aa040c001051901f6000882a80f7000405b4073800212ca035c00117f5017e00095e280b70004ac8405980024ada025c00117c101160008c0a808700045e8403d8002301201cc001155d00de0008bc2806300044d2402d80022682014c001181900960008082803f0004303400b800a002c2f4805c8017093c00280dd003e542c058802523b6002c569822700ba446c8e3802b01520b7c861841b098a483453c400b800a00948ed950b000e13743f1889f0b760ecc06e80b123ba089c01585a10152363c263800b238e027c3564025800e00141f995a500b9007e0008005003e083c33582270025007e002801f01723cba00fc0050cd20172002d4650012008c002842b03ea09f4042821d004a529a002c17d28ca008c0fb8009005209dc002801f089623b410e803d0821007e0088723033600b400f8ab9067619a40c8401f803e0fb41ea8f02805b42840198f0d00722ad47894005801200a41b4817d004600a416d800904ee087420880590122108c0b08087000205f422594650336008c089802d274a00140e3809a805b000422582db0aa2257407080ef017a06c414682251356578c0d6818f095900a60be8009189e09ec0118113043a00a404a82e48053112c04d40258896071c147808080470004016401f9dea0f848ab40018046000400f91f8800319cc01181f900be016c021802506061074014800119fe30241af95c9006e1d3c132899b01161ddc2308ab68003010c181852f000100a6181804300b6008c02f80c70baa07e4095807d0c9201ac20e8025049e3cfc7a5946519f60392011c023060600a40f4802a805300c49f080730046009413e806b0606011401582350052185c1738963076e0b444df403180e6016c011802505060d7c13e806b060610f407f8031269608d4012808d01c20b3c0cc4031804207a41264023804a01cc13e822905060cf4ae4835f181233fc035805b00860c0c90681ed00f61ddc3a780ab08c2012c96a8031145e4aa4af4826700461fd406e8443048a0484975407b860648340018089016601ea044c00306064834012805b01fe02cc483406b80b619cc26485d902fa01ac02f404b84ca20544cd403780b6017c06385d50256093c02180250606196c00181f900fa061c0be9465000200dc46783e1009643cc80690f511ba43ba03ec4df16a5012e095804a80f70094480406d8bae10f4069405b8606007202bc42300d9011618181f0804b0c0c01580250ce605f4133404386064e7c0154025860600ac3398267004a0c0c04e802b118a23a498e4041811e2a8a006c27d0011001609889aa80073b2c76a807b1d36010c76282ad000639b4a3280571dae27647688ed5016a12bc03e400380863b1402b82ad1dae276476a80050006363c21080b51d9201140088d9a800b010c76280051cda565403d8ed4800b3a6c76a8eb90c26015c00282ad1dae276499e40059d36010476a8eb90c263b4c331812c8007022476b8ed500b63b2430880571da2003439e8e9b087209c440080b5000a366c44a8ecd00064894547853e81133b54156807b9da6198c02ec22725aa022202dc0431d8a10844f9405780863b142128e9b1cda010c7628ed51e5a01ea021ced50766015c0718ed11d360ae402180df00b9015e74d8057001a09c4a46805b01c63b441d984ab093e124c76b81871d9a0ab45698bc080af016c74d80e31da20ecc6c78eb902ea00e476b82ad1da6015c96a892b07de124c5e0818706363b32071cecb0766038c073814513cd038e2118ec91d96038c073cecb0766016c02e83eb0d2e12941378ed280bb0ecc02e405b8766004405a8e9b1d8a016ca2d8ed681c71fdc2a640df8956037a02bc05f1da63adc02b40df83f224aa02eced700b70ab431140439cda3a6c15c805b003a00ac04e828304fa0a3c3118e9b1d8a0ab402e8ed728b602d40a980430c0d016e76281f71a6224ac3f288310c460ab476b8927247e12d425280b51da2061c02d817e81a317d4368870c819f007435c8262805f0d7c01740cb8692038a05fc0210a2102f601181be816f007464f40a3814600aa056c5e504d9001624a8004812b077c1b2407d8b6a49141b0933c802b01cc1544009815a0274008800901be02541cf941f036a4abc1cd8e1f0f12) (ReplayFast.packedGroup 6 0x1c16f811a800f000c17480090006001c10e81df007d0066002817d05d1005e11380158006507c0054007800e000c00a80490139005600380f3044e000c008c34505d1001e015800705be00d2003c003283e005400182e9000a089c10e85d9002214640db8d5302be507c00380630146113a008c2e901ea507c10e8021189e0052003c2df00064a440fb80cd0376033c2fa8973005e0bbca3587a90506015c130813d00fd000e16d82dd0236000c00c801f0046002400c8027000e171c00d831b00d1001e0088277008e0f541f68007002e3aec783866904b9009e0048019003e008c1bb836906ea0d7c00888e90032137c0198007004e4eb4040808d017214ec04681a7120a017a013d46b13a20292003c3690022001c4b1802113a201ac9f5809a80430bec057401f8b86089c7339209241a287416889bf01390066004821d118a004447482930055005e50b8f2080070834105800280230064008948d002e10c200cca290065005e2158c2300360fb4790400f85d2002402f833f06be0ddc0d5808d01722adc040400d801a0e7c050800f002e0034a0c8be50096159400c801f17c655fc0108bdb0aa622dc458881d10b2229c020853b263e032c25b8bdd0086119c5c34021a6da003200fd3a500190066006801709e24e945f1400f802e0034a0c8be5009a00ac06e80a1001e2f8c27d8d7102f6225c0138541176e2f6c0218bdd09c604da007c017001a50645f280a10d42013402585650082003c29d84f717b6154c45b88b110c62074453806701962f74021854106be201a007c0dd023500360168017001a0134007801906be008200cc02d002e003400c804c801f00b4018800f0ec200dc00b804d013200c4016801700961194551938310fe217c015800f006e013439680210142007c032802905d2094c1728aa50aa2013c0028c4903b1007e0158017009a02840948bb70e52081c5ee8c49003d00860088020806f00b4018800f0ec2005c141804c803f007c5ed402f822a4a440dd8337005e0b7c0974031805a005c018804d00322f92018c76100b200b600b800d17bd00a609c835f0ed248dc0618226804f1ea406881bb005e06149b74017858602dc00b8029283200f400cc02b06ee1dbc00c8026802f1cb400b8037005a017401e88c1000a2412016c02b002e00dc39680b7002205ec36a803d261a03640104017802e011401680a0802f0bac01580310f5206dc27d80d1002e571a018c0110e5a00c401c834f016e00f4010846106be09ec141808718f2037403288e880631cc40d98021007900b639686e3150a017401c81b30079008600680810086014c010802d00620a6c01c4021801a06ac021871508ca0b0c55183490a724e0c43d887d101e1f4445380210d2e4a5a029c8af00ba003406b40438172010c038805d179e1ec41df805280e3010c5e9941900322f3a021c0430172256c064405380222d9a013c0cf07362f8c1618044803301640138019009a0b0c05b402780b2017402982c3009a0ddc0134053809602dc02984ef0141014e1bc803906ee0ba49f480dd0a4e0c640218251006e0c240028186803301741bc80590f2a1a5c05084ef00a600e4025849b10fe22cc05d803704a2010c0e6801880a7017403883770bce03140294071867a01c4013c0a105d20b9402e875908ca001403984250a8a00cc552802680e7302402e40718056016402e803500560cf416f8071047208ec070821d03ce047a038c0a100e214dc06e807305862f22039c4650f2a049c0e68f9e80e30de4046405d80b2003c040405998e60e6c007801116ed00661a0812719a60282007c00f27ee006402c404d80222da200cc019016e003c39695c92bfa0dd42414019809a21fc45985e70031013627995a0803313cc007878f27ee00546ee802b27ee005437786c10d92024c039400f801e00345218038801f00340d584610056005402c85390e5a023c4b0887f017222cc1af8283021601cc05a84f30d9202ec4a485e7009500366398008800300042df80ab043a0072000c5bf002203fc00693a900c2029c0be9447000213d41dc8019012a003c05987c8803316fc07f80a707720064a32817d05ce000403e85d9009a0c9403a886d07110136000827c801b5194053817d05d20004006807106be09f420a80a8801b16fc07f817d28ca0b9c000870300fa1764080847700ea0032009c0e1023500160048c7300160014113400b80160af41618012804f13a41f8853c803f13840a5400b803a007c96a8027167a0de403d86e30106004c231801f004e2cf4a0c8b3709e629ec8e782af161a004457c83771662013434b8b6f121a118c1a18297001623a2026c53723aa23548ee86c10e7e078a013c07b19a2009c03c8b33002601343148af900f61b8c0418793036629ec59886a10a76509445b88b110c62074453806701960abc59a8b27161a150402e40798026009c231807b0dc6020c00f84f7239d0136009846300f61b8c041801f23b5009e009807b0dc6020c231801f23b6004457c8027115e29ea013cb37002601ec37184f3055e2c340088af903561cb423180b110fa229c3e8887b1252009c5008b26804f14e4313802719d201342564075821a187c060872a80df0c9c14e40678d8e1394117405d846624c2026c6c50d864952013c80f0f322b5c38a94170e8a)) (q (ReplayFast.packedGroup 4 0x313c10e806101d100360068003000a003c00180050059003e000828a801b08742f193a900c2000c07a82db06be104420d815101de28e2001c00b044e0004006805b00da000a006c11b001a0d44113800111d20874009831b0046006c00a400d844e0004174833f06be0ddc028821d04fa17640068431002615cc4a39600801b0b9c0058227087a0214010802f05f2009a005c01d001e005c11385f5043a002c00880f501de00140068a388023089c000811b09f20a54009400f801e089c2fd800100320874008828b01ea00c4238400f844e17d410e800f036e13ec0bd8028801f087411385fb0002387c01284710516007c002817d001d009683b8031004a2aca018c37300ee0652012c091012e0652007c285001d000e0018024805f0a14037402d800600ea006c055001900ae0ed800c80530a1428c4027850a0df2011c5a10019008606a800c803f000c499401b800626b200bd5a700190056142806a8027000c391400b83be0032001c003013a001e639800a80070024003801500060b9410e82270bb2031413d83a3097e03b2003c0150026087400182770822001c1454013802a087413e801703be0a444108012802f001c0e24015800a046c00184c105cd000e00a800304fd005600580038006001e00082268007005400b80030032) (q (ReplayFast.packedGroup 1 0x14007945107ba0034001800f043e4ea416f841b08e200aa007c00d00060014604837715620572006c22700160224000c2270002003400180050516) (ReplayFast.packedGroup 0 0x2400380030002002c06240038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32924 : (runProg 6 (evenMask 217) (s32924,get4 s32924 0) p32924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h36 h68 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,(R Z7199 u82 82),(R u1 Z3 1)⟩,⟨(R u24 Z975 24),Z4545,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1871,Z5499,Z1871,Z1871⟩,⟨Z2695,(R Z6576 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R Z7379 u104 104),(R u65 Z237 65)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5070,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R Z2130 u106 106),Z5746,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6730 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4168,(R (R Z7670 u92 92) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1390 u92 92),Z5204,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2300,(R Z5959 u68 68),Z2300,Z2300⟩,⟨Z3111,(R Z6851 u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z737 15),Z4322,(R Z7761 u118 118),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5349,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6198 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z7029 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7243 u82 82),(R u65 Z24 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4644,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1957 102),Z5626,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2745 113),Z6619,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3829,(R Z7454 u104 104),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u24 (R u8 Z1185 8) 24),Z5090,(R u24 (R u8 Z1185 8) 24),(R u24 (R u8 Z1185 8) 24)⟩,⟨Z2148,Z5827,Z2148,Z2148⟩,⟨Z2977,(R (R Z6755 u68 68) u82 82),Z2977,Z2977⟩⟩,⟨⟨Z618,Z4204,Z7689,Z618⟩,⟨Z1470,Z5243,Z1470,Z1470⟩,⟨Z2344,(R (R Z6002 u68 68) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z6873 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z758,Z4357,Z7786,Z758⟩,⟨Z1659,(R Z5400 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z6262,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R Z7114 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R (R Z7263 u82 82) u118 118),(R u1 Z41 1)⟩,⟨Z1064,Z4678,Z1064,Z1064⟩,⟨Z2002,Z5658,Z2002,Z2002⟩,⟨(R u63 Z2823 63),Z6656,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7614 u104 104),(R u1 Z414 1)⟩,⟨(R u24 (R u8 Z1201 8) 24),Z5135,(R u24 (R u8 Z1201 8) 24),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2211,(R Z5847 u106 106),Z2211,Z2211⟩,⟨Z3018,(R Z6817 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z689,Z4246,(R Z7714 u104 104),Z689⟩,⟨Z1503,Z5289,Z1503,Z1503⟩,⟨(R u102 Z2376 102),(R Z6056 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3199,(R Z6906 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4448,(R Z7815 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1772 36),Z5439,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2575 113),(R Z6455 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,(R Z7143 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R (R Z7288 u82 82) u118 118),(R u65 Z130 65)⟩,⟨Z1086,Z4712,Z1086,Z1086⟩,⟨(R u36 (R u8 Z2048 8) 36),Z5728,(R u36 (R u8 Z2048 8) 36),(R u36 (R u8 Z2048 8) 36)⟩,⟨Z2870,Z6700,Z2870,Z2870⟩⟩,⟨⟨Z477,Z3951,(R Z7648 u92 92),Z477⟩,⟨(R u90 Z1333 90),(R Z5177 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2243,Z5864,Z2243,Z2243⟩,⟨Z3068,(R Z6833 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z714,(R Z4288 u106 106),Z7742,Z714⟩,⟨(R u90 Z1532 90),Z5311,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6143 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6979 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z950,Z4496,Z7833,Z950⟩,⟨(R u36 Z1825 36),Z5461,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2635 113),(R Z6542 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,Z7166,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3581,(R (R Z7227 u82 82) u92 92),(R u1 Z7 1)⟩,⟨Z979,Z4550,Z979,Z979⟩,⟨(R Z1893 u38 38),Z5505,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2699 u100 100),Z6587,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u8 Z261 8),Z3765,Z7392,(R u8 Z261 8)⟩,⟨(R u24 Z1133 24),Z5075,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2135,Z5750,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6738 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4180,(R Z7674 u92 92),(R u79 Z551 79)⟩,⟨Z1401,Z5209,Z1401,Z1401⟩,⟨Z2318,(R (R Z5964 u68 68) u82 82),Z2318,Z2318⟩,⟨(R Z3120 u92 92),(R Z6855 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z744 79),Z4327,(R Z7766 u118 118),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5365,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z7044 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7247 u82 82),(R u65 Z28 65)⟩,⟨Z1023,(R Z4652 u106 106),Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5635 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2768,(R Z6639 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R Z7470 u104 104),(R u79 Z343 79)⟩,⟨(R u24 Z1189 24),Z5096,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2152,Z5832,Z2152,Z2152⟩,⟨(R Z2988 u26 26),(R (R Z6760 u68 68) u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4211,Z7694,(R u15 Z622 15)⟩,⟨Z1480,Z5255,Z1480,Z1480⟩,⟨Z2349,(R Z6008 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3166 127),(R Z6878 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z4361,(R Z7792 u118 118),(R u15 (R u8 Z766 8) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6280,Z2541,Z2541⟩,⟨(R u127 Z3296 127),Z7120,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R (R Z7273 u82 82) u104 104),(R u1 Z45 1)⟩,⟨Z1072,Z4688,Z1072,Z1072⟩,⟨(R Z2024 u104 104),Z5683,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z6664,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7629,(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),Z5142,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,(R Z5851 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z694,Z4254,Z7724,Z694⟩,⟨Z1510,(R Z5295 u106 106),Z1510,Z1510⟩,⟨Z2384,Z6083,Z2384,Z2384⟩,⟨Z3210,(R Z6911 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4464,(R (R Z7821 u104 104) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5443,Z1809,Z1809⟩,⟨(R u49 Z2596 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,Z7151,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 (R u8 Z160 8) 36),Z3737,(R (R Z7292 u82 82) u118 118),(R u36 (R u8 Z160 8) 36)⟩,⟨(R u24 Z1090 24),Z4720,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2084,(R Z5733 u106 106),Z2084,Z2084⟩,⟨(R u24 Z2875 24),(R Z6713 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z484 u26 26),Z4128,(R (R Z7653 u92 92) u104 104),(R Z484 u26 26)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5186,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2248,Z5869,Z2248,Z2248⟩,⟨Z3086,(R (R Z6837 u68 68) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z718,Z4298,(R Z7748 u104 104),Z718⟩,⟨(R u90 Z1537 90),Z5316,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2476,Z6151,Z2476,Z2476⟩,⟨(R u63 Z3241 63),(R Z6994 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z960,Z4508,Z7839,Z960⟩,⟨(R u36 Z1829 36),Z5484,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2665,Z6548,Z2665,Z2665⟩,⟨Z3498,Z7171,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R (R Z7233 u82 82) u92 92),(R u1 Z14 1)⟩,⟨Z984,Z4626,Z984,Z984⟩,⟨(R u102 Z1900 102),Z5587,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2706 49),(R Z6594 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3774,(R Z7424 u92 92),(R u102 Z283 102)⟩,⟨Z1168,(R Z5081 u106 106),Z1168,Z1168⟩,⟨Z2140,(R Z5818 u106 106),Z2140,Z2140⟩,⟨(R u113 Z2956 113),(R Z6744 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z595 76),Z4189,(R (R Z7680 u92 92) u118 118),(R u76 Z595 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5215 u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2328,(R (R Z5984 u68 68) u92 92),Z2328,Z2328⟩,⟨Z3124,(R (R Z6864 u68 68) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),(R Z4342 u106 106),Z7770,(R u79 Z748 79)⟩,⟨(R u24 Z1617 24),Z5369,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2527 113),(R Z6222 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z7049 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7252 u82 82),(R u65 Z32 65)⟩,⟨Z1048,(R Z4660 u106 106),Z1048,Z1048⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5639,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R Z2777 u38 38),(R Z6643 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3859,(R Z7486 u118 118),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 Z1193 24),Z5100,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2156,Z5837,Z2156,Z2156⟩,⟨Z2992,(R (R Z6767 u68 68) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z656 79),Z4232,Z7700,(R u79 Z656 79)⟩,⟨Z1491,(R Z5261 u106 106),Z1491,Z1491⟩,⟨Z2355,(R Z6018 u68 68),Z2355,Z2355⟩,⟨Z3183,(R Z6882 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z787 79),Z4366,(R Z7797 u104 104),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5415,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),Z7129,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3703,(R (R Z7277 u82 82) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨(R u24 Z1077 24),Z4696,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2029,Z5696,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6676,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R Z7638 u92 92),(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),Z5146,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z702,Z4266,(R Z7734 u104 104),Z702⟩,⟨Z1520,Z5300,Z1520,Z1520⟩,⟨(R Z2397 u106 106),(R Z6104 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3224 u118 118),(R Z6925 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z888 u26 26),Z4472,(R (R Z7825 u104 104) u118 118),(R Z888 u26 26)⟩,⟨(R Z1815 u100 100),Z5451,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6505 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7155 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3745,(R (R Z7336 u92 92) u104 104),(R u1 Z206 1)⟩,⟨Z1094,Z4732,Z1094,Z1094⟩,⟨Z2104,(R Z5737 u106 106),Z2104,Z2104⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6721 u68 68),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4140,(R Z7657 u92 92),(R u76 Z496 76)⟩,⟨Z1350,Z5192,Z1350,Z1350⟩,⟨(R u36 Z2256 36),Z5903,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3093,(R Z6842 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z723,Z4303,(R (R Z7752 u104 104) u118 118),Z723⟩,⟨Z1541,Z5323,Z1541,Z1541⟩,⟨Z2492,Z6159,Z2492,Z2492⟩,⟨(R u127 Z3249 127),(R Z7009 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z966,Z4524,(R Z7849 u118 118),Z966⟩,⟨(R u36 Z1833 36),(R Z5490 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2678,Z6560,Z2678,Z2678⟩,⟨Z3524,(R Z7183 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R (R Z7237 u82 82) u92 92),(R u65 Z20 65)⟩,⟨(R u24 Z988 24),Z4634,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1911,Z5604,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6604 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3814,(R Z7446 u104 104),(R u102 Z293 102)⟩,⟨(R Z1180 u88 88),Z5085,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨Z2966,(R (R Z6749 u68 68) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4193,(R Z7684 u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1454,Z5221,Z1454,Z1454⟩,⟨Z2339,(R Z5994 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R (R Z6868 u68 68) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4350,(R Z7778 u104 104),(R u79 Z752 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5393,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2531 113),Z6234,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z7108 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R (R Z7258 u82 82) u104 104),(R u1 Z37 1)⟩,⟨Z1057,(R Z4665 u106 106),Z1057,Z1057⟩,⟨Z1989,Z5650,Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R (R Z6648 u104 104) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3864,Z7596,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u24 Z1197 24),Z5125,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2189,(R Z5843 u106 106),Z2189,Z2189⟩,⟨(R u90 Z3004 90),(R (R Z6781 u68 68) u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4242,(R Z7705 u104 104),(R u79 Z660 79)⟩,⟨Z1497,Z5265,Z1497,Z1497⟩,⟨Z2364,(R Z6027 u68 68),Z2364,Z2364⟩,⟨Z3195,Z6890,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z794 79),Z4438,(R (R Z7801 u104 104) u118 118),(R u79 Z794 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5435,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2550 49),Z6339,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3322,Z7133,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7284 u82 82),(R u65 Z126 65)⟩,⟨Z1081,Z4704,Z1081,Z1081⟩,⟨Z2038,Z5707,Z2038,Z2038⟩,⟨Z2855,(R Z6684 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3922,(R Z7643 u92 92),(R u65 Z452 65)⟩,⟨Z1287,(R Z5173 u106 106),Z1287,Z1287⟩,⟨Z2238,Z5859,Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R Z6829 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,Z4271,Z7738,Z708⟩,⟨(R u90 Z1527 90),Z5307,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u118 118),(R Z6972 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z940,(R Z4488 u106 106),(R Z7829 u104 104),Z940⟩,⟨(R u36 Z1821 36),(R Z5457 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2624 113),Z6534,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7159,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,Z7357,(R u65 Z226 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5061,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2109,Z5741,Z2109,Z2109⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6725 u68 68),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z512,Z4160,(R Z7662 u92 92),Z512⟩,⟨Z1381,Z5197,Z1381,Z1381⟩,⟨(R u76 Z2278 76),Z5934,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3100,(R (R Z6846 u68 68) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z731 15),Z4310,(R Z7757 u118 118),(R u15 Z731 15)⟩,⟨(R u90 Z1545 90),Z5341,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2502 u104 104),(R Z6175 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3253 127),(R Z7019 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u24 Z971 24),Z4538,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z1837 36),Z5495,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2686,Z6568,Z2686,Z2686⟩,⟨Z3547,(R Z7191 u82 82),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R Z7200 u82 82) u118 118),(R u1 Z4 1)⟩,⟨(R u24 Z976 24),Z4546,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1885,Z5501,Z1885,Z1885⟩,⟨(R Z2696 u100 100),Z6580,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R Z7380 u104 104),(R u65 Z238 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5071,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R Z2131 u106 106),Z5747,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4170,(R (R (R Z7671 u92 92) u104 104) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1392 u92 92),Z5205,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2312,(R Z5960 u68 68),Z2312,Z2312⟩,⟨Z3114,(R Z6852 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z741 15),Z4324,Z7762,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5352,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6200 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z7034 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7244 u82 82),(R u65 Z25 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u92 92),Z4646,(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R (R Z1020 u68 68) u82 82) u92 92)⟩,⟨(R u102 Z1959 102),Z5628,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2750 u118 118),(R Z6631 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R Z7459 u118 118),(R u15 Z320 15)⟩,⟨(R u24 Z1186 24),Z5091,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2149,Z5828,Z2149,Z2149⟩,⟨Z2979,(R (R Z6756 u68 68) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z619 15),Z4208,(R Z7690 u104 104),(R u15 Z619 15)⟩,⟨Z1471,Z5244,Z1471,Z1471⟩,⟨Z2345,(R (R Z6003 u68 68) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z6875 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4358,Z7788,(R u15 (R u8 Z760 8) 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5401 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6265 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R Z7115 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7264 u82 82),(R u1 Z42 1)⟩,⟨Z1065,Z4680,Z1065,Z1065⟩,⟨Z2015,Z5659,Z2015,Z2015⟩,⟨(R u63 Z2824 63),Z6659,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R Z7615 u104 104),(R u1 Z415 1)⟩,⟨(R u24 (R u8 Z1202 8) 24),Z5136,(R u24 (R u8 Z1202 8) 24),(R u24 (R u8 Z1202 8) 24)⟩,⟨Z2212,(R Z5848 u106 106),Z2212,Z2212⟩,⟨(R u63 Z3019 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z690,Z4247,(R Z7715 u104 104),Z690⟩,⟨Z1504,Z5290,Z1504,Z1504⟩,⟨Z2377,Z6063,Z2377,Z2377⟩,⟨Z3200,(R Z6907 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4452,(R Z7818 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1782,Z5440,Z1782,Z1782⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6456 u92 92),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3722,(R Z7289 u82 82),(R Z139 u68 68)⟩,⟨(R u24 Z1087 24),Z4714,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u36 (R u8 Z2049 8) 36),Z5730,(R u36 (R u8 Z2049 8) 36),(R u36 (R u8 Z2049 8) 36)⟩,⟨Z2871,(R Z6703 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3955,(R Z7649 u92 92),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5178,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u36 Z2244 36),Z5865,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3071,(R Z6834 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z715,Z4290,Z7744,Z715⟩,⟨(R u90 Z1533 90),Z5312,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6985 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z951,Z4500,(R Z7835 u118 118),Z951⟩,⟨(R u36 Z1826 36),Z5462,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2636 113),(R Z6543 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z7168 u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R (R Z7228 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u24 Z981 24),Z4552,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1894 u38 38),Z5506,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z6588,Z2700,Z2700⟩⟩,⟨⟨(R Z272 u38 38),Z3769,Z7413,(R Z272 u38 38)⟩,⟨Z1141,Z5076,Z1141,Z1141⟩,⟨Z2137,Z5751,Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R Z6739 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4184,(R Z7677 u92 92),(R u79 Z555 79)⟩,⟨Z1403,Z5210,Z1403,Z1403⟩,⟨Z2319,(R Z5966 u68 68),Z2319,Z2319⟩,⟨(R Z3121 u92 92),(R (R Z6856 u68 68) u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z745 79),Z4328,Z7767,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5366 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6215 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7248 u82 82),(R u65 Z29 65)⟩,⟨Z1025,(R Z4654 u106 106),Z1025,Z1025⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5636 u106 106),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2774 u38 38),(R Z6640 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R (R Z7472 u104 104) u118 118),(R u79 Z344 79)⟩,⟨(R u24 (R u8 Z1190 8) 24),Z5097,(R u24 (R u8 Z1190 8) 24),(R u24 (R u8 Z1190 8) 24)⟩,⟨Z2153,Z5833,Z2153,Z2153⟩,⟨(R Z2989 u26 26),(R (R Z6761 u68 68) u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),Z4212,(R Z7695 u118 118),(R u15 Z634 15)⟩,⟨Z1481,Z5256,Z1481,Z1481⟩,⟨Z2351,(R Z6011 u68 68),Z2351,Z2351⟩,⟨Z3175,(R (R Z6879 u68 68) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z4362,Z7793,(R u15 (R u8 Z767 8) 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5409,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),Z6283,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7121 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R (R Z7274 u82 82) u104 104),(R u65 Z66 65)⟩,⟨Z1074,Z4690,Z1074,Z1074⟩,⟨(R Z2025 u104 104),(R Z5692 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6667 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,Z7631,(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),Z5143,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2219,(R Z5852 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3036 63),(R (R (R Z6822 u68 68) u92 92) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z695,Z4256,Z7727,Z695⟩,⟨Z1514,(R Z5296 u106 106),Z1514,Z1514⟩,⟨(R u102 Z2388 102),Z6091,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3215,(R Z6912 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R Z885 u26 26),Z4466,(R Z7822 u104 104),(R Z885 u26 26)⟩,⟨(R Z1812 u100 100),Z5446,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6483 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7152 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z194,Z3739,(R Z7325 u104 104),Z194⟩,⟨(R u24 Z1091 24),Z4724,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2089,(R Z5734 u106 106),Z2089,Z2089⟩,⟨(R u24 Z2878 24),(R (R Z6714 u68 68) u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4130,(R Z7654 u92 92),(R (R Z485 u12 12) u26 26)⟩,⟨Z1341,Z5187,Z1341,Z1341⟩,⟨(R u36 Z2250 36),Z5870,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3087,(R Z6838 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z719,Z4300,(R Z7749 u104 104),Z719⟩,⟨(R u90 Z1538 90),Z5319,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2477,Z6152,Z2477,Z2477⟩,⟨(R u63 Z3242 63),(R Z6999 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z961,Z4510,(R Z7842 u118 118),Z961⟩,⟨(R u36 Z1830 36),Z5486,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2666 36),Z6551,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3500,(R (R Z7176 u82 82) u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R (R Z7234 u82 82) u92 92),(R u1 Z15 1)⟩,⟨Z985,Z4628,Z985,Z985⟩,⟨(R u102 Z1901 102),Z5600,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2707 49),Z6600,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z290,Z3794,(R (R Z7427 u92 92) u104 104),Z290⟩,⟨(R Z1176 u88 88),Z5082,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,(R Z5819 u106 106),Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R (R Z6746 u68 68) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z604 76),Z4190,(R Z7681 u92 92),(R u76 Z604 76)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5218,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2329,(R Z5990 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R Z6865 u68 68) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4343 u106 106),Z7775,(R u79 Z749 79)⟩,⟨(R u24 Z1623 24),Z5370,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2528 113),(R Z6223 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z7052 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7253 u82 82),(R u65 Z34 65)⟩,⟨Z1051,(R Z4661 u106 106),Z1051,Z1051⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R Z2778 u38 38),(R Z6644 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3860,(R (R Z7571 u92 92) u104 104),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 (R u8 Z1194 8) 24),Z5101,(R u24 (R u8 Z1194 8) 24),(R u24 (R u8 Z1194 8) 24)⟩,⟨Z2157,(R Z5838 u106 106),Z2157,Z2157⟩,⟨(R u90 Z2995 90),(R (R Z6772 u68 68) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4236,Z7702,(R u79 Z657 79)⟩,⟨Z1494,Z5262,Z1494,Z1494⟩,⟨Z2358,(R Z6019 u68 68),Z2358,Z2358⟩,⟨Z3188,(R (R Z6883 u68 68) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z788 79),Z4368,(R Z7798 u104 104),(R u79 Z788 79)⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6314,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z7130 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R Z7278 u82 82),Z88⟩,⟨(R u24 Z1078 24),Z4698,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u36 Z2035 36),Z5698,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2849 127),Z6679,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R Z7639 u92 92),(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),Z5147,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R (R Z6826 u68 68) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z703,Z4268,Z7735,Z703⟩,⟨(R Z1522 u26 26),Z5301,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨(R Z3225 u118 118),(R Z6939 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z889 u26 26),Z4482,(R Z7826 u104 104),(R Z889 u26 26)⟩,⟨Z1817,Z5452,Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6511,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R (R Z7156 u104 104) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3746,(R Z7339 u92 92),(R u1 Z213 1)⟩,⟨Z1095,Z5057,Z1095,Z1095⟩,⟨Z2105,Z5738,Z2105,Z2105⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6722 u68 68),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4142,(R (R Z7658 u92 92) u118 118),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1364,Z5193,Z1364,Z1364⟩,⟨(R u36 Z2259 36),(R Z5907 u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3094,(R Z6843 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z726 15),Z4304,(R Z7753 u104 104),(R u15 Z726 15)⟩,⟨Z1542,Z5324,Z1542,Z1542⟩,⟨Z2493,(R Z6164 u118 118),Z2493,Z2493⟩,⟨(R u127 Z3250 127),(R Z7016 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z967,(R Z4528 u106 106),Z7850,Z967⟩,⟨(R u36 Z1834 36),(R Z5491 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2680,(R Z6563 u118 118),Z2680,Z2680⟩,⟨Z3525,(R Z7184 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R Z7238 u82 82),(R u65 Z21 65)⟩,⟨(R u24 Z989 24),Z4636,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1912,Z5605,Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6611,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3816,Z7449,(R Z294 u72 72)⟩,⟨Z1181,Z5086,Z1181,Z1181⟩,⟨Z2145,Z5824,Z2145,Z2145⟩,⟨Z2968,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2968,Z2968⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4194,(R (R Z7685 u92 92) u118 118),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1456,Z5235,Z1456,Z1456⟩,⟨Z2341,(R Z5995 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R Z6869 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4352,(R Z7779 u104 104),(R u79 Z753 79)⟩,⟨(R Z1655 u92 92),Z5394,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2532 113),Z6250,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R (R Z7111 u92 92) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R Z7259 u82 82),(R u1 Z38 1)⟩,⟨Z1058,(R Z4668 u106 106),Z1058,Z1058⟩,⟨Z1993,Z5655,Z1993,Z1993⟩,⟨(R u63 Z2814 63),(R Z6649 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u8 Z375 8),Z3866,(R Z7605 u104 104),(R u8 Z375 8)⟩,⟨(R u24 (R u8 Z1198 8) 24),Z5127,(R u24 (R u8 Z1198 8) 24),(R u24 (R u8 Z1198 8) 24)⟩,⟨Z2191,(R Z5844 u106 106),Z2191,Z2191⟩,⟨(R u90 Z3006 90),(R Z6784 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z669,Z4243,Z7709,Z669⟩,⟨Z1499,Z5266,Z1499,Z1499⟩,⟨Z2367,(R Z6028 u68 68),Z2367,Z2367⟩,⟨Z3196,(R Z6894 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z811,Z4440,(R Z7802 u104 104),Z811⟩,⟨Z1765,(R Z5436 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6411,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,Z7136,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z7285 u82 82) u118 118),(R u65 Z127 65)⟩,⟨Z1082,Z4706,Z1082,Z1082⟩,⟨(R u8 Z2039 8),(R Z5725 u106 106),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2859,Z6688,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3930,(R (R Z7645 u92 92) u104 104),Z455⟩,⟨(R u90 Z1320 90),(R Z5174 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2240,Z5860,Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z6830 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z709,Z4272,(R Z7739 u118 118),Z709⟩,⟨Z1528,Z5308,Z1528,Z1528⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u118 118),(R Z6973 u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z941,Z4490,(R (R Z7830 u104 104) u118 118),Z941⟩,⟨(R u36 Z1822 36),Z5458,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2632 113),Z6535,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z7161 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R Z7370 u104 104),(R u65 Z227 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5062,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2121,Z5742,Z2121,Z2121⟩,⟨Z2912,(R Z6726 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z525 15),(R Z4162 u106 106),(R (R Z7667 u92 92) u104 104),(R u15 Z525 15)⟩,⟨Z1382,Z5200,Z1382,Z1382⟩,⟨(R u76 Z2287 76),Z5935,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3105,(R Z6847 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z732 15),Z4312,Z7758,(R u15 Z732 15)⟩,⟨Z1546,Z5344,Z1546,Z1546⟩,⟨Z2503,(R Z6191 u82 82),Z2503,Z2503⟩,⟨(R u127 Z3254 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z972,Z4540,Z972,Z972⟩,⟨(R u36 Z1838 36),Z5496,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2688,Z6570,Z2688,Z2688⟩,⟨Z3553,(R Z7192 u82 82),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7217 u82 82),(R u1 Z5 1)⟩,⟨(R u24 Z977 24),Z4547,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1886,Z5503,Z1886,Z1886⟩,⟨(R Z2697 u100 100),Z6583,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R Z7381 u104 104) u118 118),(R u65 Z239 65)⟩,⟨Z1129,Z5072,Z1129,Z1129⟩,⟨(R Z2133 u106 106),Z5748,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4172,(R (R Z7672 u92 92) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1393,Z5206,Z1393,Z1393⟩,⟨Z2313,(R (R Z5962 u68 68) u82 82),Z2313,Z2313⟩,⟨Z3118,(R Z6853 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z742 79),Z4325,(R Z7764 u118 118),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5360,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z7042 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7245 u82 82),(R u65 Z26 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z4648,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R u102 Z1968 102),Z5630,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2755,(R Z6635 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R Z7461 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1187 24),Z5094,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2150,Z5830,Z2150,Z2150⟩,⟨Z2986,(R (R (R Z6757 u68 68) u82 82) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z620 15),Z4209,Z7692,(R u15 Z620 15)⟩,⟨Z1478,Z5246,Z1478,Z1478⟩,⟨Z2347,(R (R Z6004 u68 68) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R (R Z6876 u68 68) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4359,(R Z7789 u118 118),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5404,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6266 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R Z7117 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R (R Z7265 u82 82) u104 104),(R u1 Z43 1)⟩,⟨Z1070,Z4682,Z1070,Z1070⟩,⟨Z2016,Z5660,Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6660,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3876,(R (R Z7616 u104 104) u118 118),(R u1 Z424 1)⟩,⟨(R u24 Z1204 24),Z5140,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2214,(R Z5849 u106 106),Z2214,Z2214⟩,⟨(R u63 Z3023 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z691,Z4248,(R (R Z7716 u104 104) u118 118),Z691⟩,⟨Z1508,(R Z5292 u106 106),Z1508,Z1508⟩,⟨(R u102 Z2382 102),Z6067,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,(R Z6908 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4456,(R Z7819 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z5441,Z1791,Z1791⟩,⟨Z2594,(R Z6459 u92 92),Z2594,Z2594⟩,⟨Z3378,(R Z7145 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u36 (R u8 Z148 8) 36),Z3733,(R (R Z7290 u82 82) u118 118),(R u36 (R u8 Z148 8) 36)⟩,⟨(R u24 Z1088 24),Z4716,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u8 Z2050 8),Z5731,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2872 24),Z6707,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3966,(R (R Z7650 u92 92) u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5179,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2245,Z5866,Z2245,Z2245⟩,⟨Z3075,(R Z6835 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z716,Z4294,(R Z7746 u118 118),Z716⟩,⟨Z1534,Z5314,Z1534,Z1534⟩,⟨Z2454,Z6147,Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z6986,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z952,Z4502,Z7836,Z952⟩,⟨(R u36 Z1827 36),Z5463,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2647,(R Z6544 u104 104),Z2647,Z2647⟩,⟨Z3495,Z7169,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R (R Z7229 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u24 Z982 24),(R Z4622 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1896 u38 38),Z5507,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2701 49),Z6590,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z281,Z3771,Z7417,Z281⟩,⟨Z1155,Z5077,Z1155,Z1155⟩,⟨Z2138,Z5752,Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R (R Z6741 u68 68) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4186,(R Z7678 u92 92),(R u79 Z556 79)⟩,⟨Z1412,Z5211,Z1412,Z1412⟩,⟨Z2326,(R (R Z5982 u68 68) u92 92),Z2326,Z2326⟩,⟨(R Z3122 u92 92),(R Z6862 u68 68),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z746 79),Z4340,(R Z7768 u118 118),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5367,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6219 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7047 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R (R Z7250 u82 82) u104 104),(R u65 Z30 65)⟩,⟨Z1045,(R Z4656 u106 106),Z1045,Z1045⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5637 u106 106),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2775,(R Z6641 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R Z7473 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1191 24),Z5098,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,⟨(R Z2990 u26 26),(R (R (R Z6762 u68 68) u82 82) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),Z4224,Z7696,(R u79 Z647 79)⟩,⟨Z1482,Z5257,Z1482,Z1482⟩,⟨Z2352,(R Z6012 u68 68),Z2352,Z2352⟩,⟨Z3177,(R Z6880 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z768 15),Z4363,(R Z7794 u118 118),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6286 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z7126 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R (R Z7275 u82 82) u104 104),(R u65 Z68 65)⟩,⟨Z1075,Z4692,Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z5693,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R Z7633 u92 92),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),Z5144,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨(R u63 Z3037 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z696,Z4262,Z7729,Z696⟩,⟨Z1515,(R Z5297 u106 106),Z1515,Z1515⟩,⟨(R u102 Z2389 102),Z6099,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3216,(R Z6914 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z886 u26 26),Z4468,(R Z7823 u104 104),(R Z886 u26 26)⟩,⟨(R Z1813 u100 100),(R Z5447 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),Z6495,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7153 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3741,(R Z7333 u92 92),(R u1 Z200 1)⟩,⟨(R u24 Z1092 24),Z4726,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2095,(R Z5735 u106 106),Z2095,Z2095⟩,⟨Z2880,(R (R Z6719 u68 68) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z486 76),Z4132,(R Z7655 u92 92),(R u76 Z486 76)⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨(R u36 Z2253 36),Z5872,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3091,(R Z6839 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z720,Z4301,(R Z7750 u104 104),Z720⟩,⟨(R u90 Z1539 90),(R Z5320 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2478,Z6155,Z2478,Z2478⟩,⟨(R u63 Z3247 63),(R Z7002 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z964,Z4512,Z7845,Z964⟩,⟨(R u36 Z1831 36),Z5487,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2667 36),Z6555,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3517,(R Z7177 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R (R Z7235 u82 82) u92 92),(R u1 Z18 1)⟩,⟨Z986,Z4630,Z986,Z986⟩,⟨(R u102 Z1905 102),(R Z5601 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2712 49),(R Z6602 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3810,(R Z7429 u92 92),(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),Z5083,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,(R Z5820 u106 106),Z2142,Z2142⟩,⟨Z2961,(R Z6747 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4191,(R Z7682 u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1447,Z5219,Z1447,Z1447⟩,⟨Z2330,(R Z5991 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R (R Z6866 u68 68) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4344 u106 106),(R Z7776 u104 104),(R u79 Z750 79)⟩,⟨(R u24 Z1624 24),Z5371,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2529 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z7058,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7255 u82 82) u118 118),Z35⟩,⟨Z1052,(R Z4662 u106 106),Z1052,Z1052⟩,⟨Z1978,Z5643,Z1978,Z1978⟩,⟨(R Z2779 u38 38),(R (R Z6646 u104 104) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u8 Z366 8),Z3861,(R Z7573 u92 92),(R u8 Z366 8)⟩,⟨(R u24 Z1195 24),Z5116,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2158,(R Z5839 u106 106),Z2158,Z2158⟩,⟨(R u90 Z2998 90),(R Z6774 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4240,(R Z7703 u118 118),(R u79 Z658 79)⟩,⟨Z1495,Z5263,Z1495,Z1495⟩,⟨Z2360,(R Z6020 u68 68),Z2360,Z2360⟩,⟨Z3189,(R Z6884 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4422,(R Z7799 u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1737 u38 38),Z5431,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2548 49),(R Z6322 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z7131,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7279 u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z1079 24),Z4700,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2036 36),Z5704,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2850 127),Z6680,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R (R Z7641 u92 92) u118 118),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),Z5166,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,Z5857,Z2236,Z2236⟩,⟨(R u127 Z3051 127),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z704,Z4269,Z7736,Z704⟩,⟨(R Z1525 u26 26),Z5303,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6124 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,(R Z6944 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z917,Z4484,(R Z7827 u104 104),Z917⟩,⟨(R u36 Z1819 36),Z5453,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2622 113),Z6519,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R Z7157 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3747,(R Z7355 u104 104),(R u65 Z221 65)⟩,⟨Z1096,Z5058,Z1096,Z1096⟩,⟨Z2107,Z5739,Z2107,Z2107⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6723 u68 68),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4146,(R Z7659 u92 92),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1366,Z5195,Z1366,Z1366⟩,⟨Z2274,Z5915,Z2274,Z2274⟩,⟨Z3096,(R Z6844 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z727 15),Z4306,Z7754,(R u15 Z727 15)⟩,⟨(R u90 Z1543 90),Z5325,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2496,Z6168,Z2496,Z2496⟩,⟨(R u127 Z3251 127),(R Z7017 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z969,Z4532,(R Z7851 u118 118),Z969⟩,⟨(R u36 Z1835 36),(R Z5492 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2682,(R Z6564 u118 118),Z2682,Z2682⟩,⟨Z3536,(R Z7185 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7239 u82 82),(R u65 Z22 65)⟩,⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),Z4638,(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z1923,Z5606,Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6612,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3817,(R Z7451 u118 118),Z300⟩,⟨(R u24 Z1183 24),Z5087,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2146,Z5825,Z2146,Z2146⟩,⟨Z2971,(R (R Z6753 u68 68) u82 82),Z2971,Z2971⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4195,(R (R Z7687 u92 92) u118 118),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1468,Z5236,Z1468,Z1468⟩,⟨Z2342,(R Z5999 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z6870 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4354,(R (R Z7780 u104 104) u118 118),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),Z5395,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2533 113),Z6254,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R Z7112 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z7260 u82 82),(R u1 Z39 1)⟩,⟨Z1059,(R Z4672 u106 106),Z1059,Z1059⟩,⟨Z1999,(R Z5656 u106 106),Z1999,Z1999⟩,⟨(R u63 Z2815 63),(R Z6651 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3868,(R Z7612 u104 104),Z406⟩,⟨(R u24 (R u8 Z1199 8) 24),(R Z5131 u106 106),(R u24 (R u8 Z1199 8) 24),(R u24 (R u8 Z1199 8) 24)⟩,⟨Z2209,(R Z5845 u106 106),Z2209,Z2209⟩,⟨(R u90 Z3009 90),(R (R Z6786 u68 68) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z671,Z4244,(R Z7712 u104 104),Z671⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,⟨(R Z2369 u38 38),(R Z6036 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3197,Z6900,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4442 u106 106),Z7804,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1770 36),Z5437,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2569 113),Z6412,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z7138 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R Z7286 u82 82),(R u65 Z128 65)⟩,⟨Z1083,Z4708,Z1083,Z1083⟩,⟨(R u8 Z2040 8),Z5726,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2860,Z6691,Z2860,Z2860⟩⟩,⟨⟨Z459,Z3931,(R Z7646 u92 92),Z459⟩,⟨(R u90 Z1321 90),(R Z5175 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z6831 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z710,Z4282,Z7740,Z710⟩,⟨Z1529,Z5309,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z948,Z4492,(R Z7831 u104 104),Z948⟩,⟨(R u36 Z1823 36),Z5459,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2633 113),Z6539,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3759,(R Z7377 u104 104),(R u65 Z232 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5066 u106 106),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2122,Z5743,Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z6727 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4164 u106 106),(R (R Z7668 u92 92) u104 104),(R u15 Z531 15)⟩,⟨(R Z1388 u92 92),(R Z5201 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5939,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3108,(R (R Z6849 u68 68) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z734 15),Z4318,Z7759,(R u15 Z734 15)⟩,⟨Z1550,(R Z5345 u106 106),Z1550,Z1550⟩,⟨(R Z2504 u104 104),(R Z6195 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3255 127),(R Z7021 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z973,Z4542,Z973,Z973⟩,⟨(R u36 Z1839 36),Z5497,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2691,(R Z6574 u104 104),Z2691,Z2691⟩,⟨Z3555,(R (R Z7195 u82 82) u104 104),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,(R (R Z7220 u82 82) u104 104),(R u1 Z6 1)⟩,⟨Z978,Z4548,Z978,Z978⟩,⟨(R Z1892 u38 38),Z5504,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2698 u100 100),Z6584,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z247,Z3764,(R Z7382 u104 104),Z247⟩,⟨(R u24 Z1130 24),Z5073,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2134 u106 106),Z5749,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6737 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4176,(R Z7673 u92 92),(R u79 Z550 79)⟩,⟨Z1399,Z5207,Z1399,Z1399⟩,⟨Z2316,(R (R Z5963 u68 68) u82 82),Z2316,Z2316⟩,⟨(R Z3119 u92 92),(R (R Z6854 u68 68) u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z743 79),Z4326,Z7765,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5362,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z7043 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R (R Z7246 u82 82) u118 118),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R Z4650 u106 106),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5634 u106 106),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2764,(R Z6636 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R Z7469 u104 104),(R u79 Z341 79)⟩,⟨(R u24 (R u8 Z1188 8) 24),(R Z5095 u106 106),(R u24 (R u8 Z1188 8) 24),(R u24 (R u8 Z1188 8) 24)⟩,⟨Z2151,Z5831,Z2151,Z2151⟩,⟨(R Z2987 u26 26),(R (R Z6759 u68 68) u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4210,Z7693,(R u15 Z621 15)⟩,⟨Z1479,Z5247,Z1479,Z1479⟩,⟨Z2348,(R Z6007 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z6877 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4360,Z7791,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5405,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z6278,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),Z7118,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R (R Z7272 u82 82) u104 104),(R u1 Z44 1)⟩,⟨Z1071,Z4684,Z1071,Z1071⟩,⟨Z2022,Z5661,Z2022,Z2022⟩,⟨(R u127 Z2834 127),Z6663,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3878,(R Z7617 u104 104),(R u1 Z426 1)⟩,⟨Z1235,(R Z5141 u106 106),Z1235,Z1235⟩,⟨Z2217,(R Z5850 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z693,Z4252,(R Z7717 u104 104),Z693⟩,⟨Z1509,(R Z5294 u106 106),Z1509,Z1509⟩,⟨(R u102 Z2383 102),(R Z6075 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3209,(R (R Z6910 u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4460,(R Z7820 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5442,Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R Z6460 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,Z7146,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 (R u8 Z154 8) 36),Z3735,(R Z7291 u82 82),(R u36 (R u8 Z154 8) 36)⟩,⟨(R u24 Z1089 24),Z4718,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2083,(R Z5732 u106 106),Z2083,Z2083⟩,⟨(R u24 Z2874 24),Z6708,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3970,(R Z7651 u92 92),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5183,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u36 Z2247 36),Z5867,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3085,(R Z6836 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z717,Z4296,Z7747,Z717⟩,⟨Z1535,Z5315,Z1535,Z1535⟩,⟨Z2475,Z6148,Z2475,Z2475⟩,⟨(R u63 Z3239 63),(R Z6990 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z953,Z4504,(R Z7838 u118 118),Z953⟩,⟨(R u36 Z1828 36),(R Z5481 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2664 36),Z6547,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3496,(R Z7170 u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u1 Z12 1)⟩,⟨(R u24 Z983 24),(R Z4624 u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1899 102),Z5508,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2705 49),Z6591,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3773,Z7422,(R u102 Z282 102)⟩,⟨Z1167,Z5080,Z1167,Z1167⟩,⟨Z2139,(R Z5817 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2955 113),(R Z6742 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4188,(R Z7679 u92 92),(R u79 Z557 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5214,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2327,(R (R Z5983 u68 68) u92 92),Z2327,Z2327⟩,⟨(R Z3123 u92 92),(R (R Z6863 u68 68) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4341 u106 106),(R Z7769 u104 104),(R u79 Z747 79)⟩,⟨Z1606,Z5368,Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R Z6220 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z7048 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7251 u82 82),(R u65 Z31 65)⟩,⟨Z1046,(R Z4658 u106 106),Z1046,Z1046⟩,⟨(R (R u102 Z1975 102) u118 118),Z5638,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z2776 u38 38),(R Z6642 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z349 u72 72),Z3858,Z7485,(R Z349 u72 72)⟩,⟨(R u24 (R u8 Z1192 8) 24),Z5099,(R u24 (R u8 Z1192 8) 24),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2155,Z5836,Z2155,Z2155⟩,⟨(R Z2991 u26 26),(R (R Z6763 u68 68) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4228 u106 106),(R Z7698 u104 104),(R u79 Z648 79)⟩,⟨Z1490,Z5260,Z1490,Z1490⟩,⟨Z2354,(R Z6015 u68 68),Z2354,Z2354⟩,⟨Z3182,(R (R Z6881 u68 68) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4364,Z7795,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5413,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6290,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),Z7128,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u65 Z70 65)⟩,⟨Z1076,Z4694,Z1076,Z1076⟩,⟨(R Z2028 u104 104),Z5694,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6675,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R (R Z7636 u92 92) u104 104),(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),Z5145,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2224,Z5854,Z2224,Z2224⟩,⟨(R u127 Z3045 127),(R (R Z6824 u68 68) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z697,Z4264,(R Z7730 u118 118),Z697⟩,⟨Z1516,Z5299,Z1516,Z1516⟩,⟨(R u102 Z2394 102),(R Z6103 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3222,(R (R Z6915 u82 82) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z887,Z4470,(R Z7824 u104 104),Z887⟩,⟨(R Z1814 u100 100),Z5450,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2608 49),Z6496,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,(R Z7154 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3742,(R Z7334 u92 92),(R u1 Z201 1)⟩,⟨Z1093,Z4728,Z1093,Z1093⟩,⟨Z2096,(R Z5736 u106 106),Z2096,Z2096⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6720 u68 68),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4138,(R Z7656 u92 92),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1349,Z5191,Z1349,Z1349⟩,⟨Z2254,Z5895,Z2254,Z2254⟩,⟨Z3092,(R (R Z6841 u68 68) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z722,Z4302,(R Z7751 u104 104),Z722⟩,⟨Z1540,Z5321,Z1540,Z1540⟩,⟨Z2479,Z6156,Z2479,Z2479⟩,⟨(R u127 Z3248 127),(R Z7007 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z965,Z4522,(R Z7848 u118 118),Z965⟩,⟨(R u36 Z1832 36),(R Z5488 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2669,Z6559,Z2669,Z2669⟩,⟨Z3521,(R (R Z7181 u82 82) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R (R (R Z7236 u82 82) u92 92) u118 118),(R u65 Z19 65)⟩,⟨(R u24 Z987 24),Z4632,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1906 102),Z5602,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2719 49),(R Z6603 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3813,(R Z7442 u118 118),(R u102 Z292 102)⟩,⟨(R Z1179 u88 88),Z5084,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,(R Z5821 u106 106),Z2143,Z2143⟩,⟨Z2965,(R (R Z6748 u68 68) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4192,(R (R Z7683 u92 92) u118 118),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1452,Z5220,Z1452,Z1452⟩,⟨Z2338,(R Z5992 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R (R (R Z6867 u68 68) u104 104) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4348,(R Z7777 u104 104),(R u79 Z751 79)⟩,⟨Z1629,Z5372,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z7062,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R Z7256 u82 82),(R u1 Z36 1)⟩,⟨Z1053,(R Z4664 u106 106),Z1053,Z1053⟩,⟨Z1980,Z5648,Z1980,Z1980⟩,⟨Z2806,(R (R Z6647 u104 104) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3863,(R Z7590 u104 104),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u24 (R u8 Z1196 8) 24),(R Z5120 u106 106),(R u24 (R u8 Z1196 8) 24),(R u24 (R u8 Z1196 8) 24)⟩,⟨Z2159,(R Z5841 u106 106),Z2159,Z2159⟩,⟨Z3002,(R Z6776 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z659 79),Z4241,Z7704,(R u79 Z659 79)⟩,⟨Z1496,Z5264,Z1496,Z1496⟩,⟨Z2361,(R (R Z6023 u68 68) u118 118),Z2361,Z2361⟩,⟨Z3194,(R Z6889 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4428,(R Z7800 u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1757 102),Z5432,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2549 49),Z6336,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z7132,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R Z7282 u82 82),(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),Z4701,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 (R u8 Z2037 8) 36),Z5706,(R u36 (R u8 Z2037 8) 36),(R u36 (R u8 Z2037 8) 36)⟩,⟨(R u127 Z2852 127),(R Z6683 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R Z7642 u92 92),(R u65 Z450 65)⟩,⟨Z1273,Z5168,Z1273,Z1273⟩,⟨Z2237,Z5858,Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z705,Z4270,Z7737,Z705⟩,⟨(R Z1526 u26 26),Z5304,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u118 118),(R Z6964 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z922,(R Z4486 u106 106),(R (R Z7828 u104 104) u118 118),Z922⟩,⟨(R u36 Z1820 36),Z5456,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2623 113),Z6523,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,Z7158,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3749,Z7356,(R u65 Z225 65)⟩,⟨Z1110,Z5060,Z1110,Z1110⟩,⟨Z2108,Z5740,Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6724 u68 68) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z502 90),Z4148,(R (R Z7660 u92 92) u104 104),(R u90 Z502 90)⟩,⟨Z1367,Z5196,Z1367,Z1367⟩,⟨(R u76 Z2275 76),Z5931,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3099,(R Z6845 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z730 15),Z4308,Z7755,(R u15 Z730 15)⟩,⟨(R u90 Z1544 90),Z5326,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2501 u104 104),(R Z6170 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3252 127),(R Z7018 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z970,Z4536,(R Z7852 u118 118),Z970⟩,⟨(R u36 Z1836 36),(R Z5493 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2684,Z6567,Z2684,Z2684⟩,⟨Z3540,(R (R Z7186 u82 82) u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7241 u82 82) u104 104),(R u65 Z23 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4640,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z1955 102),Z5607,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2744 113),Z6616,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3823,Z7452,(R u15 (R u8 Z308 8) 15)⟩,⟨(R u24 Z1184 24),Z5089,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2147,Z5826,Z2147,Z2147⟩,⟨Z2976,(R (R Z6754 u68 68) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4196,Z7688,(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1469,(R Z5240 u106 106),Z1469,Z1469⟩,⟨Z2343,(R Z6000 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R Z6872 u68 68) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4356,(R Z7781 u104 104),(R u79 Z757 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5399 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z7113 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R Z7262 u82 82),(R u1 Z40 1)⟩,⟨Z1063,Z4676,Z1063,Z1063⟩,⟨Z2001,Z5657,Z2001,Z2001⟩,⟨(R u63 Z2820 63),Z6655,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R Z7613 u104 104),(R u1 Z408 1)⟩,⟨(R u24 Z1200 24),Z5134,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2210,(R Z5846 u106 106),Z2210,Z2210⟩,⟨(R Z3012 u106 106),(R (R Z6791 u68 68) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z688,Z4245,(R Z7713 u104 104),Z688⟩,⟨Z1502,Z5288,Z1502,Z1502⟩,⟨(R Z2370 u38 38),Z6038,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3198,(R Z6902 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4444 u106 106),Z7814,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1771 36),Z5438,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2570 113),Z6439,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,Z7139,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R Z7287 u82 82),(R u65 Z129 65)⟩,⟨Z1085,Z4710,Z1085,Z1085⟩,⟨(R u36 Z2047 36),Z5727,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u24 Z2863 24),(R Z6696 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z466,(R Z3946 u106 106),(R Z7647 u92 92),Z466⟩,⟨(R u90 Z1324 90),(R Z5176 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2242,Z5863,Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R (R Z6832 u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z711,(R Z4286 u106 106),(R Z7741 u104 104),Z711⟩,⟨(R u90 Z1531 90),Z5310,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6140,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6977 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z949,Z4494,(R (R Z7832 u104 104) u118 118),Z949⟩,⟨(R u36 Z1824 36),Z5460,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2634 113),(R Z6541 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,Z7163,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3760,(R Z7378 u104 104),(R u65 Z233 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5069,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2125,Z5744,Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R (R Z6729 u68 68) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4166,(R (R Z7669 u92 92) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1389 u92 92),Z5202,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,(R Z5955 u68 68),Z2295,Z2295⟩,⟨Z3109,(R Z6850 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z735 15),Z4320,Z7760,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5348,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u104 104),(R Z6196 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3257 127),(R Z7025 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z974,Z4544,Z974,Z974⟩,⟨(R u36 Z1843 36),Z5498,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2694 u100 100),(R Z6575 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3560,(R Z7198 u82 82),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32924 ok32924)
