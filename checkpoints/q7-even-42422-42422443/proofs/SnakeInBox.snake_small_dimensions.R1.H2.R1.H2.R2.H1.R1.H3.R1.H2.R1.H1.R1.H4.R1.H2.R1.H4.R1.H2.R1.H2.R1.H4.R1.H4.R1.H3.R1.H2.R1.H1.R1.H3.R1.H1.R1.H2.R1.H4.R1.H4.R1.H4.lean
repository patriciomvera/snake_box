import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s26288 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320159031342) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 963862685005971496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16644833492) (lf 108864469516336) (lf 16644833492) (lf 16644833492)) (node (lf 17249050869) (lf 801731996492890150) (lf 17249050869) (lf 17249050869))) (node (node (lf 1140957195) (lf 1116971880478343184) (lf 1140957195) (lf 1140957195)) (node (lf 466985) (lf 9298276001523035996206) (lf 466985) (lf 466985)) (node (lf 1827031) (lf 990899676537126980) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 1098976173398392882) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 954848888546885656) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 9298276022413756923988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 9002812823478508863496) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 9003056064037875679324) (lf 3195211) (lf 3195211))) (node (node (lf 1237135) (lf 8043537106642709839900) (lf 1237135) (lf 1237135)) (node (lf 102158438020455122562727954) (lf 127550328922124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105330) (lf 134148203708428) (lf 138555110105330) (lf 138555110105330)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 1080971125435793466) (lf 4630683653) (lf 4630683653)) (node (lf 7583703081) (lf 9150539916047970631720) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956933029675210) (lf 882810542271004722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 8117450189224807006246) (lf 2105567) (lf 2105567))) (node (node (lf 11745222791) (lf 7895963147455695224848) (lf 11745222791) (lf 11745222791)) (node (lf 11585104750433446281242) (lf 9150539925943575281722) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 843843) (lf 990902975072010314) (lf 843843) (lf 843843)) (node (lf 3473693) (lf 9002893914660080746552) (lf 3473693) (lf 3473693))) (node (node (lf 6107144219) (lf 1080956277062172696) (lf 6107144219) (lf 6107144219)) (node (lf 57729259970569) (lf 105012487651336) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 7748515291257270468616) (lf 16175194343) (lf 16175194343)) (lf 3490133)) (node (node (lf 794657) (lf 8264979100320919928860) (lf 794657) (lf 794657)) (node (lf 51132995624981) (lf 1004410478975811604) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 8560036929110215540756) (lf 16577650871) (lf 16577650871)) (lf 954870333050617872))) (node (node (node (lf 13355786375) (lf 1080977173353726030) (lf 13355786375) (lf 13355786375)) (node (lf 4094058517) (lf 9298275998224501112872) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057749) (lf 909832140437930040) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056893) (lf 909828284765110320) (lf 1056893) (lf 1056893))) (node (node (lf 5570207763) (lf 819734301850910736) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 1080980466318344264) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 990866690986311688) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 990900775847247932) (lf 3359023) (lf 3359023))) (node (node (lf 51131384569877) (lf 1008908577555300376) (lf 51131384569877) (lf 51131384569877)) (node (lf 6241738821) (lf 105013292728332) (lf 6241738821) (lf 6241738821)) (node (lf 1657395039200673840) (lf 81367081844748) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3473761)) (node (node (lf 100616656707719) (lf 9298113862040845713436) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470319253) (lf 122606687060006) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641238713) (lf 828743699323617300) (lf 136905641238713) (lf 136905641238713)) (lf 119859854393368))) (node (node (node (lf 92918464454791) (lf 1080983770423492698) (lf 92918464454791) (lf 92918464454791)) (node (lf 101717107859607) (lf 1116988373153153070) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890928797) (lf 111057050353724) (lf 123709890928797) (lf 123709890928797)) (node (lf 3195139) (lf 990900775847247920) (lf 3195139) (lf 3195139))) (node (node (lf 5704491029) (lf 7822347307946563190800) (lf 5704491029) (lf 5704491029)) (node (lf 680003) (lf 8265096221399022469198) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 7453232278088559411208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 8560280149878373056580) (lf 3506497) (lf 3506497))) (node (node (lf 270359) (lf 1135023662652096536) (lf 270359) (lf 270359)) (node (lf 16174932113) (lf 12818284556) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 111055640854540) (lf 16577880243) (lf 16577880243)) (lf 3506545)) (node (node (lf 57727112241161) (lf 8855220874082240544808) (lf 57727112241161) (lf 57727112241161)) (node (lf 16577650899) (lf 14965768234) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 7748515297854340235284) (lf 16846250203) (lf 16846250203)) (lf 878297596123529256)))) (node (node (node (node (lf 1597573) (lf 954870335600754742) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 1116985074618269736) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033349713947) (lf 115455096930352) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 891803990382477350) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1171471) (lf 6862891436130552741904) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 1116992771199664182) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 1044957722250641476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 9003056040948131495986) (lf 3522833) (lf 3522833))) (node (node (lf 14429905047) (lf 1080949679992307736) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 9150593986731289870426) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 7453313342881852227592) (lf 16040943819) (lf 16040943819)) (lf 3359055)) (node (node (lf 1826959) (lf 9297915703657241051164) (lf 1826959) (lf 1826959)) (node (lf 133605361361107) (lf 860278798225293332) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 1098986069003108364) (lf 2023543) (lf 2023543)) (lf 3408255))) (node (node (node (lf 1220741) (lf 116561319460936) (lf 1220741) (lf 1220741)) (node (lf 3959873587) (lf 8855401018067335692328) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 1004413779524010034) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 8560280133385698639910) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 9150341744470226436112) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 8855446063959214129210) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 1099000918181838922) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 9002902921859335503928) (lf 3440927) (lf 3440927))) (node (node (lf 12550643867) (lf 95662343831576) (lf 12550643867) (lf 12550643867)) (node (lf 6107553867) (lf 1004403881100640264) (lf 6107553867) (lf 6107553867)) (node (lf 16040943791) (lf 7453376393276635529224) (lf 16040943791) (lf 16040943791)) (lf 3539287)) (node (node (lf 123156108116112) (lf 954848888547246108) (lf 123156108116112) (lf 123156108116112)) (node (lf 64327672045637) (lf 990873288258060308) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 828743699055116308) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080971122617221136))) (node (node (node (lf 13355901063) (lf 963886881576763476) (lf 13355901063) (lf 13355901063)) (node (lf 7852236857) (lf 8264961095818015064110) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057693) (lf 990893079467360312) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 1098979471933243440) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013707411) (lf 9297978747454954586128) (lf 12013707411) (lf 12013707411)) (node (lf 8657543217) (lf 1008923970718318664) (lf 8657543217) (lf 8657543217)) (node (lf 15638257863) (lf 6789068426640514777096) (lf 15638257863) (lf 15638257863)) (node (lf 3506485) (lf 1044956066809086012) (lf 3506485) (lf 3506485))) (node (node (lf 85837127663781805736280076) (lf 123151745351704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 182525104832580) (lf 91265840758796) (lf 182525104832580) (lf 182525104832580)) (node (lf 1974505) (lf 891794094777597964) (lf 1974505) (lf 1974505)) (lf 3162467)) (node (node (lf 127005875298439) (lf 8855446047466539712540) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443416773) (lf 1004411579695415334) (lf 16443416773) (lf 16443416773)) (node (lf 16712016057) (lf 7748461254658811691028) (lf 16712016057) (lf 16712016057)) (lf 138551552344088))) (node (node (node (lf 92368171745412) (lf 1117015865977405536) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653869361651925142) (lf 7896161322331974303790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329564) (lf 120959097602108) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326211) (lf 990902974870536240) (lf 3326211) (lf 3326211))) (node (node (lf 85771907383428) (lf 9298113855443775946768) (lf 85771907383428) (lf 85771907383428)) (node (lf 1728707) (lf 8265123242996786741326) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 990866690986557448) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 8560199086184591867974) (lf 3195205) (lf 3195205))) (node (node (lf 221199) (lf 1135026961187029016) (lf 221199) (lf 221199)) (node (lf 16107815056) (lf 107758515421196) (lf 16107815056) (lf 16107815056)) (node (lf 9224480056519836713138) (lf 134148203610124) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481)) (node (node (lf 57728185999369) (lf 819747495990444072) (lf 57728185999369) (lf 57728185999369)) (node (lf 16577650839) (lf 127556167467050) (lf 16577650839) (lf 16577650839)) (node (lf 2072701) (lf 7453376399873705295892) (lf 2072701) (lf 2072701)) (lf 963877533915988008)))) (node (node (node (node (lf 1204363) (lf 1116999922186387510) (lf 1204363) (lf 1204363)) (node (lf 130854635823270) (lf 8043708250025619996712) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510733439179) (lf 127550328922160) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 801731997163995174) (lf 1007735) (lf 1007735))) (node (node (lf 5301723143) (lf 8855139796094808195088) (lf 5301723143) (lf 5301723143)) (node (lf 136901614297257) (lf 8855446061760190873654) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248821469) (lf 1004413780866187334) (lf 17248821469) (lf 17248821469)) (node (lf 3408153) (lf 990893079265771576) (lf 3408153) (lf 3408153))) (node (node (lf 31337759285257) (lf 819747494782369816) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575865442498) (lf 9298240000213807661152) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2072811) (lf 9002839845076273135624) (lf 2072811) (lf 2072811)) (lf 3490127)) (node (node (lf 2214830097) (lf 8264925057125391384604) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056162730178) (lf 122605479002132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 1098989367538040844) (lf 16712130803) (lf 16712130803)) (lf 113262784528419))) (node (node (node (lf 1006706695) (lf 123158389325896) (lf 1006706695) (lf 1006706695)) (node (lf 102266796662930) (lf 8855419032465845207080) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 105015708975160) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 1044936275599491114) (lf 2023615) (lf 2023615))) (node (node (lf 10035244966473436872716) (lf 783705504831881232) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8389107771) (lf 954876376337989704) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1044956066809110620) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 9002956965054864048184) (lf 3211559) (lf 3211559))) (node (node (lf 12550627467) (lf 1116988373152940056) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385788735498) (lf 882780300131205128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 8117477194329896861704) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139)) (node (node (lf 1384581) (lf 1080949679992668188) (lf 1384581) (lf 1384581)) (node (lf 12544308438262509879364) (lf 105014500868134) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710125199416) (lf 945837291111579668) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107213658325016))) (node (node (node (lf 40133852209157) (lf 1117009268907638868) (lf 40133852209157) (lf 40133852209157)) (node (lf 1387172460931514418) (lf 7822257252446690033710) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8389369885) (lf 1098979471933562936) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 127550328635440) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013756563) (lf 8855274904083629555728) (lf 12013756563) (lf 12013756563)) (node (lf 1441222253529727024) (lf 1117012562409111624) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16577781959) (lf 7748299118475156291592) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 7748524331441874059332) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682645) (lf 954876376337989656) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893198023) (lf 6375735308) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 91262686642188) (lf 7852679251) (lf 7852679251)) (lf 3178857)) (node (node (lf 1035927981128999046) (lf 9298239962830412316700) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510330671253) (lf 990883183862710310) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 882786895388966932) (lf 8389615675) (lf 8389615675)) (lf 927848736091652124))) (node (node (node (lf 1006739467) (lf 1135043458626453624) (lf 1006739467) (lf 1006739467)) (node (lf 466999) (lf 9150539919346505515054) (lf 466999) (lf 466999)) (node (lf 1135030266232471708) (lf 134153237332028) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3227913) (lf 1098993765584617520) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 8855446040869469945872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115941660810297348) (lf 9150548947436481200212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803303) (lf 891787497708060680) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162439) (lf 9003002008747719229510) (lf 3162439) (lf 3162439))) (node (node (lf 1319063) (lf 1117024657037197336) (lf 1319063) (lf 1319063)) (node (lf 50033618231379) (lf 111063492804620) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131093) (lf 891813885987192844) (lf 8121131093) (lf 8121131093)) (lf 3506553)) (node (node (lf 15637749927) (lf 7822257249148155150376) (lf 15637749927) (lf 15637749927)) (node (lf 16711868629) (lf 122607492284464) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227619388) (lf 7748542319452104507412) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 878301994572759086)))) (node (node (node (node (lf 1409359877) (lf 954870335869190202) (lf 1409359877) (lf 1409359877)) (node (lf 3288719377) (lf 7896161319033439420456) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855819) (lf 860288695843356722) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899614) (lf 8560118003799113007142) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 11745239183) (lf 6862945479326081286160) (lf 11745239183) (lf 11745239183)) (node (lf 136351858475176) (lf 1008908577555415098) (lf 136351858475176) (lf 136351858475176)) (node (lf 843877) (lf 1044943978019749958) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 7453367412465659838520) (lf 3522841) (lf 3522841))) (node (node (lf 10330428900450345598984) (lf 954855485616750616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466157489704943750) (lf 1004384089891045384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 990866690986704904) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 270361) (lf 819740898920677404) (lf 270361) (lf 270361)) (node (lf 8929206034056095482002) (lf 105013293056020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 747678905225494548) (lf 16577880279) (lf 16577880279)) (lf 878297594512916496))) (node (node (node (lf 4765048839) (lf 954876383787122766) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322962) (lf 9150593959243499175976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389369947) (lf 1004410481391730744) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 1098976173398310960) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805715081) (lf 8264925050528321617936) (lf 10805715081) (lf 10805715081)) (node (lf 499741) (lf 1117005965339246664) (lf 499741) (lf 499741)) (node (lf 7852564549) (lf 74770012012552) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 909834881834975292) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 954863182198259736) (lf 1286173) (lf 1286173)) (node (lf 981897982089117834) (lf 990866691188293640) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323209264) (lf 9002956938666584981512) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 8043735265026314502172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443416787) (lf 1004400584578973734) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 6789203541226405904404) (lf 16712130745) (lf 16712130745)) (lf 13086818328))) (node (node (node (lf 40134926082057) (lf 1080981571400237142) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512781245968695318) (lf 963865983540854830) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053766869) (lf 122608700391484) (lf 139103053766869) (lf 139103053766869)) (node (lf 17248952545) (lf 945863679390810160) (lf 17248952545) (lf 17248952545))) (node (node (lf 1677893651) (lf 1008885487811231760) (lf 1677893651) (lf 1677893651)) (node (lf 1597507) (lf 1117024657037197384) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 747672308155727880) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 8560199085085080240196) (lf 3375425) (lf 3375425))) (node (node (lf 120957017759898) (lf 981901273039798296) (lf 120957017759898) (lf 120957017759898)) (node (lf 13893165199) (lf 122607492284428) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 120952453414924) (lf 16846332147) (lf 16846332147)) (lf 3375473)) (node (node (lf 26940786663433) (lf 7600842277067709333544) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 1098969576328912934) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1044916484390223892) (lf 16980599003) (lf 16980599003)) (lf 1008913529384468508))) (node (node (node (lf 5033517067) (lf 79169669234704) (lf 5033517067) (lf 5033517067)) (node (lf 3825655849) (lf 9150593962542034059310) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 1004411581708681284) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 828760191998033970) (lf 3195149) (lf 3195149))) (node (node (lf 1677910023) (lf 756690501989793816) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 131957033582760) (lf 1098953083654111240) (lf 131957033582760) (lf 131957033582760)) (node (lf 3293511) (lf 9003002010946742485066) (lf 3293511) (lf 3293511))) (node (node (lf 1269911) (lf 756690504137375772) (lf 1269911) (lf 1269911)) (node (lf 63228026216531) (lf 122609640030220) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641320661) (lf 1098979471933243404) (lf 136905641320661) (lf 136905641320661)) (lf 3375485)) (node (node (lf 15637881001) (lf 9150422822457658785832) (lf 15637881001) (lf 15637881001)) (node (lf 15034138836) (lf 12818284592) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025498824769596) (lf 9002956945263654748180) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 963877534318641198))))) (node (node (node (node (node (lf 1106053) (lf 878304194132918326) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 981877083783888936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398278219) (lf 108858027065392) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 828753594659766310) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946263563) (lf 1134986279256260624) (lf 1946263563) (lf 1946263563)) (node (lf 466969) (lf 8855274924974350483510) (lf 466969) (lf 466969)) (node (lf 1827023) (lf 1004423676336767044) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 8117450195821876772914) (lf 3375377) (lf 3375377))) (node (node (lf 14429642899) (lf 963856087935844376) (lf 14429642899) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 8265123247394833252438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958123) (lf 828737102253850632) (lf 1958123) (lf 1958123)) (lf 3244363)) (node (node (lf 1564823) (lf 8264898035527627112476) (lf 1564823) (lf 1564823)) (node (lf 120410953392339) (lf 127558314950668) (lf 120410953392339) (lf 120410953392339)) (node (lf 136355885498580) (lf 945863679390810124) (lf 136355885498580) (lf 136355885498580)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 1116999922454822970) (lf 10000343173) (lf 10000343173)) (node (lf 7583703057) (lf 9298113868637915480104) (lf 7583703057) (lf 7583703057)) (node (lf 8191345281055680184474) (lf 1004410480989077554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 8560172046994641551398) (lf 2105535) (lf 2105535))) (node (node (lf 13892706439) (lf 8043537100045640073232) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109979) (lf 9298113878533520130106) (lf 138001260109979) (lf 138001260109979)) (node (lf 843811) (lf 1004423676739420234) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 7748524324844804292664) (lf 3490077) (lf 3490077))) (node (node (lf 6107389979) (lf 1116985074618007576) (lf 6107389979) (lf 6107389979)) (node (lf 1477237857281687620) (lf 860285394489851912) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16175194319) (lf 8117450172732132589576) (lf 16175194319) (lf 16175194319)) (lf 3359063)) (node (node (lf 10805813393) (lf 8855274910680699322396) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158341) (lf 1004411578487455764) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 9002758786880050085908) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963877532305375248))) (node (node (node (lf 11208351879) (lf 1117005965339246659) (lf 11208351879) (lf 11208351879)) (node (lf 7852236851) (lf 6863008546213539004462) (lf 7852236851) (lf 7852236851)) (node (lf 53332555767837) (lf 909828286174543928) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 945857082320945200) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570453523) (lf 7896026197850478526480) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 1117009263874179144) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1044909887320064008) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 1044943972181000252) (lf 3244337) (lf 3244337))) (node (node (lf 51131384569869) (lf 1080966172666970136) (lf 51131384569869) (lf 51131384569869)) (node (lf 5033730061) (lf 81370235961356) (lf 5033730061) (lf 5033730061)) (node (lf 16175194345) (lf 828743699054886924) (lf 16175194345) (lf 16175194345)) (lf 3490145)) (node (node (lf 127005875314855) (lf 8265105201110486532124) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832804037) (lf 882810541465698342) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 7231952420594004721684) (lf 16712114361) (lf 16712114361)) (lf 123158389325848))) (node (node (node (lf 92918464454789) (lf 1117012567442522202) (lf 92918464454789) (lf 92918464454789)) (node (lf 135801968418983) (lf 1135002771931070510) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 122609103093820) (lf 139103322218653) (lf 139103322218653)) (node (lf 3219847) (lf 1044943972181000240) (lf 3219847) (lf 3219847))) (node (node (lf 83418980732527781374738436) (lf 8265069165716397735952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1614019) (lf 9150539936938691559502) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 8117315064743311228936) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 9003002007648207601732) (lf 3522881) (lf 3522881))) (node (node (lf 270351) (lf 1008923970718318616) (lf 270351) (lf 270351)) (node (lf 16175079569) (lf 6375833612) (lf 16175079569) (lf 16175079569)) (node (lf 16846315731) (lf 115454224236556) (lf 16846315731) (lf 16846315731)) (lf 3539313)) (node (node (lf 31339370061833) (lf 9150368779262130241576) (lf 31339370061833) (lf 31339370061833)) (node (lf 14430134423) (lf 107764957872170) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 8117450179329202356244) (lf 16846250171) (lf 16846250171)) (lf 107213658587176)))) (node (node (node (node (lf 1138823) (lf 981891933365026870) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 1134999473396187176) (lf 26941189316623) (lf 26941189316623)) (node (lf 67626072694811) (lf 120959097602096) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056891) (lf 990883183661023270) (lf 1056891) (lf 1056891))) (node (node (lf 3154255887) (lf 702640711539064848) (lf 3154255887) (lf 3154255887)) (node (lf 3825541145) (lf 1135007169977581622) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 1098986074036666436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 882806686598266936) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 1116978477548142616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151111) (lf 9298167939321234718810) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 7748461248061741924360) (lf 16846250187) (lf 16846250187)) (lf 3408207)) (node (node (lf 8191210140627507527822) (lf 6862972507520915324956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410819158163) (lf 1004393986301149204) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 909835981346619404) (lf 8121147479) (lf 8121147479)) (lf 3506559))) (node (node (node (lf 13221666949) (lf 117653516124227) (lf 13221666949) (lf 13221666949)) (node (lf 63225878437907) (lf 9150548923247225389096) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 1004418177570586674) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 9003056034351061729318) (lf 2056383) (lf 2056383))) (node (node (lf 26939175837705) (lf 9297915697060171284496) (lf 26939175837705) (lf 26939175837705)) (node (lf 137451705688218) (lf 9298167921729048674362) (lf 137451705688218) (lf 137451705688218)) (node (lf 1892547) (lf 990907373118521426) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8117477220718175928376) (lf 3490079) (lf 3490079))) (node (node (lf 14698127515) (lf 954858784151683096) (lf 14698127515) (lf 14698127515)) (node (lf 7181295691) (lf 105012487749640) (lf 7181295691) (lf 7181295691)) (node (lf 16040911055) (lf 7748524298456525225992) (lf 16040911055) (lf 16040911055)) (lf 3359067)) (node (node (lf 319523) (lf 963856087936204828) (lf 319523) (lf 319523)) (node (lf 51132995510293) (lf 1004423673115541524) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 81367887380500) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999919636250640))) (node (node (node (lf 13356032135) (lf 981901280086278228) (lf 13356032135) (lf 13356032135)) (node (lf 7852204053) (lf 8855256906177794457646) (lf 7852204053) (lf 7852204053)) (node (lf 8389369941) (lf 1044940129259290680) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 107756703416368) (lf 1056881) (lf 1056881))) (node (node (lf 14161191059) (lf 837748700360425488) (lf 14161191059) (lf 14161191059)) (node (lf 3825606689) (lf 1080981565829988424) (lf 3825606689) (lf 3825606689)) (node (lf 15638257831) (lf 666607515668217864) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 1098999263142838332) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663780156267462668) (lf 131948912115736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1695823) (lf 122606686879756) (lf 1695823) (lf 1695823)) (node (lf 2105585) (lf 909808493555515404) (lf 2105585) (lf 2105585)) (lf 3195235)) (node (node (lf 819750800968704134) (lf 9150593952646429409308) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14295802005) (lf 1004413778718703654) (lf 14295802005) (lf 14295802005)) (node (lf 9445854497302812360888) (lf 8117396136133673811988) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 878297595318222876))) (node (node (node (lf 92368641532038) (lf 1135030264486920288) (lf 92368641532038) (lf 92368641532038)) (node (lf 9076653869361651826838) (lf 8043735274921919152174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9298167940976811344028) (lf 120952655151164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3482023) (lf 1044946171204288560) (lf 3482023) (lf 3482023))) (node (node (lf 954848892909928580) (lf 8855401004873196158992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 9150593980134220103758) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 828737101985349640) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260741) (lf 8117513257211776352326) (lf 3260741) (lf 3260741))) (node (node (lf 188431) (lf 1080987063388209176) (lf 188431) (lf 188431)) (node (lf 131956429406352) (lf 122608700391436) (lf 131956429406352) (lf 131956429406352)) (node (lf 2007157) (lf 1098976173398310924) (lf 2007157) (lf 2007157)) (lf 3408249)) (node (node (lf 10920940896786848227336) (lf 8855256902879259574312) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 135804116164807) (lf 134148203995178) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 8117459186528457113620) (lf 68727732084797) (lf 68727732084797)) (lf 1080971124227833896)))) (node (node (node (node (lf 1597587) (lf 1135014320695902262) (lf 1597587) (lf 1597587)) (node (lf 130854635823246) (lf 8855364989270316662824) (lf 130854635823246) (lf 130854635823246)) (node (lf 138003542139091) (lf 134153237332016) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 9002812839971183280166) (lf 1007727) (lf 1007727))) (node (node (lf 5301985295) (lf 9297861653864642740240) (lf 5301985295) (lf 5301985295)) (node (lf 12416630952) (lf 9298167919530025418806) (lf 12416630952) (lf 12416630952)) (node (lf 15101304993) (lf 1004418178912763974) (lf 15101304993) (lf 15101304993)) (node (lf 3424537) (lf 1044936275599523896) (lf 3424537) (lf 3424537))) (node (node (lf 84626873552489231146975240) (lf 837761893560287256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 963883583311200390) (lf 9298276029010826690656) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2072817) (lf 882780298319200264) (lf 2072817) (lf 2072817)) (lf 3539279)) (node (node (lf 270365) (lf 8855220867485170778140) (lf 270365) (lf 270365)) (node (lf 8043744303020015894674) (lf 1004400583371014164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 990907372917112844) (lf 16712130791) (lf 16712130791)) (lf 107212047581200))) (node (node (node (lf 1543577607) (lf 131954482479176) (lf 1543577607) (lf 1543577607)) (node (lf 133053390700723) (lf 9150566937645734903848) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241869909) (lf 122607895019576) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 120952453562410) (lf 1958111) (lf 1958111))) (node (node (lf 10035244966473436872712) (lf 7822203192758487072784) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4094124061) (lf 963883575726948424) (lf 4094124061) (lf 4094124061)) (node (lf 133056612319426) (lf 1098999263142862940) (lf 133056612319426) (lf 133056612319426)) (node (lf 3227943) (lf 8560280143281303289912) (lf 3227943) (lf 3227943))) (node (node (lf 14698111115) (lf 1135002771930857496) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 1004410478170505224) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 8560199052099731406856) (lf 1974385) (lf 1974385)) (lf 3539291)) (node (node (lf 1376388) (lf 1116978477548503068) (lf 1376388) (lf 1376388)) (node (lf 12544308438262509764628) (lf 122606686912550) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130805) (lf 990873288056373268) (lf 16712130805) (lf 16712130805)) (lf 107214061027352))) (node (node (node (lf 22541666230281) (lf 1135023667417153620) (lf 22541666230281) (lf 22541666230281)) (node (lf 1387172460931514388) (lf 8855274920576303972398) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 105181121531399715726983196) (lf 1099000916973879352) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050849) (lf 134148203708464) (lf 17249050849) (lf 17249050849))) (node (node (lf 14161240211) (lf 927820693310603280) (lf 14161240211) (lf 14161240211)) (node (lf 1441222253529727008) (lf 1080987063388209224) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16577781927) (lf 8117233999950018412552) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 8117459212916736180292) (lf 3359035) (lf 3359035))) (node (node (lf 87971467575444) (lf 1008919572671741976) (lf 87971467575444) (lf 87971467575444)) (node (lf 16040714443) (lf 14965669900) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 91263491948556) (lf 7852679219) (lf 7852679219)) (lf 3211625)) (node (node (lf 1035927981531652230) (lf 9298275991627431346204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134705007206549) (lf 1004423674323501094) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 891794094777925652) (lf 8255135803) (lf 8255135803)) (lf 954870333855924252))) (node (node (node (lf 2885787659) (lf 702640708586242064) (lf 2885787659) (lf 2885787659)) (node (lf 3825655849) (lf 9298113871936450363438) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 134155384815676) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1044956066809086000) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747780) (lf 9298167898639304491024) (lf 116558702747780) (lf 116558702747780)) (node (lf 14228693186) (lf 8265123246295321624660) (lf 14228693186) (lf 14228693186)) (node (lf 136904835915945) (lf 909801896485978120) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211591) (lf 9003056051943247773766) (lf 3211591) (lf 3211591))) (node (node (lf 1319055) (lf 1135039055815114776) (lf 1319055) (lf 1319055)) (node (lf 63227757764691) (lf 111057050353676) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389566549) (lf 909828284765110284) (lf 8389566549) (lf 8389566549)) (lf 3539321)) (node (node (lf 101716168335497) (lf 7896044225443127574568) (lf 101716168335497) (lf 101716168335497)) (node (lf 16711950551) (lf 105015708942384) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672658288700) (lf 8117477200926966628372) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 878304193596047406)))) (node (node (node (node (lf 4630585349) (lf 963877535123947578) (lf 4630585349) (lf 4630585349)) (node (lf 7583703087) (lf 8043735271623384268840) (lf 7583703087) (lf 7583703087)) (node (lf 120410684874907) (lf 1004403883919212594) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 990883183661121574) (lf 2105595) (lf 2105595))) (node (node (lf 13892722831) (lf 756683907067609104) (lf 13892722831) (lf 13892722831)) (node (lf 136351858475176) (lf 1116994970222919738) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 1098987168514957382) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 7748515317645549535288) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450345582600) (lf 963862685005709336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 57729259987013) (lf 860278797419986952) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 1044909887320457224) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 6509830169) (lf 7822239228152575868956) (lf 6509830169) (lf 6509830169)) (node (lf 1744981) (lf 122605479100436) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 747678906030800916) (lf 16577880247) (lf 16577880247)) (lf 819734300642795536))) (node (node (node (lf 9597689991) (lf 963883583041880142) (lf 9597689991) (lf 9597689991)) (node (lf 4094107699) (lf 9298167911833444024360) (lf 4094107699) (lf 4094107699)) (node (lf 6241869853) (lf 891817741928415288) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 101159096746032) (lf 8658067577) (lf 8658067577))) (node (node (lf 87970662170760) (lf 8855220860888101011472) (lf 87970662170760) (lf 87970662170760)) (node (lf 1024061) (lf 963886874261880904) (lf 1024061) (lf 1024061)) (node (lf 1892455) (lf 828737101985054728) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 990899676335603772) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069837) (lf 1008906378532012056) (lf 51129237069837) (lf 51129237069837)) (node (lf 1053955576127045770) (lf 1044940126038065160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662138928) (lf 8560280116893024223240) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3375457)) (node (node (lf 100617059377319) (lf 8265096193911231774748) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295916693) (lf 860288695038050342) (lf 14295916693) (lf 14295916693)) (node (lf 17249018101) (lf 801722101559345172) (lf 17249018101) (lf 17249018101)) (lf 113262784528408))) (node (node (node (lf 79791760605864921497911300) (lf 1117010368419266646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512781245968597014) (lf 981880382318772270) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510733455517) (lf 108864469516348) (lf 121510733455517) (lf 121510733455517)) (node (lf 1157563659344281824) (lf 990899676335603760) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1946361877) (lf 1080943082922901520) (lf 1946361877) (lf 1946361877)) (node (lf 565315) (lf 1135039055815114824) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 6789149491433807593480) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 8117513256112264724548) (lf 3408193) (lf 3408193))) (node (node (lf 120956816408724) (lf 1008922871206674456) (lf 120956816408724) (lf 120956816408724)) (node (lf 8781650092016033906830) (lf 105015708942348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 101158828245004) (lf 16443662547) (lf 16443662547)) (lf 3441009)) (node (node (lf 57727649128487) (lf 7822203205952626606120) (lf 57727649128487) (lf 57727649128487)) (node (lf 12618104422856248672278) (lf 1099000915765919782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 1098959680723976212) (lf 16980598971) (lf 16980598971)) (lf 1080971123422527516))) (node (node (node (lf 13624270987) (lf 954842291477086224) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 9298167915131978907694) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 909834883244310596) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301))) (node (node (lf 3691192343) (lf 783712100156669976) (lf 3691192343) (lf 3691192343)) (node (lf 47834058006599) (lf 9298167936022699835476) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093864) (lf 801715504489578504) (lf 136355080093864) (lf 136355080093864)) (node (lf 3342663) (lf 8560280157574954451026) (lf 3342663) (lf 3342663))) (node (node (lf 1269903) (lf 7600815248872875294748) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222141603906) (lf 120952655151116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576213) (lf 107756703416332) (lf 139104664576213) (lf 139104664576213)) (lf 3391869)) (node (node (lf 15637749897) (lf 9297996775047603634216) (lf 15637749897) (lf 15637749897)) (node (lf 136354475983060) (lf 107764957872176) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599029) (lf 8560280123490093989908) (lf 16980599029) (lf 16980599029)) (lf 1008913530592428078))))) (node (node (node (node (node (lf 1138821) (lf 107214598111286) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 1008898681950765096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278171) (lf 111057050353712) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249050845) (lf 91263492030502) (lf 17249050845) (lf 17249050845))) (node (node (lf 1946296333) (lf 6198808649475800924176) (lf 1946296333) (lf 1946296333)) (node (lf 991289) (lf 954863182198407222) (lf 991289) (lf 991289)) (node (lf 1843297) (lf 1044942878508122180) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 9002893911361545863218) (lf 3457297) (lf 3457297))) (node (node (lf 12282159239) (lf 981870486713761816) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 8855446079352376918102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056427) (lf 7231952413996934955016) (lf 2056427) (lf 2056427)) (lf 3342667)) (node (node (lf 1826967) (lf 8855193845887406506012) (lf 1826967) (lf 1826967)) (node (lf 133605092925651) (lf 134148203995148) (lf 133605092925651) (lf 133605092925651)) (node (lf 138554908754132) (lf 990899676335603724) (lf 138554908754132) (lf 138554908754132)) (lf 3359103))) (node (node (node (lf 1122437) (lf 1135014320964337722) (lf 1122437) (lf 1122437)) (node (lf 11216124826914795094032) (lf 8043744278822639026216) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956933029675162) (lf 891817741525762098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 9002893904764476096550) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 8264898028930557345808) (lf 13892968591) (lf 13892968591)) (node (lf 104466155454618) (lf 9150566947541339553850) (lf 104466155454618) (lf 104466155454618)) (node (lf 106994141370981130044981282) (lf 1044957722653294666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 8117459206319666413624) (lf 3522845) (lf 3522845))) (node (node (lf 10537361555) (lf 1134999473395925016) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687560) (lf 1004400582565707784) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194287) (lf 8560172030501967134728) (lf 16175194287) (lf 16175194287)) (lf 3424599)) (node (node (lf 15100813469) (lf 9297996768450533867548) (lf 15100813469) (lf 15100813469)) (node (lf 46734814781461) (lf 1004413777510744084) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 81367887331348) (lf 2039929) (lf 2039929)) (lf 981891930814890000))) (node (node (node (lf 13355835527) (lf 1117005970372755534) (lf 13355835527) (lf 13355835527)) (node (lf 7852154901) (lf 819750794525327406) (lf 7852154901) (lf 7852154901)) (node (lf 8389402717) (lf 945860937456959544) (lf 8389402717) (lf 8389402717)) (node (lf 8658034785) (lf 990893079265738800) (lf 8658034785) (lf 8658034785))) (node (node (lf 10134659219) (lf 8264961079325340647440) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 1135023662652096584) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 666607514862911496) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 990902974870536252) (lf 3391797) (lf 3391797))) (node (node (lf 85835946946058649289785356) (lf 1135009369000722456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6241738765) (lf 122605478772748) (lf 6241738765) (lf 6241738765)) (node (lf 1974511) (lf 81367887151116) (lf 1974511) (lf 1974511)) (lf 3514795)) (node (node (lf 127004935774343) (lf 8265123215508996046876) (lf 127004935774343) (lf 127004935774343)) (node (lf 16443482325) (lf 882796792805621798) (lf 16443482325) (lf 16443482325)) (node (lf 17249018089) (lf 7305739396888977145876) (lf 17249018089) (lf 17249018089)) (lf 131954482479128))) (node (node (node (lf 756683911430455428) (lf 1135026965952036954) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7010591510958326464662) (lf 7822347324439237607470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053717661) (lf 115455096930364) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 1098987168514752560) (lf 3285391) (lf 3285391))) (node (node (lf 117108525670547) (lf 8855391997673941401616) (lf 117108525670547) (lf 117108525670547)) (node (lf 1630403) (lf 8265105228598277226574) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 8560036922513145774088) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 9003056050843736145988) (lf 3547567) (lf 3547567))) (node (node (lf 778273) (lf 1080981565829988376) (lf 778273) (lf 778273)) (node (lf 16107962574) (lf 14965768204) (lf 16107962574) (lf 16107962574)) (node (lf 16846315699) (lf 120952453464076) (lf 16846315699) (lf 16846315699)) (lf 3277173)) (node (node (lf 57728186064937) (lf 9297942731852075089960) (lf 57728186064937) (lf 57728186064937)) (node (lf 16577650887) (lf 107758515421226) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 8560172037099036901396) (lf 16846119099) (lf 16846119099)) (lf 927848736896958504)))) (node (node (node (node (lf 1204359) (lf 1008913531129298998) (lf 1204359) (lf 1204359)) (node (lf 11142328842871013425166) (lf 7822347321140702724136) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 104576584825608357357961242) (lf 120952655151152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 1044926379994775590) (lf 1056887) (lf 1056887))) (node (node (lf 5301739535) (lf 7822122127965194256400) (lf 5301739535) (lf 5301739535)) (node (lf 8120639529) (lf 9150512902146787754038) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088922144) (lf 1098986069003329604) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326229) (lf 891813885987225656) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 1134992876326060056) (lf 13745439023113) (lf 13745439023113)) (node (lf 127007486173319) (lf 9298276025712291807322) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980517099) (lf 8117396129536604045320) (lf 16980517099) (lf 16980517099)) (lf 3440975)) (node (node (lf 1318945) (lf 783712101901647900) (lf 1318945) (lf 1318945)) (node (lf 120410953375891) (lf 105013292957716) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 990902974870536204) (lf 8121147447) (lf 8121147447)) (lf 3539327))) (node (node (node (lf 1613957) (lf 117660831105096) (lf 1613957) (lf 1613957)) (node (lf 133603213631667) (lf 9298122875837170237480) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321755) (lf 1044940128856637490) (lf 6510321755) (lf 6510321755)) (node (lf 2023663) (lf 101159096746026) (lf 2023663) (lf 2023663))) (node (node (lf 10035172900632860393480) (lf 6715398548333900709904) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 499771) (lf 9150666026733141884986) (lf 499771) (lf 499771)) (node (lf 1990891) (lf 1098993765584724050) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 9002920936257845018680) (lf 3522847) (lf 3522847))) (node (node (lf 12550627475) (lf 1008901980485435416) (lf 12550627475) (lf 12550627475)) (node (lf 5302214667) (lf 122604673794056) (lf 5302214667) (lf 5302214667)) (node (lf 16040911023) (lf 8117459179931387346952) (lf 16040911023) (lf 16040911023)) (lf 3391835)) (node (node (lf 352291) (lf 981870486714122268) (lf 352291) (lf 352291)) (node (lf 64327672045589) (lf 1044940126843371540) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 882786895388868628) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1135014318145765392))) (node (node (node (lf 7305658333200028598407) (lf 1008922877850550356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852236821) (lf 9297978763947629002798) (lf 7852236821) (lf 7852236821)) (node (lf 6241820701) (lf 1044936275599810616) (lf 6241820701) (lf 6241820701)) (node (lf 1056865) (lf 111055640952880) (lf 1056865) (lf 1056865))) (node (node (lf 12013723795) (lf 7822257235954015617040) (lf 12013723795) (lf 12013723795)) (node (lf 8657510449) (lf 1008926169741606984) (lf 8657510449) (lf 8657510449)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 1099005860212703292) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736230924) (lf 136347495497752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12322920488879339945998) (lf 6375686156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 1044916484389896204) (lf 1990771) (lf 1990771)) (lf 3309923)) (node (node (lf 1035927981531660455) (lf 9298167905236374257692) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16443416725) (lf 1004418176765280294) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 8560117993903508357140) (lf 2056315) (lf 2056315)) (lf 878301993364799516))) (node (node (node (lf 92368641532036) (lf 1117024662070427760) (lf 92368641532036) (lf 92368641532036)) (node (lf 9076653868811560468630) (lf 8265096203806836424750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 127556167467068) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178761) (lf 1098989367538040880) (lf 3178761) (lf 3178761))) (node (node (lf 116558702747794) (lf 9298122862643030704144) (lf 116558702747794) (lf 116558702747794)) (node (lf 5704851525) (lf 9150666037728258162766) (lf 5704851525) (lf 5704851525)) (node (lf 108807751456828358694338600) (lf 74770817613832) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 9002956972751445442630) (lf 3293509) (lf 3293509))) (node (node (lf 10551960966120767406094) (lf 1117015860944044056) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 16107962512) (lf 108858027065356) (lf 16107962512) (lf 16107962512)) (node (lf 68727597867093) (lf 101159096745996) (lf 68727597867093) (lf 68727597867093)) (lf 3424633)) (node (node (lf 12416524455) (lf 9150404808059149271080) (lf 12416524455) (lf 12416524455)) (node (lf 9076798001593970114710) (lf 134155384815658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 8560181044298291658772) (lf 68727329235005) (lf 68727329235005)) (lf 1116999921246863400)))) (node (node (node (node (lf 873778601320824964) (lf 107214866546746) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1071961176664227982) (lf 9150512894450206359592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139083) (lf 134148203995184) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 828753594928267302) (lf 1007711) (lf 1007711))) (node (node (lf 9731956875) (lf 6420223621556246741008) (lf 9731956875) (lf 9731956875)) (node (lf 136351858475176) (lf 9150666024534118629430) (lf 136351858475176) (lf 136351858475176)) (node (lf 2105569) (lf 990900776048754758) (lf 2105569) (lf 2105569)) (node (lf 3473689) (lf 1098979471933276216) (lf 3473689) (lf 3473689))) (node (node (lf 10330428900450345598996) (lf 92363808899096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035941177349128326) (lf 74773166129160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16913400042) (lf 891787497708158984) (lf 16913400042) (lf 16913400042)) (lf 3162451)) (node (node (lf 6509830173) (lf 9150368772665060474908) (lf 6509830173) (lf 6509830173)) (node (lf 8929188018558074372242) (lf 860288693830090772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 1044956066809085964) (lf 16712130775) (lf 16712130775)) (lf 878287698908119056))) (node (node (node (lf 2617319431) (lf 136352529055816) (lf 2617319431) (lf 2617319431)) (node (lf 133053122240658) (lf 9298140890235679752232) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725718605909) (lf 882810542673657912) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 990899676335603754) (lf 1958079) (lf 1958079))) (node (node (lf 10035244966473436856328) (lf 7895990169053459496976) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8389107771) (lf 981897974504865864) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 666607512983797768) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 9003002001051137835064) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 100060390408216) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 891817738707189768) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856913457) (lf 8117513223126915891208) (lf 62129856913457) (lf 62129856913457)) (lf 3244381)) (node (node (lf 1368103) (lf 1134992876326420508) (lf 1368103) (lf 1368103)) (node (lf 14832804051) (lf 105014500917286) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554745) (lf 1044916484390125588) (lf 136905775554745) (lf 136905775554745)) (lf 107214597963800))) (node (node (node (lf 40133852274697) (lf 981902379597906006) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 9297996778346138517550) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 107764957872188) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018097) (lf 891820483057057840) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161436819) (lf 954842291477479440) (lf 14161436819) (lf 14161436819)) (node (lf 1441222253529661472) (lf 1117015860944044104) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 9002902928456405270596) (lf 3440955) (lf 3440955))) (node (node (lf 990879889489084564) (lf 1080977167783411736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893197967) (lf 105015306240012) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 1044926379994693644) (lf 7718199347) (lf 7718199347)) (lf 3309929)) (node (node (lf 1384489) (lf 6715398561528040243240) (lf 1384489) (lf 1384489)) (node (lf 134704470204565) (lf 1044940128051331110) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 909808493555843092) (lf 16980599027) (lf 16980599027)) (lf 963877533110681628))) (node (node (node (lf 5033271307) (lf 756683904919994384) (lf 5033271307) (lf 5033271307)) (node (lf 3825655833) (lf 8855401021365870575662) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 891820491177246788) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1098999263142838320) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 9150666003643397701648) (lf 1237015) (lf 1237015)) (node (lf 13222035588) (lf 9150566961834990714964) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803241) (lf 990866690986606600) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227975) (lf 8117513259410799607882) (lf 3227975) (lf 3227975))) (node (node (lf 1564833) (lf 6420223628153316507676) (lf 1564833) (lf 1564833)) (node (lf 47834460741651) (lf 122609103093772) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676557187077582389332) (lf 990893079265738764) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3187075)) (node (node (lf 128104447402121) (lf 8264979106917989695528) (lf 128104447402121) (lf 128104447402121)) (node (lf 16711950549) (lf 101161445556272) (lf 16711950549) (lf 16711950549)) (node (lf 14020102025499227422780) (lf 9002920916466635718676) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 107214061240366)))) (node (node (node (node (lf 1409392645) (lf 981891933633462330) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688721) (lf 8265096200508301541416) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855771) (lf 105015306321970) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 1044926379994873894) (lf 2105591) (lf 2105591))) (node (node (lf 11745222795) (lf 7600815242275805528080) (lf 11745222795) (lf 11745222795)) (node (lf 16644513960) (lf 1135009369000837178) (lf 16644513960) (lf 16644513960)) (node (lf 876647) (lf 1099000917913403462) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 8117450199120411656248) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 981877083783626776) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 1004393985495842824) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 1098953083654209544) (lf 7449731119) (lf 7449731119)) (lf 3391829)) (node (node (lf 270353) (lf 8855256896282189807644) (lf 270353) (lf 270353)) (node (lf 51132995625029) (lf 882810540257738772) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 7231871355800711905300) (lf 16577781975) (lf 16577781975)) (lf 107212047974416))) (node (node (node (lf 10134560903) (lf 981897981551394894) (lf 10134560903) (lf 10134560903)) (node (lf 3825623061) (lf 9150666016837537234984) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605853) (lf 891813887665029176) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 882806686598234160) (lf 8658067569) (lf 8658067569))) (node (node (lf 1204243) (lf 9150368766067990708240) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 981901273039798344) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 74770817318920) (lf 7986815079) (lf 7986815079)) (node (lf 3309867) (lf 1044942872669356092) (lf 3309867) (lf 3309867))) (node (node (lf 33537050976269) (lf 1080963973643681816) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053962173196812426) (lf 1098953083654496264) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200722992) (lf 9003001974662858768392) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3408225)) (node (node (lf 96218610196615) (lf 8855392004271011168284) (lf 96218610196615) (lf 96218610196615)) (node (lf 134705007206611) (lf 1004403883113906214) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 7231925398996240449556) (lf 141303956283577) (lf 141303956283577)) (lf 116561319460888))) (node (node (node (lf 79791760605869319544422404) (lf 1135024766928781398) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957927) (lf 1008901980485648430) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 108858027065404) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 1044942872669356080) (lf 3162371) (lf 3162371))) (node (node (lf 46731190542357) (lf 1116971880478736400) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 1135043453861691464) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 747672308961034248) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440961) (lf 8560235113882099269700) (lf 3440961) (lf 3440961))) (node (node (lf 120957017759892) (lf 1080980466318344216) (lf 120957017759892) (lf 120957017759892)) (node (lf 16175079631) (lf 101161445556236) (lf 16175079631) (lf 16175079631)) (node (lf 16443662515) (lf 4026925068) (lf 16443662515) (lf 16443662515)) (lf 3457393)) (node (node (lf 31338833174537) (lf 7895990182247599030312) (lf 31338833174537) (lf 31338833174537)) (node (lf 12618104422856248573974) (lf 105015708942378) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 7305793440084505690132) (lf 16846315739) (lf 16846315739)) (lf 1116999920441557020))) (node (node (node (lf 13624369291) (lf 1008885487810838544) (lf 13624369291) (lf 13624369291)) (node (lf 8120639543) (lf 9150666020136072118318) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 1004413780731969604) (lf 1843423) (lf 1843423)) (node (lf 3260685) (lf 882803388063383602) (lf 3260685) (lf 3260685))) (node (node (lf 5838675991) (lf 819740897712504856) (lf 5838675991) (lf 5838675991)) (node (lf 56630687948871) (lf 9150666041026793046100) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355549880488) (lf 7305712368694143107080) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424585) (lf 9003002015344788996178) (lf 3424585) (lf 3424585))) (node (node (lf 1564827) (lf 7822176177757792567324) (lf 1564827) (lf 1564827)) (node (lf 102157552558725185994768402) (lf 122610311200780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 120952453562380) (lf 139104933028053) (lf 139104933028053)) (lf 3416479)) (node (node (lf 128105521160329) (lf 927833887450136616) (lf 128105521160329) (lf 128105521160329)) (node (lf 16644751572) (lf 107758515421232) (lf 16644751572) (lf 16644751572)) (node (lf 139105067245789) (lf 9003001981259928535060) (lf 139105067245789) (lf 139105067245789)) (lf 1080971124630487086))))) (node (node (node (node (node (lf 1204357) (lf 927848737836482614) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1080956277062434856) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 115461539381296) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549853) (lf 882796790993518630) (lf 16980549853) (lf 16980549853))) (node (node (lf 9887580933094851559428) (lf 6420169578360718196752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825541145) (lf 1008906378532159542) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922204) (lf 1044942872669577284) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490065) (lf 8560181060790966075442) (lf 3490065) (lf 3490065))) (node (node (lf 14429642887) (lf 1008892084880637976) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768159698950) (lf 9298167937122211463254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925323) (lf 7305739390291907379208) (lf 1925323) (lf 1925323)) (lf 3391821)) (node (node (lf 1564815) (lf 9150341751067296202780) (lf 1564815) (lf 1564815)) (node (lf 118211795902611) (lf 134155384815628) (lf 118211795902611) (lf 118211795902611)) (node (lf 138555110105300) (lf 1044942872669356044) (lf 138555110105300) (lf 138555110105300)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 113262784528456) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 8265105207707556298792) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1004411580500721714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 9002956955159259398182) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 8855193839290336739344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 137451705688242) (lf 9298140900131284402234) (lf 137451705688242) (lf 137451705688242)) (node (lf 1925351) (lf 1098989367538212938) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8560181064089500958776) (lf 3359007) (lf 3359007))) (node (node (lf 10537361547) (lf 819750793317302296) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 860288693024784392) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 9002893888271801679880) (lf 16040943823) (lf 16040943823)) (lf 3490135)) (node (node (lf 15100813457) (lf 927827290380369948) (lf 15100813457) (lf 15100813457)) (node (lf 64327135158293) (lf 945837291984273428) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 1098959680723828756) (lf 66528306077753) (lf 66528306077753)) (lf 1008913528579162128))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 4094107669) (lf 7822239238048180518958) (lf 4094107669) (lf 4094107669)) (node (lf 6510321693) (lf 945857083193573432) (lf 6510321693) (lf 6510321693)) (node (lf 1056889) (lf 1044936275599491120) (lf 1056889) (lf 1056889))) (node (node (lf 10403094675) (lf 8855256889685120040976) (lf 10403094675) (lf 10403094675)) (node (lf 4094107697) (lf 981902372551442504) (lf 4094107697) (lf 4094107697)) (node (lf 16577798375) (lf 6567707497755597504520) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 1098989367538040892) (lf 3424565) (lf 3424565))) (node (node (lf 85837127663781805736280084) (lf 116553870278680) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6241689613) (lf 105014500835340) (lf 6241689613) (lf 6241689613)) (node (lf 17248952553) (lf 882786895388639244) (lf 17248952553) (lf 17248952553)) (lf 3539297)) (node (node (lf 127005875364007) (lf 9298140883638609985564) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832803989) (lf 1004410480183771174) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 7453313349478921994260) (lf 17249018041) (lf 17249018041)) (lf 136352529055768))) (node (node (node (lf 79174032212100) (lf 1080987068958376032) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 9150512897748741242926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520916) (lf 122609640030268) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293443) (lf 945866977925742640) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 9150539902853831098384) (lf 117108525670533) (lf 117108525670533)) (node (lf 1663171) (lf 9150548944137946316878) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 9002758780282980319240) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178821) (lf 8117477228414757322822) (lf 3178821) (lf 3178821))) (node (node (lf 221207) (lf 1008926169741606936) (lf 221207) (lf 221207)) (node (lf 15034073232) (lf 107764957872140) (lf 15034073232) (lf 15034073232)) (node (lf 16309182643) (lf 127550328537100) (lf 16309182643) (lf 16309182643)) (lf 3252619)) (node (node (lf 57727649128457) (lf 6863008542915004121128) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430036119) (lf 122608834625578) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 9002893894868871446548) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 954870334661230632)))) (node (node (node (node (lf 1597575) (lf 1080971125167358006) (lf 1597575) (lf 1597575)) (node (lf 104465350049934) (lf 7896134297435675148328) (lf 104465350049934) (lf 104465350049934)) (node (lf 104576584825608357357895706) (lf 127556167467056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 1098969576328527910) (lf 1056879) (lf 1056879))) (node (node (lf 5301723147) (lf 8264843985735028801552) (lf 5301723147) (lf 5301723147)) (node (lf 8120639513) (lf 8265123229802647207990) (lf 8120639513) (lf 8120639513)) (node (lf 1843421) (lf 1099000917779185732) (lf 1843421) (lf 1843421)) (node (lf 3375385) (lf 909828284765143096) (lf 3375385) (lf 3375385))) (node (node (lf 18143619751945) (lf 783718697226534936) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023044231) (lf 9150666047623862812768) (lf 127008023044231) (lf 127008023044231)) (node (lf 1974507) (lf 8560117987306438590472) (lf 1974507) (lf 1974507)) (lf 3457359)) (node (node (lf 2214830105) (lf 7822203199355556839452) (lf 2214830105) (lf 2214830105)) (node (lf 133605092909203) (lf 81370236190740) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 1044946171204288524) (lf 7986667575) (lf 7986667575)) (lf 13086818339))) (node (node (node (lf 1105927) (lf 119859854393416) (lf 1105927) (lf 1105927)) (node (lf 133602945163411) (lf 8265123222106065813544) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 1099000916571226162) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023647) (lf 882806686598234154) (lf 2023647) (lf 2023647))) (node (node (lf 10035244958226898321416) (lf 6862972500923845558288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4094124061) (lf 9298239979323086733370) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 1099000918718709842) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 8117513249515194957880) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 1080959575597105176) (lf 14698111123) (lf 14698111123)) (node (lf 6107521035) (lf 882810539452432392) (lf 6107521035) (lf 6107521035)) (node (lf 16040714415) (lf 9002902895471056437256) (lf 16040714415) (lf 16040714415)) (lf 3440987)) (node (node (lf 417827) (lf 1008892084880998428) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 1099000914557960212) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 909808493555744788) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107212852920344))) (node (node (node (lf 1122313) (lf 1080980471888609364) (lf 1122313) (lf 1122313)) (node (lf 1387141674337452052) (lf 837765193034842158) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 68725718556701) (lf 1098983324787834936) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 120952453562416) (lf 17249050873) (lf 17249050873))) (node (node (lf 14161207443) (lf 8264979093723850162192) (lf 14161207443) (lf 14161207443)) (node (lf 1441184869865881632) (lf 1080983764853276744) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16040911015) (lf 7305577260705321746440) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 7453376426261984362564) (lf 3506487) (lf 3506487))) (node (node (lf 121506572230805) (lf 138546787188760) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322920488879339913230) (lf 12818186252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 1098959680723648524) (lf 8255348851) (lf 8255348851)) (lf 3342691)) (node (node (lf 1035923583082487942) (lf 9150666010240467468316) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134705007206597) (lf 990896932522786854) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 9002839851673342902292) (lf 8389615707) (lf 8389615707)) (lf 107212853280796))) (node (node (node (lf 1138699) (lf 1135039060579942512) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 8855392014166615818286) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 127550328922172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3211529) (lf 990907372917112880) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 8855419019271705673744) (lf 116558232961156) (lf 116558232961156)) (node (lf 6778691653) (lf 8265105231896812109908) (lf 6778691653) (lf 6778691653)) (node (lf 108807751488355205353373736) (lf 882780298319101960) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342661) (lf 8560280150977884684358) (lf 3342661) (lf 3342661))) (node (node (lf 1319067) (lf 1135030259721961496) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 122608834625548) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 882806686598234124) (lf 8389599349) (lf 8389599349)) (lf 3449251)) (node (node (lf 11342766217) (lf 837761894499958824) (lf 11342766217) (lf 11342766217)) (node (lf 15101255893) (lf 105015306240048) (lf 15101255893) (lf 15101255893)) (node (lf 14020102025499227619420) (lf 9002902902068126203924) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1135014319756378152)))) (node (node (node (node (lf 872488965) (lf 927848738104918074) (lf 872488965) (lf 872488965)) (node (lf 3288719401) (lf 9298086847040151207976) (lf 3288719401) (lf 3288719401)) (node (lf 121510733373595) (lf 134155384815664) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 7231952430489609371686) (lf 974959) (lf 974959))) (node (node (lf 9731956871) (lf 6715371526736136437776) (lf 9731956871) (lf 9731956871)) (node (lf 16644513974) (lf 954865381221662778) (lf 16644513974) (lf 16644513974)) (node (lf 1843361) (lf 1004423676470984774) (lf 1843361) (lf 1843361)) (node (lf 3490073) (lf 7305793459875714990136) (lf 3490073) (lf 3490073))) (node (node (lf 10330428896601853558792) (lf 927833887449874456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1035945575395639430) (lf 122604673400840) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 909801896486076424) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 2214797329) (lf 9297942725255005323292) (lf 2214797329) (lf 2214797329)) (node (lf 8929206032956583854226) (lf 1004403881905946644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 1098999263142838284) (lf 16712130743) (lf 16712130743)) (lf 878294295977984016))) (node (node (node (lf 4764803079) (lf 138551552344136) (lf 4764803079) (lf 4764803079)) (node (lf 133053390676114) (lf 8855446054063609479208) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398294557) (lf 882806688410271800) (lf 51133398294557) (lf 51133398294557)) (node (lf 1827007) (lf 97860561813552) (lf 1827007) (lf 1827007))) (node (node (lf 9731956873) (lf 8043564121643404345360) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860061) (lf 1008919572671742024) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 747672307484426248) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 891820483057057852) (lf 3424553) (lf 3424553))) (node (node (lf 8043618171440365453450) (lf 927841584031383576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173398212802) (lf 1004411577682149384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723048) (lf 8560235080896750436360) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149)) (node (node (lf 88859811084653856798556166) (lf 7822347314543632957468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916741) (lf 860285396503117862) (lf 14295916741) (lf 14295916741)) (node (lf 16712130793) (lf 1098959680723877908) (lf 16712130793) (lf 16712130793)) (lf 107214866432024))) (node (node (node (lf 40134926016521) (lf 1008923977362178134) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772796967) (lf 954858784151896110) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 107758515421244) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 909834881834975280) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 963849490866438160) (lf 1220629) (lf 1220629)) (node (lf 1441222253261226016) (lf 1135030259721961544) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 9076870068535266164902) (lf 9002677715489687502856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8117477227315245695044) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 1117005965339246616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16040714439) (lf 97862910623756) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 4026875916) (lf 16577896691) (lf 16577896691)) (lf 3285391)) (node (node (lf 31339370061863) (lf 783718698971414568) (lf 31339370061863) (lf 31339370061863)) (node (lf 9003002017000365523092) (lf 1098983323579875366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 990873288056471572) (lf 16980599019) (lf 16980599019)) (lf 981891931620196380))) (node (node (node (lf 2885804043) (lf 783705503086870544) (lf 2885804043) (lf 2885804043)) (node (lf 8120639543) (lf 8855446057362144362542) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 891820484734795844) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 1099005860212703280) (lf 3178765) (lf 3178765))) (node (node (lf 1677910035) (lf 9298239956233342550032) (lf 1677910035) (lf 1677910035)) (node (lf 116561454579844) (lf 9298140914424935563348) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880550) (lf 1044909887320358920) (lf 136355549880550) (lf 136355549880550)) (node (lf 3260743) (lf 8560280153176907939914) (lf 3260743) (lf 3260743))) (node (node (lf 1826977) (lf 6715371533333206204444) (lf 1826977) (lf 1826977)) (node (lf 50033483997203) (lf 115455096930316) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028083) (lf 1044936275599491084) (lf 139104933028083) (lf 139104933028083)) (lf 3219847)) (node (node (lf 12416524425) (lf 8855274917277769089064) (lf 12416524425) (lf 12416524425)) (node (lf 136354475983060) (lf 122607894986800) (lf 136354475983060) (lf 136354475983060)) (node (lf 14020088513050675216444) (lf 8117513229723985657876) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 954870335063883822)))) (node (node (node (node (lf 4630618117) (lf 1008913531397734458) (lf 4630618117) (lf 4630618117)) (node (lf 3288670225) (lf 8855392010868080934952) (lf 3288670225) (lf 3288670225)) (node (lf 138003407790235) (lf 122607492366386) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 7748515307749944885286) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 7822176171160722800656) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 9298086856935755857978) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 945866978798223434) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 8560172056890246201400) (lf 3440925) (lf 3440925))) (node (node (lf 3959660571) (lf 1008898681950502936) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 105012487602184) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 7453367386077380771848) (lf 16175194347) (lf 16175194347)) (lf 3424597)) (node (node (lf 6509830161) (lf 837755297430192156) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045651) (lf 882786897200971796) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 7748380189865518874644) (lf 16577781943) (lf 16577781943)) (lf 927848735286345744))) (node (node (node (lf 11208302727) (lf 1008919579315667022) (lf 11208302727) (lf 11208302727)) (node (lf 7852204083) (lf 9298239969427482083368) (lf 7852204083) (lf 7852204083)) (node (lf 6510321749) (lf 1004411580903374904) (lf 6510321749) (lf 6510321749)) (node (lf 8658067553) (lf 891813885987192880) (lf 8658067553) (lf 8658067553))) (node (node (lf 3422724115) (lf 9297942718657935556624) (lf 3422724115) (lf 3422724115)) (node (lf 8389107741) (lf 1008922871206674504) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 909801896485683208) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 1098986069003108412) (lf 3326251) (lf 3326251))) (node (node (lf 51129237020685) (lf 1116992771199516696) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 1099000913752653832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209264) (lf 9003056017858387312648) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3440993)) (node (node (lf 127005338443943) (lf 9150539909450900865052) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510330785941) (lf 105014501015590) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114409) (lf 8560090972305744085012) (lf 16712114409) (lf 16712114409)) (lf 117660831105048))) (node (node (node (lf 79791760605869320014209028) (lf 1008926176385433690) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 135802102669491) (lf 1080959575597318190) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218709) (lf 122608834625596) (lf 139103322218709) (lf 139103322218709)) (node (lf 3187075) (lf 1098986069003108400) (lf 3187075) (lf 3187075))) (node (node (lf 5704458261) (lf 1134986279256653840) (lf 5704458261) (lf 5704458261)) (node (lf 614467) (lf 8043735292514105196622) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 7231871349203642138632) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 9002956971651933814852) (lf 3473729) (lf 3473729))) (node (node (lf 270363) (lf 1117009263874179096) (lf 270363) (lf 270363)) (node (lf 15101190289) (lf 122607894986764) (lf 15101190289) (lf 15101190289)) (node (lf 16577880275) (lf 107756703318028) (lf 16577880275) (lf 16577880275)) (lf 3482023)) (node (node (lf 57728185999399) (lf 8264925063722461151272) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430134471) (lf 12818284586) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 7453367392674450538516) (lf 16846315707) (lf 16846315707)) (lf 1135014318951071772))) (node (node (node (lf 111061010333835) (lf 1080943082922508304) (lf 111061010333835) (lf 111061010333835)) (node (lf 66524279136281) (lf 9298239972726016966702) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 1044932977064640562) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 85766739034136) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821735768226848834) (lf 9298239993616737894484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 8560090965708674318344) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 9003056058540317540434) (lf 3457353) (lf 3457353))) (node (node (lf 1826971) (lf 7895963154052764991516) (lf 1826971) (lf 1826971)) (node (lf 102158438002440724053245970) (lf 127556167467020) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 127550328635404) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3441021)) (node (node (lf 1044936279962468488) (lf 954855485617012776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16644833494) (lf 122608700391472) (lf 16644833494) (lf 16644833494)) (node (lf 16980599005) (lf 9003056024455457079316) (lf 16980599005) (lf 16980599005)) (lf 1116999921649516590))))))
set_option maxRecDepth 524288 in
private def p26288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1439046a38e8a1a8a388c7450e211b5e3a287308d0f1d1434346978e8a1a5a000c6d700011a0636b86808ceb1b5c33a46678e72199a33fc7390cfd1d763af875c8e1f1d7c38746ff8ebe1bfa38fc76f0e3d1b1e3b786c68e4b1dbc39246fd8ede1bf23abc77d0ef51cb63be872c8e3b1df438e47078efa1c1a362c77d0d891d263c387488e571e1c39547238f0e1c8a384c7870e111b4e3c386d28d971e1c365474f8eae1d9239bc7570e6d1cd63b387348e071d9c38146c38ece1b0a33dc7670cf51ab63ba86ac8cbb1dd432e47158eea1c5230cc78d0c311d363c486188e971e2c30c47498f0a1862252c74b09491ab63a484a48d571d3c25246a98e9a12920b6c6ab02d91a76356816c8cd31aa40b640018cd20002333c6670001198633080008cbb1974000448b832a11d4245873d0efa1a7408f81470ef617442f9873b0f0e1b4c12282a0881b11dc20643db88f20f6a1eec47907b90d3e23d834e87030b841c04fdb88ea1222243c475090d3f0e23f8fc29fb306847de4faf85823eba17bc2e305ed03b623f80ec80cb07bc0324f9985823e627d2c2e91f493d463268f509efb14047be4f618ace3d82079c2c501e53cbe1608f2e9e3f117478f4f2d80563cb2108c2c504210d6e241835a884311fc21042f385c60bca19fc2e7067d0ce61738338866f0b9c19b42678586099a135c2c304d509b6161826c87230ba41c84fd785820a9a152c2c105490e66174839887270ba41c9431785ca0c5a1f6c48107d90996161826484d30b0c134431585ca0c52188c2e506210c4e172831286770b9c19d433d85ce0cf21cbc2e9072d10a623f8428884b11fc212442388fe108a213c47f084d3c461738f1086330b9418c4f9f85d23e7a7a0c2c31e810f5601583d49fab04547e9c73f0d271dbc3494fd1819603c27e7c02105e13f3625485808d6f1dbc35b46cf8d9e1c9e3a287268d9b1dbc3664fcb8252054a7e4c1cb1c4b000c0d94d9d9b3a38927e3c3c700d93f1626984cb0b953f0e09980ec8633012c26a83189f83028404e801485e30b6c1784fbf8956003c0e74fbd88ea19342444e1f9b66393c09e8d649b3f176422e8608872b0ba41ca4d9d9b3a367c1d78e1e9b3b0e9c1d18d9c9f770b1404c80f29f73064c157811f028d3ede1d38eda9dbb0ebc1d38edc9f6b06543a381470d4b1b943524fb383423e9a7d8c1230ba60dc42064faf8bb60a9a246c47509190bde01382f69f5b132c27d451f8a42147c2594fab8e7e1db63b7876c9c4f0a34147827d122133067138cc10282050c65a4cc199a604f46604e27999632f409f8d1893db37f477183a51df90e562b38394927f27b449f4e259b46389c1d28e249f532ebc65783a5191d39c672f8db7074a39c21cac0d507293e9e23a864d09123d4c16a42a985820aa2032c025007e019235fc6d70d7d27b6145827b13d924fe49f827912453e9606583969f47002400780649f43120423e83fa9f3f11fc24083909f3b134c26786389f370ba406583949f33176c1544f9785d20e527cac4bf006e13b402e8f938eaa19ce39c86729f23008c0344f8f89960732155c2c105553e3616085db05553e2e09481589f1318ec2b785f2842b0b1410a4f87896e13b2100c1ad00e608027c2c2110a5314b429484b2840b06b403982049f070c8425b82f09f03298410c88dc9eff00a40744d5583ce07646aa4e079c0e078472e4f7d835a01e410246ed8e721bb27bdc02d03653de62e1829c8d1b1b5c3464f779a6a34f41d18d229eeb129c25485e69e37135478d4f7381c2051a7b8c4cb1eb13dbe28d866a9edb19041694f6b88ea19242454f699eb2193c31c4f6785ca120c2408318840701e41014f65805206ca7b1c4b30aee14527b0c0d5073119be33786e89ebf0054790822f04d11b063c386c09ebb1cf47adc77d0d391bc637887089eb3175c2ea84b29eaf142c19b85dd09653d560b480b09ea71b843a1c7450e853d460d082d69e9f174c09182a09e9b0b042f1851f0c713d2e23f82c10bca18e27a4c57d0c111dde2b380d5046905762ab84b30b26160a0adc15b02de0572337c7770cdd3d1e2ed86389e8b1c8c3c3868e9e87197c3734f418b4204241344f3f8a8e150c31c4f3d8aca179411b46a7832a05b424486a70f0e1cea79dc0fd0b1604642d78f398d2e1d143b84f37879a01b2079c525042903b62ec842480db03cc00380ec80d701b4001806a9e6b13dc799c5b70b8a18e2798c71b01d13cbe2f182a68e37031c062818a8d5f1c6c3574213858a084a37cc4830a5e0d6a35ac6b50e721be2378c7870eb1197e32f86f08ea71bc438dc7750ea10f5617183d48d731dd435c46658cca1c6a331c6630ea51bce33186f28d631ddc35843d587aa0bda107c2c5041d3cb61e58f2b85c60bda794c7750d5d0bd617182f49e4f13042764f2581960eec07846858ebe1a12791c103020e0052790c1050202005278fc5d90256109278ec08b043202ca78dc04b03a119ae3a0866b0eba14f278cc0c904693c5e030806300293c561428271050624fa789c55d04693aae0b8817902b13a6674c8e9d06863aaa74cc345068e3a62788c12702560cf2787c17302f60562786c25d052d3c1e78387fd04321ea2785c21b044622ba784c283050a1f1a783c21b04461e62782c043008e062a45ec21b044622f2781c1a105a5) (q (ReplayFast.packedGroup 6 0x437e86f82c3058a07b47e450dfa1be312c5eb8c2d047631b286fc2c3058a12dc25a8fc917ab07b461a8c5504762f5285ac1ef216943762538514a1b712b428a50d981fa425c86bcf390229435601b805ca1a702ac02d50d1895a160233bc0ab0cba19dc04350cf8ab6433606583c11f2d432e001800d01dd08e616082c3058a072c0e6800d047142ee01b811100b92f5e16082c3058a08cc11884a9001a074a5eac2c10586322c33c8c20979f123c1b64bc380060bd25dfc1ed1ec92eee253833a847312a411c4bb7805a0bd25dac2c3058a2ec626a804b03a50f4601583d11e550b7625f82dc97130f3c1794b478ab615fa58dc2c1058603542b38238893b141c28a4205976a081485d8b47002e12745df4205840a2e2416082c3177e09341208bd7176e19e62ae8232840b08145eb82c3058241a45db8243177d081610290bb17622efc5da8b4700e62f0c5e783d30c0e126c09c80870156127658d81f7058e2eea24dc48f08e1081616182c120d22edc33b86790d72198c5df8bb1168e0a7c102849b093a13fc5a390bb03aa2f0c5e783d30c0e161c28a85a50a6613d42748bd4a19300440774bc3868e0f545e150c78b860a5a862c6070b0d430e2ad90c18c0e161285fc31b097e3e1a013c02705e942f62ad8fa4a17742e45db82c321762f5c11f8293177542ee85c8bb705863d945c4823d1776170c14a50b985820b0c11890b7800e06ca85ac2c3058a00fc0e550b385763db236cc2b101fe163c114827104b23db436586d8a16312a418a838f871e0fb2816c565205942be2478366829302140c88148869b024c1a650ad8b1603f41ee50ab826a17942124f5f8c7e3d7a854c095012e0052853cff705ad42962cf826ca14719340cf848c87b703f42c583da8dab1b3436a4e639cc60c7472e4783856e1e0a850c73f0e821db43ae909f8b5e185c29b509d891a096c3688746a11b09fc846425b84fe03ec2c6825aa137137c520509982120fb2486c42f1219425e2c585aaa11b03ec84640cf81a6033c0c5509587060ffa4e3c445088e10b44e35093888a111c486509187c60f5a847c445088e10fc4e0508d8c8a40660cd9018a117066415d864121130a0c1695087858204a40c5508582520aaa81dc0552075418607f9060a10704a47cc50818aba160a81cc74920713d560c886870d463d5283fc6690d26044a83ec035037141ee1b490638a5e418a83ccfb106d141de0c0826ca0eb015408c507381b6063c0a34789832a1e224e5c44508a2272a838c6251e7a09a2837c02300cd41b608082648e1f1c3c3a0506b824a03940aa4f4f84523d3a834c0c904613d7e7ed8f5f0be5419e046808b14cd3e0e31f8f82a0cb0ba41738422a0c7029410a50618b1e096209dc685027602b282fc00d01d141762b980e11bf9407680e870c9fc33f840594783823e17443c18148a0b71a4c334448b8892122a82cc1bb0422083c316818104d53ec60528fb0a05f0b0481750578d261b7416b50558256115c0ac5053819203ba828c4ad0b05413e392873ea09b1cb439e504b85aa41260a490478d461b82822c6270425410e391873b091941060f7820ea07f04940938f16a07b04940938014a07703ec08c470b8e5a1c2a81cc7590a7940de0948f8ca06b12347e9811a8beb174415885f49acb0f340774d6181960eec0774d5f9aca357c1a08d60a067166431c503186520d3628e834ca05f177c154902d8ac218e2813c129204d395e8168347068a395a816ce5b068639a2815c5e305553dbe3248f6f091940a6109817b1f191a26045851b0d11409e10990258c4e0aaa811c1a10c9a1232810c7570db53d5e7ab86da8dff1bfc3a0501f837609ac0c080f2a03b1c941ee501b833e015480cc48d1fa60462804c26b1e2905a60b49008a02f174c194840ea00b14643259004a02b0b4c7f28118a0273c84135501181260d3a807c5e5085140362c780ff07b9402e10c808b20130b547fb80b0a00f146c10d90059ff63fb429e469b8e561a6a3c1c5f50d4a1e0a801c63f088a3e0a7aacf550291400626581ce9fff04ac2134ffd89aa0c5a7f3c5cf081d183e7f3853c8a8303740a3453b8a82183c29d4ffb83263fe27d3c195088e3e9a7fcc64b05a93fde34386e09feb068432682d51fe71b843a1848c9fe302641094fef8a320bec1a74fed8dc61d8a7f5c65d0dcd3fa601281b29fcf3f8c2464fe58d2e1b827f1c7430ec13f8638486829fbf02647eec52504253ec629782129f2b19943754f858b9e10327c1cfdb0bea3d7e3ab873c9eaf1d5c2fa4f49800e3e5a78ec6e11c4f1d0c7ec493f8b9e17d2355c6bf0d551e3601d803d03151d2e33386a882db05b43a54689816214f434487628f17023405947898c7e11247ed4787874636b23c2c52504211df606a8567046d1dee001800d01e11dd63ab85f88edf0b0c7af46a788ea1a9a3b3c2c51f091d9618f8f9489131914244475f88ee3ec23a2c01b1f050a9e16282a68e73389c49f42038a02080a398c2e71ead1b963278f4886630b7c19842ff833a3c7216ec2dd05fd0c1616e8304837306ac0dc41b7835606da1bfc2e106fd0c0616e830086070b74181430785ba0c1a1bdc2e106f50df6170837c881f11dc207434d88f60d3234ec6e50d391b8e37286e28da31b9436846998dca1a62344c6e50d1105b63a2816c8e43) (ReplayFast.packedGroup 6 0x2d2a88fc6750df52d2e23e8481079a0fda1e8d11f17562d145a583d116d51d9625b801b0ec944961419123822a44867f282d2a23f2eac5a28b7d223e0d047968b6aa23f43bc5ba4b0d885a2c325f3c3bd1f3d2ece5f38319176544761048224a23700440784baba1de2eaa888c0c901d12eae5d59111078e442a273c4e70dd1445e260803503c206da338c3210ce13c760d0864d1e3a0b5a644c3cf19112d4e240848316a544465d58ba502ee05fc0a9911106862e82888c47d08fe0f0c2344baba2222eaa5c5c4810906130425f8b8b06322e8a888d1110796442a888d111068e445a88cc4810906130425f8bcb0632324288bc34518f944562408483098212fc63ccbc7063231e2889c48109062f6c18c8c9ca223328c88583cb0686320a015c02b1e5543de2408483098212fc5e98319192d2eae5d5834517492eb62018bac89cf198c2734ca583ee3fa2644c47d02ee05fc23f83d521ed0c0e01c84c306052e0e8878c8921de32941a18b82a21f11f42418c4198820d9a886c39b221711f424083f8a213066c3228fdb1f573eac2d746698e4a19a27b3c0411ecd441e2e18fa0a20b120424190e8a2070f0c17950ff895a0e6287dcaff043629ca048c55d046d023e04780910cb943e63b685aea1eb40842f850eb890211fc879504b890211fc24183110626129c005833e9fc709b414b496988fa12041ff4905920a3f8c4b3844912d13f8e218843d12dd31060c48177004e02ea5e1cfe30a7d0b4632582d096f340842f94b5397860c4a5a5cb8321d612dc5b28b5316f22d1401090f905e21b9c3748f290cc6412c2d28241048e2d645af829d052e3c340fb82551696310458b4b79a1fe2de423e817702fe11fc03681590c0e119a5bcd0ff21ea2de45c18b5321d612dc23e8481170e43ec1d182f10dd2198c82591018b4a0fea87ac48108fe43d287fcb6502ee05fc1e383cd02b22e1c1218b5921fb03247bf50fb830a1884317801b162e3fa40fb81ef16be172c80450f987360ebc1d28b8716f23e7e2ad8f9ea1ef054c23450f581960e4a5a9c1d516a6079c7f48b16a1e70ba47b04b7189d62dc402d50f188fa12042d283fe96df2dbc18c8b4aa1df11fc24190ed8a0e0cda875c48109060c8418d8b1716de43a60208312a09712dc2408483217e2dbc18c8b4b098213b4190831300822c5a0b4c451010a064431e82bd044605a48254e578bca04d41554d5f9cae357a6d7cd411b5e0d0c6d650e7888a16ac7d58fda9ffb012c7fe490d9f5616aa482c905121a241a7a3c6511e8d439601c81b6a1c7152428a50e18bb2108286fc5070675434e2478364a19b097c11a50b5880231d432a86389f1f119c09584709efb119c2388c99825610a263ac4010b2a0fe2627c4bf063e00dc1814c4584ba0742620c4c120f930b61af83148cc31ac43304c2587b20fe2600c25d04692f5e2d090988d87002c19d46b382620a92112c1b7044a1b0c3594bbf968216aa5dac7690b5d2eb6061855507012dc610e81b696ab170c2c14b418dc61dca59ac403070119e616082c30cf12c9e16082c320d12c8e18d8c009113016c7c984ea8f3712fc27542058ab63e5a037c20505860b1403781f11f1d1ae613d828f151119ee2df8f148cdf19bc1784673878e03ba11cc01b05e219bc02d422b891e15241b640818a9213da037cbb7040a2ed416182c5216a437c11c8081177e07540f68c35164e30ec5eb82db0cf612fc01b8c19035e222432f830507b201bc27f84a7095a1ab40e985530aaa00346278c4507723e5a037cbb518762c9c01b865f060a0f640d78c3500360b6c16182c50f36313c115806f001619740e980c30952311486680bf172908ae61d865f06060d2c35c81af0ce60cec5ee86ad188201e47be822b0cb91e6e5da8c3b164e00dc32f8305035e30d400d82db0aa61e6c5ca86ad0ce60f640d78b27176a30ec01b8c3500360b6c16182c500de002c00881d3095219740618c4507763e5a444c01b0cda22223cdc553035e0b6c05f83af05e21b9c32f86ad0cba01bc339cc3b17ba0c0c280834b06763102040c2c3058a02047e4467183d2006c37786e90cea198c02e827f1f0d020685a8bd701022c8c11d8b2a81032f5c5da8081184a08ec62d408197ae075485a8239166a2eb486f818702ea0b0c3388bef01762d5404080ab04e21e6a338cb3521be42d411c81d5175a06bc040c01b176a19ec33982f1010219c2339c4bf05861ba433186728ce30b0c1cd8671006e12fc00d82db05860b1485f87650ea2044432f8b41060603bc1a580bd0022003432e81d3065a129c19d8b70810312fc5da867b05860204339c6711f0d020601b801b05b61d443aa86730dda435402d82f1022202ac040839b171a197405e80ee966b08e485a8bb518ea2cbc01b831f03d22efc59a8bfb0eaa19cc5b38bd5802e434a5dfc2c3058a3f225d6c2c3058a000c0d881ca966b2ed463a90b5165e0c7c25f81ed186a075486f84ed0b4e2f52444cc3b17e62d6c01b90d28cf70c6c1908b348ce3169478a4239a1be32145f481ad176a326485a8b3b063a00dc00d82db030e05d46368b7f181e02ec03980ab0472016c33686710cea197433d86ef017a021c1788139027a0e6c5d6802901e108e65bf90b5167602ac63682c102ea05f40ea81e30472312c6168bbf053e2eb40a9813d1111))) (q (q (ReplayFast.packedGroup 6 0x1d3e0919016891311d42444473820a11ca1c0c5a107010e3e2cc838e8e8b069482a471585b61d12101c1ad04051bae3268f028d5b035c1e843c1878242f2346c47f1e3d1a2e046819d1eda3fdc056466f88220cf2334c71b01e115d601180ee8aab1314263863884b3163412c45539fb61c3c1a744ef8256109226ec4ab09ed12fe0248312897b05e40b881548947003408190b08943140c259449f899a0c5224cc045031511ce0e0826a88d70ea41d78dfa886f07dc035441783f63fa2204d02d046d1016241809b03150f260cc8114876f0b9426a8f5887030ee484c437f88623f6a1bcc7bf09650c660c9819d033221ca182c371086e37da14cc52709650a1e0468519069d09ce03e8417067905de3229096821f3f6411087470dc63d42086c6450336410c1ed40e386363f3a06cc55d0b0101c606c84d907a20434071807100be0174599831f021e30e41238c58821f0f440f68b6b01ae05dc0bf8c5902a604f44bc410d81c601c4086805d1666079c5ff410d83aa3dea071c0e3021a07a403884d9021e0f42086c0e300e213641e8810d021f01741238b2c821b006c02f831b096e443433790ba81c704342e180e303aa0a72086c0e300e2017459481e717ed038e02f831b096e01c426c810d16be0f4402e81ed221a008458b82f10dce1bbc374865f0cea198c071410d80be0c6c01884b71756007488682f10dd2198c87884ec81c700c427684eb0c86169406b856b08fa05dc0bf803721aa0c1408790971f421dc41e2874302aa123406d8982817f425c047c7230ed101de0f681b280e313641e8810d017e2f6c03b854d00e216942c14071a21e2f1c25b910d00be0c6c03b80bf17b6043426c807105e21ba4331808f179a120423f90bf01c62bc41bc8af481c7061431785c3177a09ac1398a8480ef443402f910f178e0c6c26c8071096e0bc4373871500ee023c5e68381021a1bbc346847d08fe0a1c071813908760a642358bd2850f02fc5ed810d221a017c8878bc70636136403884b705e21ba43318fa10b4a170c85f828717790a66886805f221e2f1c18d84d900e212dc17886e70e2a01dc0478bcd070202fc5ed843b0c0e2f4a05fc10d221a017c8878bc70636136403884b705e21bac3a7808f179a11f42408551017e17a48808574817f443c5e3810d08fa11fc23380bf17a504360868bd3078a2f6c1268bc0821b443c5e380bf868243bc5e5408f890211fc1748f61177202fc1dc808e817f120423f82e91ec22ee47cf808f848a2f6a03bc48108fe030405f8bcd21e62ee2038c02107a1017e02f84b7021a00b4795805f096a444c25b837e80bf01c458e84d907a2017c03b8111187e2d4c8944077a216017c1db8c9307860b8c14c911300ee0e6c0388b1d09b20f4400c8f7b011e07b41258c3e811f023c5e48bd30812412c3458bcb0e2a2cd214cc05f01b30f24885405f80be120c2408319021a43bc5b783431795017e26c83d100be444c12680d880bf2f2408682db22160e6c0388b1d0e8a1ba433186ef0d1a1b9c26c83d1003200c41dc8c93078a101464b8409022230fc0f681b3000a11cc14c825d00bd11ce38a847f090606bc2aa8bad0d5a324427f833e8813023c071814101b110160388b1d064200c42d285c31f0e07a461f437f87920436240848318f1023e06080bf011e324c2b3805e81b312042418c5e80e34414038408f890211fc05e80c10732324a03bc48108fe15442a98c931ec2017a018c4bb098212fc0188b1d1ece130425f8031163a01c65e4805d83de3fa2019c2ad128500c626c83d1097e130402e9113166e4454190801b097a126424f847d08e611fc1d7824505e21b9c37786eb0e2a1a3433a874f00be43ac649803101820dfc07183810272048401984dd0aea17a421e846d21ed00c626084bf00ba444c122805f21d6324c59b91150642006c24c83af05e21b9c38a849f01b20e0408784bf09822cdc88a805d22260ebc06c8031021a11cc25e849f0642006c24c82f10dce1c54122805f21d6324c1bf83dd0e521a7420490ef2231017e2408483184d00c6190801b09320bc437384bf0982128425180310cba01c45b7405d811e12fc2608b37222a0c8400d84bd0932127c25084a3090211cc2418b4b171601741cd83c507720bc487b8c930dce030438a837f0702101402f810f021a0f74394869d0062197403b8bb280bf130425f805d0772324c1e290f7093e0e6c0478b4b1716030459b91150642006c24c82f10dce1c541c0840506fe1bbc33a868d0b8612f423e847301c610c401984dd12d90176883808e8067017c02e8191006600c433483dc811f13641e884bf098230fc8959113166e4454190801b0932127c088808f07360f141dc82f121ee324c37386ef01821c5434683810876038a047c111097e1304895911303d22cdc88a83210036126425084a308fa11fc2418f9f1f42324c2d283a501820bc44ad895112b21b9c37786e9011e1a3433a866301c601742778121086200cc32486a6966f12fc2608b37187e44ac889912d87920bca895c4d904960f4259bc4bb166e12fc2609129979207b47bd49698b8625a262fcc5f06322f02613cc2706322ee2649c48109062f3418c8c92966f12042418310963b12042418b3706322c7261fc481090630fc18c8bbc96df12042418b6ea24f3ca43364b4b8b86) (ReplayFast.packedGroup 6 0x1dba4d2c2ad05720aec4d251bd855a2aac15f89a0a37703f489151b9852e07b4136519fa33e2b4a8dbc6470c962b624c6c9b1043626328dacac10436295a823cacb043629620a6c2b9230a411c0a651b394c2086c56c49c9891e3b824cac9950436273a4c8c991139146c661f87d89323086c4c84aa58242047c5524b5f85762d7a0a2c19305724614823814493a70ae415d89d2a093064c15c9049230946be2588234a35b0ae4156898aa3530ae415689a2a2f712ac8bd4997932e46a28d5c6270c3e434c304499784360ae415d8996a3530ae415d89d0a32f18d431386330c3e465a8d3c509067546967718f0106363bc28d1c4df1a763bbe777831d1dc1468604d836494f32c3c10d8a78a33f086c52e519d85721f3a8cdc045062946662ad84209927324c39451979f3a074a8cac4c5099e07fa8c9c5711bb5464631d84451fb5463e2228c26a31b036c0c7863b0ade439a86bc58b01fa435c2d74f5d84fe2ef22d8c5b107d9110e2218f5ca31710ac1eb470f85f61c3c24651898a0614c28c3c4c509f11c3e3879010a30b064c15c82d2a3071b8c15786eaa2b711048ad5181895212b42984f898332191c859844b05762efc36d86110eae3e223a6c0db05721d32396c47b0e9e174c396474d831e1d341694f7383320ae489182d302ce1b843518f72a2a303740cc82bd089e3db43a6c6dd0dc21a4c351874ca1cf03ec2c69150869b051c0a2834506991d2e15d90e685fb00dc17e874aa2f318fc06d9178977f0a3c845856f177d45fe15c8c96a2fb123c886517b895e14c27e9cfd31fb545e62248f5d831e3f6c39f873d0d263d6c3a6cf5d02291cb6396874ca2ef0c545eb5175891e372a8b9c4c509ed0a662958298a2a7065c8a951718c7615b42d5516b821245ac5eb516f8506448a79ccf3907912ed65da9126a2470664891516d81be15c48a8516b8ace09b28b4c271221544c626f9130a247036c15c9122821b03f40869097074e32425dac58b0e462ed22d8c385080116b62d8860d0b59459e2c585ae9dd334a477483211d9d459615885d10ada17ca486c6450ae210fc4864add95ba15c4562470b8e9e1c2c3df5163885205e41f6516181be25f22c7c19b01f63f5207fc09301fe163a8afc0fd1f5544fe2b7857314e1448631d91210b611c863b68757227d0ece22582ed01be15cc2fb83b30e421e0280ec44b0ae617e264bc28f192d163e17d858f20391c7622582ed01be15cc38e8114a2bb0ed421450e78ade439a8adc2bb184d456615d8c3ea2af1d5c2f7490d921a121a873c63b088a066c7af861121cd44fe2b7913e8e3b0ecc38e8690a2ab19340cc84451fb61d1c371908a9fff11747ff515380aa44d2890d1210bf1454686b85aaa29f148c1b3514d8c8a12328a5c011001a029a7eacfd51f791e260cb80db010a1e228a4c10904d91e2615f8788a28f036c06f89bc9f6b3ed47ed51458336065c45251438c8a28f28a0d11f00b544fe2f886110b552ef626f8bbc976714dc5d985b0a03b40741a7513d88660ca476b513b8c1a31e289cc0fb21ed44de0d18404a26b03f48938f459e8a0462899c449057a309a898c27d179144be176844d1b09449e07e9126a25703ec12c512989be068487c509d8c8a4272893c2fb0b160f72890c7570ed542760cd909ca233192424651158c92121a889c2fb1bb92ee63218bb8a21b0bb422680dd1bc5442e15c8c3ea20f09bc61f510589be43e2880c03717ee1e6a87cc6490e82123282dd05b022943de3269018a1e3066406d82b92242045a3bac7750db5439679c8118a1ab19347d55095a12a100285ec2291b7542ee2618306a16304d40968396a133046479c85aaa0bb1d44794903aa0ab0424135504b8d26045a821c00d00cd40ee26190e49ecf064c15e8f6c82c30a7474f415f9ece02ea0a5c72d0db5046e0a5815f0299045e08d8161022d3d760b381468f1311243c48f5d0299254631f8950a06b34fc025852f093d40c620083ff076a0fb280bc12d1e2d405607d8faaa017191c7d55007a00e0a2413b893ca00f2a5413a897099b7401c68781db19b5401e0f381d91c313f3e13889ea9f57066480a4f9f922a036c4bc4d3f8096073a357c4c1222e1abc2754d2f9a5e34fc18d8d269f2701241f383168d9b066c2c680fb0c8a123439f86930d9a1db412c8115048a16aa7c3cde508d637fa129c0df0ae2094a7b3c1a706c93d8631d856f0b553d1e3228f1f83361232781c0fb20312d4e0028b528dff1bfc2464e2b85a643e436e4c9783322ffa649c6e305a52f360d08bcc99233f542464c7985f60f7262fc11502ce051261fc1a117fd30e60c080ba984f3f647a986ea97ff19347f986ea97ef3e4c02d4bd3819e0e625e6cfab09192f2e1e28400979316342d74bc79c56076469f4bbd8c8616345dcc5370b5e2ece3b6875a975b026410747418e822eae3ae85369717172427e4b71850a0a0c4b84b6f947a0a3c4904b5f8ade0a1474a4b538016019a0b7c16f02f602ea5a5c01b064200d488b912700b52cde0d18152966b010418a4b33834602ea377c0350dce1bbc3748f290cea198c5b84b298a52084a58ec19b20691a2610e86888edf12c43b74b17832e40ea57ac64b200d2bc60ce900a92b3113c82e4951856a122a250c4c509410dfe0ca837e81c712dc071494385823d1a3dfc0932061)) (q (ReplayFast.packedGroup 6 0x51245ac22304a51506227854084a700cc43b88bd0c8e22041298891116a3dcc47248b5806622f443b8647110246ec475917f07de23c2129c0331c6221dc44088bd0c8e2a5410d8fd30dba1b1c45a83ef04a622ca80bc6071bad3dce2268f729fa730fc4784e318572221a716c0851ad9291622f8608915b291445647218dba1c8436d4e198f4e08643fd414d81b6053270acf5b0db6422a6c7c4510876113457b48c381fa230a688c56f0c76067414290b31682425a552ca7f0c760a245528bbf07de162c4aa41458512191c0a24bcd84462f3262fc7691ec129fe10c8a7e979b08645374bb391ca086c4594b1183421232587c55d078a160a582c4df12d52bb6111821917fe0ab45294aad97fe0ab478588d095531d2c45f4145844608640a28992948b088c5224aa5844608645378f8914fd2a568c288878436221a06ac0d5072d2a46688831d1d412206141828511012a0e8cd83ec918f00e485d48ad915a231a540c56f0ae223a253ec647179929d62a19172949708643d94a4984321fd2522c219149522b610d88ac86170c2c02649cb831e036c62f48bf917e086c47b479b84461e6a4b9c6a3023525960c98964828b036c8918167028922d645d8887116a192c8dd496b92d6236a4aac95511d723ac45a48f192e623c24aac21912a925ce111897292ab088c53a48f192aa23c2475c21b11d525ce10c8a7692d7086c45848bd92d622f410c8a7c92d722f447a487792d6088c10d887692d721fc10c892e92cb0ae47154955843622e2481ca5d043223623cdc21914bd1b360ac83c702a51b16313862d22c517ae18d879a84a309f43da40338a8a00ca112c27b102100ce12880610a2e140c3628225034600cc366849f230245ec81f89cb120625ac32285eb129624bc4aa91c7034230fc38782bb12ca05640a9897317ae0efc22e8fa48bd7240c2f5896a932b0d043b5c3471b1d1b3612886c5044a026c1a980330346018c31a86cd0f8a40fc202807f1e411b36362835f12d6240c28b85eba2521daa019c22503461b142818251006645ec78a903f1396240c28b896b0d9a11d4322893d0b1a068461f848d0e7e1cec0ac876d0e9216ac2f5897308ca1002019c6c5044a189c28b835f12d63c543668c3f210a00ca112c25114922654524835f044a094478a8061232e1b148b9862712061dac14b84df1c323a4c5228e31041246b2524c6c50a2e25ac48181a11492471c5528c3e949344143b546cd8ed6240c5de91c28d8b140c12886c5034e1b341af917b207e272e28a899d88c60562366c6c504a21b344cac1f70a06189c316835f230214c4267899104ce05e408082ab046d1b36362835f0d9a089612890070a0614c425d8061093e465c05481d50c4e0a5c52291a91c2a38b4746820900720892366c6cd04a245cc0278627052e3c5452286ff1d26137c5d9898c8dff086c8d646cd8d8a09441af804f0c4e3c543668a9501f6291455646cd84a2013c78a8bb313291b16128804f0d8a1bfc0d191c70d9a267432389cb01ea05e40848a81160a162c0cc8bbf22da2c4457c846502b1272e3168990933b013c3168b0f0c9a2922366c2510d8a1bfc8e3804f0c4e42144ce86470d9a2a4455480fb055a402a366c1a3009e18d40cd8a810d9a45ec81f815302b2035c2158fd3022d1b360d18405207e1b34407499d809e411a37fc9cb04a21b140278647238e1bfc4ce804f0c5a29265408990933b013c313899d148b0aac7eb8fe301a246ba4cec19b229a42343a3899d23062a0a4e5c6c504a2273c587804f0c9a471c87846c584a2145c36291c71396291452483ff06ca0d5c08485b094f3140c28a4a458c86094402785170c5a066c882908d1502264452249cb809e29e432489cb163a035c06f815b08ca46fa362d1c70d892a0607a9018939719240cd848d0e8e1b8c54046c584a2013c28b86c50c861bfc0d09105229a272c4c646c594f21b144ca4a49a33e2ef410d8a48955b273c53e8aad202e2bb2823ca7922722a52540c21b21162a0280bc11f031e036c23d809320fd3f8e09890169767192c8784b0d8c960b4a552c2b91211272e06d904b0e7d26460fb81ef04d51bfe87889908d8b192487843258dfe0c921a6c34d0d891b2632382d28d8b272c589434d93962c32128c5030152075431385170c5a05bc61c854522e646e40d3835f091e02ec2988515012a13342679195036246ac8d38fe304de0a5c17a82ab02b215ac79b9081084e089c1c0825123822ecc321898d0ed6063c06d90d9208d09468d482510d921a8c38886c52352240c53e899515da4734552819906992ece8e084df0c862eca8e0c995239a330415c821b1bb2366c5a58dd0a37315148b98c3902de140c313862d07fe470415591810a6246e426783ed0efa3f8a8e7c21b14d9473648180db132938ae3238e2aa38f0a148e351cb808e465a8e4c4cd062130e60b88c38a38f0a0c481c90312e14716005800303823c840264fe39fc607fa522c21b1489470e10d8926a37f086c5384e95848239ea73cce951b82091473c4903843624c23b5c21b12511b1632386c503320b4c36e86c704a11b1632382510d8e1b1436e876b230a425c48145b18c5a16c28dcc62d093e012c00681ff046e46e24b5d1bf12d54706316809b06ae02ec0b885b187da16c41748298a37f086c496476f88e6) (ReplayFast.packedGroup 6 0x4f44c54b2f80de07dc0fc8b2f222e32126a0c011000a03a2651c35119072d4c86f4c5f80de08245f1471b8e3615d243ec199033a21f207fc51d01fd2df67af8d4102823572390cbb7190643bc651834316f91b4e13a88ac8d97120424191ee84ef190414287211ed9059e13b82290b1a174462f86cb0da6059a900c38f014a3c120abc12b034a115c0ab51ff886a1d7a8fec579096547ee0d18158a3df13241884133826647ba8fcc5f323ef4084364518d851246328fac9af01b625228f9c3c515e515662ee84b30666109a277c5590ab613ba0a6c283029947c61cd8400a3d30b9c8f451ef825e00527abcf5705a5403e0c083ec8bc304d480745dd8bba1784259437b89720dea8f6c50723d701f419e4adf88f611dc23a8ae907de2b7a88dc005223547a628384b29f4b194c304433188f611dc03c850106613e561df8fa486f70e8c1788f9508ee11e42a8837a85bb11ec23c82dc86fb11dc23c80c106f941f601b830084030a7c104820080b7005c02d4671898200d437386711e5241f2827d119209e0f72355c1ad0d55479e2bb8298a3cb0b0c2cb8638a3c7143c2594f058096478a350c4f109651a7e2ca85ca82373c140e9411380aa02b60cb80db010a046c34f86a10d261a14089816b0159478e26a83148d3740b411941498e9e1a6c0a44add95ba15cc2b78ac2a3c34784429857110e147862b9856f10a136466c8833a8abf158c2af8638a3bf166431c856307d9477686f8d91813a084a6c4cd911b2e0d046c451db8ab2155c31c51d981ca039c7e051d78b26164425951d585ae05ac36e869320e9474e0ce827b20ae2c5a8e8c5110965429e0ce90a7016547361118aeca0eb065c83a4fe59fca2bb229fc6170a7d47261478f50a3830a0c8784bcda382278410c88a697672f345d95187a30e27fa8e3c3112392470e26886389d53155427b4a9d85762a724b5c79b12d52a465488ea8a383088c10d8894a37f3ff410a852f23913b7600a8fc1007e0852738ce711dba3e1a8dcc8a9044628f28cbd19714152a761568a9ca35f137c2d74e719ce23b928d6c4a9233545ce8b98e5b1cea0ebc6d951ab875639628cbca011412344444d51959cb60c8467a51879442137c50f4b2397f62c8c60751839cb639bc1d28db296f30aec3208b79211545fe2858336954b0684552407180e22e0a8bdc4c909f125d64ba821b13093d7e09f81431b55274615889d093cf279c7af4e619ce6398418d8e5aa2d72b5c15e89ae9cd739746b383431cd544ae13f912aa0ab16848b550118a3a4042251c59909453ffe2ec8ffe9a7f168482a438f89aa34fa081c103071d2f0e7238e3d063638fa544cbc3223127a64f4828d151140d62679034951309e4544449f86ae127a7e9c543230d257e145828d12bd14a6173852894bf21644308371109d14e60cc853893eb27d4110821714bd3bfe52882af131d39c677f83a51bfd1e1e7e987871ce145ce8b98db7075236b28b9c3ad0756397a8b6c217044229ba4b6c28d12d9458e0c9907e8cd719243359114a29b026405d4a77899e073229cc53915d9279e10b822114ed1aae28086ab040525de4f382af12ed27a6504827d13d144e6504828f122944a6490821b121d41fe83f8aec8e8319243a08fdaa24733ac72381e11c053fb626683570a613f560cd8fd48a733fb429c5121a0fe3fe2882ccbb064235ba872ce471c7a0c846754ef386420c747794afd89ca138c57e50bb8c862ed283fcfed1551412e7e190de9a730ea41ce8d38969708245a5504793b6086c50f50199b86373c1d18dc8969707845a54eb1a0320ebc1d28eb0a0333a841d38e9a9fe73fcc6668cd10746335a7f9cff3075e0e9469c4ff39a4e0e9c6904fd39ce20e9c1d78e589ee727dc15789849ebf28dc10d89de8fc31f8411082170ff91f863f5821b0fc1398e5eb83fe99e3398c67b8cf1063633ba731ce63063e0c8472a49f593ae086c503493793060abc4fa456784fa24da06ac56701a938c671e8e3f063a33aa5e1c64917850e4e0678392968306840cc8948844b09441124b059bee0e8c6f14aed8c960b5a556c3ed07fd0946147825080a3014408c4aa98c9614f23c3c7871b612a967f98f508c1f192430745398c9614e254ac13f022929fe0d081990326241a1c3c401070e0ffa112c2250f8d23ae10c8a631a2229623a5c38908e10a8615d874b2309094e12990b284b314241a9833682cf09640b382a0916f088c53f4775910e2242220c56d08823d7a019c545006518d62b7863521151d2e22887748c6b2d042d6425396823d820a2c77d17ad00ce01986350c4e18cc30f8145117a21dc129874b116e23c40d284630c12056c787871b079a23aa45bc197051222dc576474b84a600cc43b88bd0e96088c55248ef81fa439484b474b806621dc12988bd11e2088c53f91c70e9522d61e3840084a7187c0a280330c4e094c45a88f1034a118c0ac815b0c120f3409288eb836203ba45ac033028a220445b887703362ab2129c033028a22f443b8881116a23c445f856f0c8e1d1412988ef21160aec5df85cf0db6162c3ab88eb0be60fbc21a88e484a7051401988bd110222d44788745117e2a5478582b5117e094c2b78439160a448254ac145116f189c84248b5955221da129c21b116d051645a803310ee22f412982890c8e08644c990f10156)))) (q (q (ReplayFast.packedGroup 6 0xb5c8fd87ad0446086410f886f10021fbc82b9085054a189410882351e1a407a0bbc1990512496c215846110d6309c244873f0d261db408a824d02ed10be78484b10b021bac3e38641085d1bae25885810c7615bc15d8fd90b16344484b8bbf0f261dcc37186eb0f8641ce1b1898a9fb312c425784ab1fb20de41f791590f853f6615d856f0c760b8c1748bbf23160664308924123f2497421583d701ae10e4873442fa1161b7437086930e86462c3ee907324ba21a4431842f1fb1462e00982e300120ba409c874d01d2462a839c39b05c60ba483983d707de035c42d80fd079146460cd91908e1f147438747e1a46a0d843f0525d88b6488a924c2e505d2162c2c692489a570b941748d2d080634aa69bc4b1095e0b8c25582e505d20de442d87a310b2215402a84df1a6e468a774c2e305ca0b9c7744811811a022c935480785ca0ba44038bd710751a9e0ca8fdb0e8e11d417282e90d4e1a7407e925d1021496e17282e901fa03ec92d41778c8a0b9417485ab02ee49f62c6925a8ff3203c26f88048fe30b9417487f117ae1fe2920c2e505d2162c2c69240a1cf0b9417490d921ce49ee42a8bd71015455e8ab873ca4f31934320886aa4ef1fec10d8866a4eb0b94173927386ca0db4938c09b06b549be32090a6a4db146428d926b907e48d43fd526986ba1452839c85108c21f72763c3431d8d385615e8e1520e5499e0bf8638a4cb165c133526382520a923f4c641187e215c8af87c2854f02641539251041d1f963f482fb0fc907460f881d0a4c3146c28c8845246a1ffa92fd23506cd49765eb885aa4b7204c5eb885ca4b3068c009800924ae11940778fcaa4af04a48fd523f8fbe059c3e6523ba47648fc3ef525588aa48f2929c3f918ea0fb2928c1bb0469493e11a9082a49b18b4108481585ce0ba440a85e1105d492e17282e901f603f4924c80d17ae215a923c3291071491692288690c9221b2922c6430c8a219a921c167101948fe91f886aa4831f345eb87d4a08b0b9c1749065084205ec822523f8862219291ec2e705d2438291dd23b087a112442f523b8fb210bc3eb52398fa6489e91387ce9a7b365c69e80ab1ce948de22b92229a6f100c69b52358a5e0b9417380a506b548ce17182e91d3a3abc1d18eb4a45744f4915923307f13bee17182e91df63b6c1d38de29df70b941748efb06363bac1d28dea9df73bec1d28dfaa4670b9417484010b2a3aac1f652319d660c84686522f85ca0b9c291835aa45b10fc219885ea45744f490b87d9087e0b94009800901d6489c1b087d105c60b9c17482ed1dae31d41fc83ed02f20ca483287d6a44f1ebc00782e300121e540339226a27b485c009800f05c600241b1913d0f2a1f3c03387af01d6489e02a8cd11a6a348c1d28cd29a6b0e841ce8ccc99a30b8c1748cd11a6a0eac690513d86c6003c0048067244d20f617182e905da3b4489e883d107610cc1b88edaa27b0bb417182e705f644f442a4ed185c60b941748ed31da20e846ee52298b7e160a913d22306c60d7491282ed244e1e949148513243d48a61718d2300aa1f02913c2ed05c60b9c2198d231dae0ca43cf80550f75489600982e300120b9c1748827105e10cc1948ef51dae0e940778df2a44704ac832522185da487290fc44b0866219290ec2e305ca3b84691921b863e3b4a90cc2e305ca3aec760831d1a31485e90987d2a42b0b94173808b011a4852762c2e505d203ec07e88088df3029437c4d7d9afa3aec1a18ec4901320245eb8848a42b20e437c87f6a427004c00480ef02b548462b18390805700ac0aa408f8b160a3c1ed808f0b554806900821288830ac4220520f8c721064904520d8c0a17fc31c520b86a2437a904c55f072d481e10c89d6a40b04c403f49ef92f225444f75203862e129c28a864f0b9615f41fc51ef8826179a8dcc445087e288a281c5030a0a18e22a9c0930a3a154a8b3c22122cd46be2ad8584955f087c47b4909a28e0384484487f90fe24824e8c5031fe1268e4e889a3057a2aba4e8c2af13a122464488219132524f6138893c90ff087c43f516790ea088c49048f5a372088410f88f491cb239410f8a1e813b0b1404e807d031524f6141893c8da71b4c43b5149842e087c45948bb8442085c10f88baa22f026c04a833aa1df156c8f450578a4a00ca826c6070a293d1607e8f4521593d3e04c82149e73009403346d58b42452215ac2b504523d3c36a9060877b0ef479c50338a16105419e501986a23c127fbc4a909ed3f8620a917e9ebf08240db4f398ab610441cb4ecb9d960ebc75d4eb19fee02ba645c58b235d1a260c880850d11321613d821b20fd05160a28f4098bf12b42c2438b8442088c4554163890240ca097c39b00da45ca05ac12f0716108a057c0af02c602d229fc6430dba1b7c3b6875d0a7e16ba34ec0fb0d39103e2168329081d0a1e0ce8223011a3f84143440f9fb641342074c55896e0c8411c4c35895216120b3c2b502cd1bc637887be98433ac480c4bfb81aa2f5a5f1c29d04d52e760cc905696cf141c19e4b2f89e612ca521c62507d925c61458970931712bc28a46bb8b2e09a2330c64701fa3ce48b341b78cc206da14fcc5517f62f8c62f829f184219e45938c8b049a2e7214fcb6700de0b040ba817d05860b1414f820114861aec12b86b1186a2cbc7b28b9d02a6) (q (ReplayFast.packedGroup 6 0x1eac028843b089e023c1a5832909ba0b8c17282e7091e3b5c7738ef706364894414414780a21eac227836306ba10ec04782e305d20abc0a48147036e1e7c413883b010a0bb41b88d82836f10ec194874f0e661a947dc80d7091e08920a4c43b024620e40a487a080a31eac0478051085610cc90b4051889e014404787d308c6485a028c2ff0c8e1eac09185d3089e003c00482e505d21b5c23187cd00a21ccc3b987d10e9e1d7c20680f50f8e2f5c12881b70dba1a4c105835f06ba019c26e85ad24420e9c1e487b884170bfc323808f05c60b9491287bb100e0bb40cc811924362f220dbc2ff0c8e023c0db9225100e44c489e8840836f0bfc323800f001206da028c2ff0c8e023c007800905ca0ba437183fd0fae2f5c07a825100a206de91a835f06ba3c1c03384dd05ae48840cc87b880a30bfc17282e9011e0ff45eb825107b21a6437186d10c8e11dc16c82e305ce489417685af1dae3b6c7698e9d0f221eec403832f06ee0a6c0cc811900a21a7412d81d505ae00dc10584c3036d1f5e34c86e30da20bfc3238477011e0b6417182e505ce0ba41fe83d917ae0fb4128862d06b6489417685af1dae3b6c7698e9d0f221eec403832f06ee0a6c0cc825b01f61a740ea82d7098600e4028820b036d1f363d58123089e06043e687d1889e118c17f86470f560b9417487330ee61d7c3e38bd707da09442c485ab0ad60a5c91947c78f8e20b23e6c46308ee022417f808f05c60b9417483fd17ae09443e682ed052e3a723e6c7b9100a066434e47c785fe023c17182e905da16bc76d837110760d7452f84dd09be3b8236bc7ab089e023c36b47bf85da1f3a36bc013001203ac247822506521f441af9226844b0b8c17382e91dae3bd41d28df2828f0abc0c982ff0c8e048c17282e917ae089416986e10d461b5c0a3874f01ba1eea3cac2ff011e0b9417487948e5b146439647ab8a26113c24787ab10c2023c42582ff05c60b9c26e882f05da137c76c83451dc11eae430808f10960bfc17184dd105e0bb426f8d868f2b162c2c688088ee3146428d8807246a1fc23b5c2e505d2162c2c6927a8dd736146c983a31b2d16c617382e908523e3c21042ff85fe113e047840085ff0bfc1b182ff06ba21140478851106a113c91b869710c5113e0478851106a1eac17187dd010a123c89742ff811e2144258883509ba16c42bf887105fe218c91b87dd089e123c353c01305c6002417291a501d63bea17fc08f106a214417f88450d2f123c2d745b1a4aa218c17f8845091e49544318835011e21442d7c2e305ce10cc19482ed1dad12366918d2d063634ea17fc4dd106a023c428800f00120d7c219817780ce123c910408f811e1a5c3d587c702ee1bac43182ff0ee21a9c434864d091a211404690370b5e1f72246c08f0d4e21a432687c70d2e1eac0cb92350ffe123404786970f56086435385b110d11a9e0bb808f0f8e1a5c3d581970ed62114289923510da22f4784926120fd0bfe04787c70d2e1eac0cb8795108a48d43ff82190d4e21a41ae886d106a3fe402a86e10d0e0bfa3cac08f0ed61a9c434476b811e1a5c3d587c702ee1bac431800f00120b94173845f07de216c41a806700aa0bec6958d288d4f3c2461f4697811e1a5c436876b10d21a9c7ef87fe8d2f023c3b588690d4e1ffc3e3819b02ee12c4009869704421fb47848bff0ee23ebc9288bac8ee3023c15688228ed7023c0bb86eb10c60b8c17282e708be0d7c1f78835108a216c19482fb1d9e3b9c1a38d8a8d4f023c0bb86eb10c61934588873b0e121a5c10d886d06c21efc42246978c9a2c442d8c7470dc63c247a845af824210c4353408f82ee144c2d882e505d21a5c5eb808f0b5e089417282e917ae19141718b110e7e1db42d6856b07ae035c3b587b50f8a44c43dc476b83420b941748bd70c8a324407a80fb07da1fe42c48a7c8b5b16ac2d6858d0ff11c9e0cd8c908b630b94174869717ae023c2d7817708ca434c1b692750b6203d40bc8c390962004c11a851721a648d4215800f0012013c03480330cd63e6411287c52352435234bc3ff011f05dc28984af0956023c0bb84b108be0fbc1bc882d0dd6215442c84dd09be1a5c00782e300120b9c033835f10760ca477b876b1db11a5e0bb845f07de20b426e86eb10aa0b8c173869706be20ec1948ee91a660c7476c469785ce1e8c69b80551a6516be047817705ca0ba4924885717ae20343e1827f0a264914433926d0e4e1f643ca86970ee216bc26f88308f2b1f0c0c782e505d22f5c40680fb01b60452393c80d0dd6217c23b92490962004c11a9083103e174c11486190da244aa1bfc64506fd1bae22c923c8cc3068c8a6408f811e162c0bb87b90a261f1426f8f09177214d628d85190f6648d43dd408f82ee144c04744038962004c11a87cd2106200a047c1990c8e03f4144858b08f20f640bb82e305d20ffc26e865324aa117c047856b07ae035c89283c90cc20ab434786930c121b742e685db05ae1d2429a8820811f191c14491bb033203f42c582e305ca0b9c047909721b242643b8877301ae013c39386e3215a0b4c0ad87db233a1f5c18f91a3063a100c76c4489831e065c3ca442f85ca0ba42c5927c82ef10bc43887c90512496c258858100260b8c1748647231606643ef817707ae035c89283c9055a1a4c41286dd0252) (ReplayFast.packedGroup 6 0xe8c775408f85ca0ba4776839d1de10146086808f04b606dc12d8177021a014417f808f09620b9c17480f10afe0a9c23385e10b62207c41285cd0c8a15b415b40f18a2603c2153c2e305ce0ba476b8ef507463be212dc177021a023c258825b0652160c153432985c60b9c174848f1dae0e8c77a42a785ce123c77c4177821a014417f808f09620b9c174844f04b60a9c2f092550afe05dc41242a7889e096c078835d021a0bfc04784b1054e15fc19481778ada0b8c2478176865321941948846854f0144078844f06ba0cbc24782a6865f20741948816854f03c42ed8659074e182212dc0f1021a023c215844d227906de215922d247a08920bbcee30686365a078c10d00a20bfc04782e505ce0ba407888210bc2218423b843302ee491443382a714be2f5c407858d090e1cec0db84070e92145c93a41b7821a03c40bb82e905ce014441085e1011e0a9c52f8861086606dc1728bd704b612c400982e31dae493c23342a781e205dc4339245021a0ba4173805110421784430843305fe15c4243873f0e3e0ec40dbc2ed106505de07882a7108206dc08682e905ce014441085e110c210cc0078009106613740bb42a781e20ba4173805110421784430810d0d2e20ca12dc10d01e2023c12d88670fb6004c171800901d61f148be8832836f0d2c08680f105d20b9c02888210bc2218421981b6844b052422582250fbd082e74c8d7481e30434028808f0962082c078898b054e48f440e84330b061032153c42b01e2082c086805105fe0b8c17486070f0e0ddc1bf8463054e207c197827d1e390dfe0478013001203aa1bbc08f00260024174868d01d503c610580f106fe262c303898b06fe095417482e70bc2043404784b105c61e1c1bb84691e32420a1bbc08f002600241bb437f85d20b9c2f0810d011e12c41bf857f243e10321bfc10d011e12c42c185db05d20b9c2f0842e81e30ba417385e104160434257837f074e14542ed80f1085f1824329922d081b0b8c1748e751cde0e8c72d40f185c60434174878705ce17840478013001203c4153c2ff0b16043417182e705d2118c15383711cb2399c1a18d62854f0a9c42f43a7811e12c42c1437f811e12c42c1898b0bb61dc417482e70bc2082c086808f00260b8c00482e50f0e0e9c5eb8855086619ac1bf8856874f1dc40098009101610cc335880d06ff194c304837788c603aa197c2e505d2206c5eb8802854f0a14486429b8c4a1822105c44f1316086c111820b0f3248d41b4420ba4aa0d7c08682ff011e0b8c173848f244a137417684df028f3b846c383451db1043602882ff011e1e5440c810d10a6051c427864304b621342ed84b10026082c111822104361e843f382a70fed082e17482e70bc2212c81b87d30876082c28b851b20521fda105c48f08ee0b9c1748e691cde101c81c4147811e04342898852821b051c105848f0219082e0a3808f00a220642f482e905ce17844258439027211bc14d4147811e014440c82ff0c7617a417482e70bc2212c21c884d08ce04341bf873d0eae0af449f410d811e485a028c10d0416023c0a387d3065e48dc42584390f2a0bfc31d85d100a247842f7877f0eda0a142d5432f8416023c17f810d0c7601448f0832e84a309442fa432f909a11142e882b78bde0946713878084170944197810d05fe082c921425185fe01440a3810d065e48fc91b8251089615b431d85d10b1616343b58123056d0946225863b22ca1dfc3b6825122e10cbe086844b05fe15b40a384b1011e01442bf82e3065e0ddc91187bf1dc50dde24782e505d22f5c04783f6856f0ddc15b8fe686ef12bc1949269100d0cbe086844b05fe15b4258808f00a215fc17182e7065e3be477183431b110cbe17282e917ae043417f808f00a2119c4c5835d065e21541b18d110f490cbe225856d0c760cbc41d874f0e561de48b2432f889617448ff82b78e561de42f7420b8ba20684220410d80a20b94174820b17ae21740a387df05fe023c4298225021a21943af83710e5e1c941ed87c8821b01440478853028e1f7c11282e505d2082c5eb885d05fe48dc4358645090e1cfc3b687c903421914147810c844b10ac911921e8417051c02887df011e214c12d886b246e487c02881470fbe096c435923710ca0bfc047820b10260894423842f056e21bc247913c856f190c396422588ee10bc91a835d100221bc11286430c321a643e4835f24b609fc41b90750f59096e242844e844b147428d884706ba21ba105c2e705d217342e98c9910c9051e10582b70ba2014409c808f028e11bc0a484b10afe0bfc112884b04b60a6e14d82e7131636341ae9246853702144c583630f41096e10582b705fe18ec047848b1099089631d82e305ce0ba42b68ef91dfa3b8c2f98343074a25cc3c0420b80a204e4047814708de023c429813900260b8c00480eb0f92443441b414988a21134429414780a20abc0a381490962023c2bf82ff095e0b8c1738d5f21c6191c11290450415089609c87a10f3a1134353420b85c602145788a49225e1fda0a4c48f089d051e227907300a3014492a844e80a31eac22780510876051c0a481b706d248d426e843b05fe023c112825b0f421fdc105884e84b7003c0048176844b20cc3fa879d0417190c34441b785fe023c171835f09ba209c420883909be0bb44e44149828e))) (q (q (ReplayFast.packedGroup 6 0x20c403480510026002417282e9056e215c5eb8595101a1f0c07783ed01f605e40b88181064a0ca43d3864b0446474a194c0691666192c8b787d8864b1f0c0348279009e192c87881530fb10ade1cd8c24844b09e402882e305ce0ba46f88ddf1b8e0e8c2e18df4829301a4299814906d648d42204211863e3a5a0a4c0690a6609e41bf8c3f04360aec15c82ad02920d9491a87cb24b21fca0a4c8010fbe209404c902680d30c94112806904f2052440782110f522c5c349873f056e428c43342b7864a003c004821100ce08940a487a900aa014400982e307ea123c077884f19a234d406f8cd284230524034880f0962004c11a82790422219c61f916905760ab43ed886f21062082108c22500a2004c00483f307ea0d7c247885901de213c42082fb05da3b420a4c32504f2003c0048149009e019c1b183770a26100a0a4c32900a213d4108822505c60b9467882b70b8616e428983b100a208941d38e1907ea123c9158149057248621d3c325044a09e461f83a7057601543d643b185ca0c942588069002608d413c82e906c630e40b7927907da0a941fc918b0762113e0d186cc876309e44d291b084230ca415b852503da084215bc051044a12c40348013046a0adc91a85250a26113c7ee8fdf076205ec0b98367215e05641fa922b134a052490c444f864a09e40078009009e019c1bb83630807492c435927905763eaa15bc051065213d4112865500d212c400784ab0012074c0ff806706c20d8c1bb880d107e1fec07f82b710ad0dde192804f00d209e43268c3f1e062c7406d83a7055a100a192c3250f8a0ddc1b187c286ef01a43da84b1002608d413c8c3f22d20aec15687af0f92420c3db4325844a0ca402882e305ca0ddc3e284f519e21e4c525925f07ea123c3de832524410896419805104f212c400980090a2620dc15d8c3f1062123c1fa87b901de20a4112858501be15cc6fe44419e0e0dfa206cd77063635c21d8c21302f60a921bfc27901d501a6028806905220ca600481b281d71934552406981d60ca43f587c504f2003c17184ab00120b94419806909f201642178d04865303ac02882e505d22f5c1d8837f02ee3efc91a832886ff060491782e505d22f5c194cfa304f20b94206837f0f621e5c3f187e506510dfe13c82e5043e1e8c3c9879f06fe1e72206cfa304f20b8c1728e3119d61e743f180530f710ec607583b100a205dc7ef8fbe87630024007806918710dfe02c83b08653015468340eb85ca0ba45eb837f0f8a103422080eb06522102075c0eb10ce09e404d8b3322161f6a194c37f0f8a20cc17282e917ae2164206844101d6219c32681990e1e41643fe40eb85ca0ba45eb885904f2014400982e300120fd41af8833109e210419482fb14be03ac74b444190b203f40cc827900a20b9417382e9009e0464419868f0e46110443383f506be210417d8c791d46183452f8fab0bc248dc92a89a2888309e487b440d86fe003c00487a900ce0dfc3e282e505d22f5c42c80fd04f21034433864d203620ca206c7c505ca0ba45eb827900a2004c171800907ea20cc427832900aa297c68280eba46e0e941ce80eb22e90ec617d8d0686ff003c004837f00ce0dfc02780510b2e407c17f82e505d22f5c25884af09560d84289858507ea49e41d883790f661f0c3dd87c90f72068422282fb0aa50ec617282e917ae09e41d3886b05761fa21d3c27921ee30fc15d925a86ff01442cb901f05fe13d40ea82e504f20dfc1d383b10f3210343fa8055085d103613c82e305ca3a5c74f8d05063e1fd21d8c05109ea0b9413c82e307623a5c74f8d051c7a0c7c10c879c8763014427a82e504f20ec410c879d081a10be683831b1a1d103613c82e5080f0c741908ea6876309e41738e410686356a1d3c27900a2169417182e50f661e4c10c8ceb1c8e38fc3b28e3c86ff014417282e917ae12c425784ab06c2144c2c283f524f20dfc1bc87b90f661f0c3dd81a10e1d0dfe258805105ca0ba45eb85130b0a0f341e283f504f2056c1bf80fd24b6492c89987d486ff12c417485130b0a0f1400982e718720dfc838842086ff09e402884b10b0a0fd41e283cd24f2056c8b7923b0f9e48c490e4377801e0024033432984f20b8c17282e91d463a6c18e8d0a859b1524678427984f20ca4141826f00a212c400784af05c612ac00482e5059a0ddc32a84f519e2019c1b183610f861eec0d0864d1fbe1ecc3878379056f0fc415b869e86ef09e414187c50a6a0ddc3e181a10c1d0dde13c82e305ce0cbe2478d5e864b1ef4112843324aa1f02166c28305021ec2165c51b0de22aa213cc27905960a0c10f87b084f309e416642cb865e0b2a166c2830f250b2e14187b304f20a0c10c879284f30dfc141827906c61ec411087c484f30dfc3f082cd05960ca414184b1095e12ac17282e90f621eec3e181e503c609e419287b505f60dda1bfc2cd05960ca4141826f00a212c425784ab05ca0ba419782710f661ed410d8bd70b2e1f141bc82ff06c21eec38787c307ea0ada1bbcbd706f10cbe141826f04e241643da432985061ee2047c05107ea004c0048b3301d6123c0478ed085ff195427a85ca856f144c2c242a78d3e0fe212dc6270c1106de091811f105e1f3c92e923707f105de2cb826a821b022490a40f1802600240759238811f0b94174808f0752) (ReplayFast.packedGroup 6 0x85460f824d172506260c281f91ef606241268c5916ca11fc24190ed0686318a0c4c18503f21c3c7bd847f09062e845a290ed06862e920c2c215031218a40c2817f0c5e306c23e8c53186609345cb83d10e5e09ac11c45c1878a161223ec189042a306c2ae862f030a1ccc03881b504d608cc314817f0555085610a82410312090c23e85c107a22e5c34b872107a61b4223ecbaf08fa1ab22e0c6970e420f442e083c51f4108560c48215048a30cc4b48c728c430f14233460d90ee037c5d945f98006417a23ec5f918a508560c48c33173617e41e84189842a1d2431b86330c520624310847d0c1a07c40d980030426073a23ec2150e920614137862f04d619ea10ac74d036a085423e823f049209bc317818504d618a40bf8239183d11f613782150c5e06143a681b504d618a40bf8c73047630bc11cc2ab20d10856137862f030a1d340da826b0e92105c10a8239167e1cb40ee8271122108e61258249173508560c28749082e09bc317874d036a09ac34b87210c66062423e848103aa085478a82ff0d960fe41cd83c30e9e08e459f8c8f0e5a327418e8271126908e63a4841704962e8458c8ba309720c7401a879b04711d3e5c8824b182d1d363a4874d049609245cd872f17811d363a48bdb0e5e2ebc1238c728e930f4412582470e9201c463947498e9218bc13786210b9606140da90088e930f4411e8247036a09bc60f862f030a09ac314817f0aba0aac11947338d2e1c841e286d08e5b314c3968bae8e5f07c47b2472d82222cfa0e8c4cb03a11cae140828312291c9e01180e88e3f132c27c470f8bf21ab2378d0ff067d1b5e26f84e3130d1b462df8fa0887b066421e46b58b920a72353d0ed18c51a9607e87268d2f1a5c23e848306c91a5e352848308fe1a5c19b847d0d4e310463e46a78d4a120c23f8697066e0d1c5ba405f806a00dc02f46a586820d148878b6a8d4328ec2b78a388d2f129c25685a08b23164c2c885a08d2b0e5c2ad85d50c111a46160847d0ca6176c183468d888a3c7231ac2890c691a162168f6a829b19042288085029919c610c821f13bd10f607e9124824310f4090466b87ea03ba24cc049093118f60428f5485a318f42b782850be240841684395826a17948558395055118662228f6a8c1b06d47ce84cb00e1052e0518014824304847c2814b1ecd17e60fc8f648bef18f449f44cd828a3c1469f44c38c5a187c2e54307899a470a01cc4c30072082418386b52075094e14282528013002459745f5801247f22f9c00923a1156600485588bbb00242ee4133801204ca2f7c0091db9174e00491d88b77002481e45b18012475a2d7c009202516b600491e68b57002435045a18012478a2cac0091fc515b6004903e8aa700248e2429980120a62250c0090941150600490a88a6b0024594451f8012147a28ec0090ecd13760048f70896700247b444b180123d8a0aec00902b912be0048f5889570024790448b80123c8a244c0091e2d00560048014890f0024259445d82fa499a128c64104a10c160ce83048883190c645440383ba19c21bcc64706f10cae1c2832a879f068443e43b1833a47321d3c0091f810dfe0ca8fb486f30a3c8dd414d833205321bbc28512c90dd62cd876e86e7191c898437185123e221a7c2830e990cb615f9178865712a48bb4329851e402a192c45d23f50c1610c82d68543190415042fd8a32458a177c5d90c110ba62fc860b0bed0b9e17d87090e460d3c30b8c7885cb0f7c7fe42e38b6616ec31c42d9806e130c0ec911c856f0f3c79542b58a8a152c8ed42b395ae26bc21e8acc84f30eac1d28eae844b164c26b41b7957a2a5c5628abb056a2a120a4cb7d1c3d04ee45d8bcc821b10a421185d908e1042615d82b9138103c650e897d2266288a059c1090b4240c2047c8e50446088444f4069a2ce21fa028c0511a260c7c75e4051863a0c6c68d401389720bc2007c6490e4d002602880b307e60fd4247806901e202cc247808f00a2003c004806700d20d7c1fa801301de0fcc41e87bd02b60522034c0690a6649544c5408f816601441fa848f2426023a078c009002603bc13c805105c60ba441687b9105220bc06f83711b9237846fb85c3075237e2047c00900a20fd400980ef091e0fcc25884af09560ba404780f1036e04343de837901c20c143e092550b0a25643e4410d80a20fcc13c848901b608944248ec50f4211e408a8055021a1a54669813b20b50896171910c836f01441fa80f10012004c07783f304f20ba441687b9105203f424480db060a045441788150d2249540db82b31eb6150441b408f801201441fa801301de123c1f982d905c60b94174835f011e20b43c787b910521f3c41380df089a08946698de31bee37ac196832b00360bbc1ba837305f9023e1af800900a20fd400980ef07e6023c0a487bc811f0d7c004805107ea004c07783f304f212c417182e9107a4954832858502f630847f985c91ce20c7c047414985c60b94173883910921f4c17d80db1bd637a41a08ddc8167052441887c324960adc059832901320c92059d24b106201a429982790f4e0dac4088055032e41d491a86950ff61a1410e80b2864b01a4299827900a20b8c172927719e2172471842b7856e21343e1924b00d209e40078009009e019c05c864b22de3eac3ec82ad0d9a04a440f42b78736)) (q (ReplayFast.packedGroup 6 0x48c474e483386363aca418c0b9016e01e20b1c16302fd20be0d08276905b066413bc2bb04ed20a602381ce904f1df473147e382561f8a3c3d1730f0e104c233419383260b5a240c4811f151f8e0be845d02521f8a08cc0fd02320b9c34741cd836a073415bc06f056d209625f838f214a0c42411c6410be24084845482185160a344a6422d845a0a4a40fc3431c9920760bc807f0955206e21684471301204622288108da30aac09686d11fad11be23683f508dd206609991ea865b25e448a8a0b065a281240bc447087e25f240aca2f0876260a409c5550afd204622889828b3b167426b432981fa0ca2407c2c100f102ce05983fe8e670784399480d81d628121f3c01907ce01e234fc7710d3e1542405c2851245202649282891481201e7288ced0642392a402ce5119da0784702480393d2282c8c78a04900339cc72285a71ce91ffe14f8b210642303a35cc04d0b7509f635c894d04fa24d207fc93b12a624b407f89628567271c15947fd805243f407287fb8a822cca385ca9b14c22b443858ab88ff3166c13447f79eea42541f647f5910a01544bc47f39152015450447f1a0ee03ca3f7c3ad1a451fb62cd826c8f7b15543de43eb87d605fa3a5c74b08d91fae06f80e111f51fa63e282a88f870b040bf818b83161f0a3f3c3ff1a7e3c523f2c5f920dd178e7e285cb0b2e074a2cac5950bc601e406686d08e93165424580788bc70b042ca8079055218942f185df090e1d2426b47e38a06179a3f0c2b50b091f7e2aa85808f5f002c3d747dd8846179a3edc55f1f2d1efe54c87bf150d1f660ba818701751f5e8a3890912b91f560d181548fa70adc08d410d80523c941e3810c8fa3166c0bf45ef801617ba3e7c47108da0ed42f047cd8ca60ffa3e5c64f0a011f261d5867a8f8f19ec1d789ec8f8b14143e1c5df090d17be00185ee82c7058c2ce848684eb253c13a8a8a854f0a9c20047c1987e23ca3dfc16715a91ef62af83d68f77353465a83211a8d1ee61dc8b548f6f033c7cb47b58f6a0eac1d68ea08f6b3a741d78eb48f670ea46e547b1860e0c522dec5bd1bca335418e8dec8b7b16f4190831b199d16f6666831f1bb9166e2cf859b090d142e285817e821701e40b1810a8b6b16d42de817e8f5f004408543e987d20ffa3d6c3e902fd1eae2dc85c702fd1ea62b285e68ed735fc3b58d7a8f4f16c478a47a59e820ffa3d1cd031d160c7474647a1997635bc18e8d708f3f12242a0807e8f3b0a7c595832118d91e6e5958bdf169631b23ccc59505551e5e00d84b722010e1e1c38aac8edf16c42e5405180a21dbc75b4795a20a35da3c9c4d7095d1e460b78b368f1f35fc6a98cbd1aae2d2c6bd478d8b2e172a3c0c3a91d99098e0da806f08fa098c28184868eff11b423885dd22b9043608684688bdf00342f7477987e23ff23b9c3e502fd1dc6312861b0b9512062408f4b08cd1b3e367900c8edf3b0c1908d148ed70c8465e476789ee1d962d882388ebf18042aa43e787ce0c4a3a7c4c901011d3600386d08e930f9c8744733806a1304444442582661092397c5dd08411cb613d8a8c8e4305dc13584c709ed1c6e10b88b88e1f086446b46ef9162085c44d46d188fa08d220ec41d08b91b2e2ee8426826304c409680148d5b3d1c7a991c886d7027c04a836a8887037c141864d0572110a023c047008601e2354c4b51e4d1a9e852810107311a6e81a9201071d1a5e01181848cf719ec34b8df90752378234bc39d073e379a33dcb051bf9137626e8514893301e42dd81848033006424c430780320c1a15ac01905690b8e00c82e28cef006434d409d80320272281c0190a0519a600c920e8ccf006490446398032483231bc0191e6518ce00c871a872700641c9462f8032477a204c019081118a600c8ea88abf00642af45558032476a2a8c019238d046e00c811a8a0300648f244b3803219a2241c0190aa9120600c894288ff006485a447d803240b21e8c019210d033e00c80ce867f006481742e180321e3215bc0191f3908e600c84b2842b006479f418b80323d320c4c0191e69061600c8f3082ff006431c40798032062a03acd311a3e0d1c65f40718032157c5e9405f8032126418a403185be06ac03c8f5e805b0a441ff401d83b6120200cc2150d2e1c840c4801917ce43ac61740198312061410a86970e4200746178c2b194a2c940168b8300e200646448c228033078401881850e1e08545c98019096e0e9419087150dde2fc2016c185042a07e47bd8c2316b211fc24190ed068630a200ec189030a18a40bf847f09060aac00e81f91ef606cc0028007046e02442568b87191e0cfc1a18ca8803b18a40bf82ab08fa062434b872108fe120c5c183d10a02154400e802d21da0adc6548075167d00761e8801d0aa22e0c0c2870f047232bc5f68b3f191e3ea417080c1035a01cc02f8feb0e29154665281848a0318a40bf82ab03122e1c11cc1850d2e1c842ae823889030c84377871480eb04f400e8075195e0304170818500be12040f68bdb182e06ac33b44819ef60d0c647447d831231cc2ae81850d2e1c84314817f055608e60488233000e06cc1488b0e831306241e8824d16ca11fc24081850e1e08e4879818907a2093463380c10aa20b845c184b5006200745f081ad00e611f4354866700be3294596447d88fe120c28086a68473) (ReplayFast.packedGroup 6 0x9bc32a85450a0217342a485ab104629fc5db80510766212c56b45ab88de03c407f84a318721aec137816f187e0a944d2459985060a0448f4595895609a2237c0f105fe03fc14e87a486570cac10a43b3935e114456b434d87421f2476f4337866e0ce4253800b039d0cb6510828f123103c61b080ff01e21524287834d0b36200c2ae912d0caa147c28085a10a260bfc16185950fc20ee41e28fe9076605bc61c842304d6135419685990b5611bc39545ab90b2271c411459980a21cac3ee432d865a2194395446f858e33c21a6c0f101fe143c2cd851305fe0b0c06c83b30a96151423e817f0b9a16547f48c3904d63c142cc8e5708da3dec23782810fba216415989c7069a2a442b7873a88df11b453f832d1012085440d8d5f058e3e0a196c85706590ece07f850f0b36144c17f82c30a96151423e87e31eca2cda195c28b12d9085651c828f123d03c607f850f0b360b0c19580f10b56159410a40f181fe0cac32a825d0a1e166c28982ff0586128c0b7854508fa14042d084d70b32395c7bd8f6503662cdc001846f06260f7c2e6826f0b860fc407883b3021236743c381db1ce10ece31782b3211e241438483b28c5f346472781e71d9103c6078884d23721f1a2ccd0b7046d128e17f8fe886570a7417fc32b03ee0bfa195c51301fe0bfc148826f058615142a585490fbe0cac786825f08fa05fc2d084a309ad165686f90ed00223cf2251c5cd176e05bc1ff840107be1ff41eb8b37085611b42f289a514fe30fc429884b139a2c4c323834e865703fc17f829106c20ffc36a81c303820cac2d043858c7647e2195c3ff0656100217fc0ff070a070c2d0850f0b360b0c2a58545056a11f417f87a4870b143c1c2859b00c60b0c13582670b5e05e40c0810100fe0d842a5854521da05fc2f28408870b143c61c85450b36152c3fc826b0453070c13141838506253207fc51301fd042e74e8ea5063a343207fc5491fbe1ce411480ff021607fc0b787d9187215145d8854b0a1e0ffc0b1862f0c4a16841f687f70eee0a92085c739045203fc030806310920d842a2854b017202dc1ff81ef0b2a16742d084a3070a16641f681790306042c398879e8b2b0ffc78a806300c20f9459a88670c5620ec2ca8f7490cf11740bf87990d9a26946184849880203fe39c82290b220bfc28980ff058a026415a8534908f0a0c138893a8e9309c4141893484eb082471740ff8e7208a427a859105fe15ac1b08655225a211c0ff816f0fb21514782884902fe1f842e683f1078a1d2407f864d20461cf43ab827510cb2104678427584ea0aec2f8474990ca208c028874890cb30fc4d28f4b21da271c10548478a1e1ce411484f50b220bfc1b08545108e0fc42fa90e903de135a07fc28301fd211e42381830fc11ce6289873890c7206403c486181a201e239cc5490e71217e2ae85848e733fa40b78739058215142a5874d054921666868e4503ce3aca3a6c74d0365215e74c8794900719542e547dd9d2638ec0f38d028e733fa411487dd0e723dec7b28fdf0f223f2442a89a510063a4c68183211d151fde1ff81630c4a1fda42accdb22452146138828312211f76287865504520d842a28fe9036616c43b7816f0fb200140bf87e10aaa0cec1e283b90fb921263f083c5079a1f52423c585235e0fe42548b3507d9210616380508453144c114483985720ab44d04709889a114457d46d9a2d62152116c22d1fad08a61b18228890320e44d942298a8a12041608293052e16e42e1865504521c241378f4b02fe11b42e686d902de2edc152877721fa0f5c424884f1082273415d83b2908344346c7885d15f5208e15d873b8572273236cc36109ea07cc05c80b70e751206149829706c216e42e184f50caa08a4384826f237a21043ec85450cee05fc2e681ed176e3eec240806d0bf20fc418980510db112068de8a7f108e12041f886d901fe1dac42b882310ba09141a38e7c890311c4424884f0766114442e422985260a5c2dc865503461c2413781f70fb205bc3c885450d9a056479684810f5610ac83485cd10b2214442e8a9315f62aac11482ed055a39f242ec19910b70aec425485195ae0aec4284859927625bc4a4895b128208a415d82ed1cf9215e320884b087a11444e1485595ae0acc425485392de25042e8884a8db32a645a08ad7150e1b64564485195ae2afc54c8b410ba215cc4224075868a01d2427cad712922afc8a889ae909b28ec48f8a1d22a2260a1d9c9cd076626ea424c849120d212e3208f5681ff03fc4a4484992de25644ad4847952625bc55589cd01b642f2422c64121ea3db239dc5910caa3d2c3e190ed044a1cec87447bf8f7e2b5a15fca3b057e260a2b4c5dd0ad11d2656b82a1135d1c2628987088e77018c16092050e911c2614b86550b8616e42a288410fb205bc3d587090e76177c7a59107108a3c641524845938e12142368bb7054a1ddc3e383d702111cee38489a5220d1c262a288410fb21eac0b783610b720a4c27a8655090a19840d181590d9a120488384670bba07b411282f920461cec38482ad057629548088a9e908307dc149483f8582269241ec9a5184d20ee31281330bba0f9c26b40b58856271c05a908e9073267c4da816713310b667278ec11a32386c16c8e328f8f27b43e38fb70cf520de06786668c7f18fc8ab8fda906b))))) (q (q (q (ReplayFast.packedGroup 6 0x279603f848a939f437424e8428937312bc30448958aca4212151c079054624ea40ec4ab04d90e461ef83908f271824313879287f7225414b82c30b3609b436a8171030220741fd839308323e92496ccc1136a24b41908dfb027a36524dbc53f127d0b2e165898e8f7705040a187ba859726f44db82cb137127262af8f9a936b346475d83211d91268e84d8a3e93431134225898893330ff418483688f031e0475e49939a7234841cf8d2693170d141a38eb892a30aec1568aa2929b0ab4553494785760ab45554053928e27fc02988d48d2b367c34a40d59cae03547eb82a50ac642c2482cecb1bad225e28d907e88433b846ca83431ded01362ec80ed1f861084099817b2416013244ac0d51cae1df2057c085015d218e6a283431ba91b463688233230219da368c2ab0da205ec8c089628c631894316863102c5208e283835510c51f9e6978ef31daa0c7c77244298bba10a23dacb2b17f202ac5b046c38d86092c11f8dba8d87376c11e8e808b1b344c0558d7a867f0cfc4a6421181921022080c1010cb21524108850f03fe16343b785b106ba151442882c309a21554251458d8a9207fc2c646b986220c4c25386c28cd30fcc189458d901608462a4810106ba16343ca848f092e082c86f807d00f60844322c34724611636080854506ba15240ff80f1091e082c8ee80ff0af338f4217cd5b068e3912203c98b080e10ba108c29f1d3e34141f3821089cf0f8433443638156348a182ceab0d9a3c3c35c42758c8e2bc2080c0f104ea19542a4810103fe144c287876f060a214493281770aba06042c280f3079a0f1425e83630506257a1b1c59903c607941b18d3a860b09d42a481010a1e03c432a876f10aa144c0ff8f6503661e14002895f060a1f8417f80df17290c1628785b10caa1dbc2bc83c50946482c10541018a9209d432a81ff09ce0b0c93281770b2e34fc08085cb0aba144c2d084a3060e0fe41e683c51e7a12f42c6872b060a201c41189c719ea0c8473944e78a9207fc13a86550b4a14cc289850f0ede21445f98e471c7a33ac70190e500361304273839b0fc116360ff88550f690d9e15d8a3a86170c241fc4107820e0c2a0c1c285030509d63f38274860b396c4828cef022236b213ac0f10a920c1487283670f2a09d40558d051a1e0c6c4a883511a0d09d62a4830507fe34fc0ff885501e20d9c83190e50a26225c45588a910ea229444a858d211a42742229109064209d2182c54903fe215428980f1113624545028a09141619148c887470dc60d9c831830513ad25460558d0506863422406c8a5110a22ac4a888988f6b4394406430b81460c2a3d9c7b51b861ecc6e7463f888a18fa4c5ce9f04223412133c26704ca166c0c08507103925d60c0881c8ba705cc2e9815492e70f1c238497189ae1f0a439c243049a36e20cac19f032a21ca4b7c57b090d25b6932885092bf25b443a40ff81fe25ba196c95f06590e462af839092df481c44d496d8432243a4b4c04b0b5d2146140885092cb192c34444d19e0a13424b1c0cd046925660788366906f20dc03c49538906121a4a7c59b04d5134669f8311097e1344135494da056121a4a1c17f060e168a4a0c59b04cd008600d8021199124fe0cc8aec876f0edc0bf40d181a20aaa49dc0cd046d24d61e28470925f0aec15c89b4824326bc566812115ad24b64968d850282351a496c143027a378a489c6010bf61f42377c1790ddd21863c380dd109109ce28382728f8f0b0c066906c842f44a41108217125d033606688608cf736ac72982451c6d148629084d6869b1f1c33d83ad069912c62fd82b7096124461a39174921b037c21e486f90de247a311c6310c46172a484c0db0f0d21be48488f884173a64105886f068235ca484c91312a22492483c1c7044923ee6d6839d1b6120de20e883691cb0af47fa48bb8c72357a407cf130aba0344066880f04651426284833c9173413430390d08e77193c2e5446b9f0e11ac39d48b1928e036c4d4450ba3021552284c5090a1508be117826c9113434428a45f58bea130a43fc1a31f9521f662f851490170a04141880a90e30b0c2cb850290df3a646b7486d888e26d2435c4f90a2911ae7c3846b07563c02434c64f0edd18be560894714ae18bc542486786a22eec59a48598a06145242bc64f0c111f4616187d08e5f1cbc7e74853933624044de862f131d1e1e3c3822112e921365b7828d12e113e625384f8909345b4823483b81d62b4a410c041093d02ce24780b28e5f086c4ea827b121d0e261c4872e9013086c4f247fd9c9236a41d78e3c87970f2c17b47f793e20ac451147c99c7a36a41d28e428f4b05d40a946d78ea642fa272c6d7139e13944c24797904244e23c3c975042e264a39dcee5075a3b8239cc59b0b5d097612e847d09451cc672f8e6d068635a2273c4b709ce0bc2384ce411ab60d0c71e46ef82e2054a357c31b0f2d18be0cc862e83fb07f435a44dd8a0a13722fbc4390bed0ade0da82b68597086c16546ab8c864282317c51b1909057e078815e85bf0b7c35545ab83c21aba251c5a10a3e135a237c709089627321d9d08f0e1226ea1b1d093088e1114145898886c3029c03c412d825a0aaa17fd149113e08644ed40ff843e1bba078c3630a26128c07882ff1eca1e42078c0ff08de165c07884a3187209b41b08f050d76) (q (ReplayFast.packedGroup 6 0x2940548c3902de3e348fd81ed03621ed441f826d06be1df41eb834d009a0b2c49687bb0ed604fc41d412d863633f2052c0a5171607e4052d07906da0324052813b19e20e3c24b8495025a054414e85b905260b0c25f850306b2437486d8f9314b904b61b680c920f2029409d8495091e125c678838f100e09bc1b48359053a0fd42e1829313720b0c2548691025a24ec75590a4825b04bc46640a5a0f20db406480a5025a33c40e383f51766170c3f38573060b22dc45f41c781920db483c812d19e2029442b88bd091e22241b681a5019233c483c87e70ae207b41828bb2825b0294064836d20f204b40d88497091e170c1fa81c70883297c0ad41c780da2a3440389b5176618343c08dd10642332a096c2f9014a03241b6907904de125c2478495025a06c40ad8159024a03bc86d849d14f20fbc3f185891abe22f443b895501fa0f7439487230d321da483a84411ec223da096c2f9014a03241b690790db21254247826f038e04b440341c7932e00cc45e88770ed626d43ef8199038e0fbc4aa858b01fa3d141ee80ab0e52273c34c8a94814b0db405288cf03da194c28885b1091e170c3c948cf81920db483c80a519e2194c0f68033052e1fee28882c30b36244c1f540a586da194c0d883690a2202940d2846302b6056409285bb061a1fec07740a586d20d441ac90790a223fb41b68653036209bc0528297092e123c2e183f507e626e4304806d09521a4431585d92422258c1a68bb3119a19ea052c1ed0ca60b0c2cd89750fa209b42ea8497054502868df80a1014a0c4a3dac29708020ffc161859b12261ed41ef863907ad23168ca8e72917334ec0ec8e2890af01444cb8cf0909f172441cc1f909f91e3e3e882968e8310ec585470b8156345a064c70b17160322385c1f9019118a62fd86010c511b560bd835a8d4f46a43a08838874f282c4f78a04841f0e9c107451d83b6079c6734449948228e4224898689b733a40558d58884f23cc4628167119d0fee398862e87d718e43c94315891e0d32018c4c100610b662af83ea82432b6c10d8a62813b437c3d7809c81930b64064812121b616141fa858085b30fec064812121b6145424e851d0a0a0b640d29085062a02ec2478f0e862b25ac54e862e85b303241fd85150a0a436c28e8a79093a437409086d90d4e02a40d380bb06be05bc04b8315055624bc40f862f0f56123c56e842707361b5416c898b0f1d0b6616c842109b61c2a40fc9e91d7d1a9e1fd80c921b6147424e896b125e18be6ae881f1c95071e03689970c1a2ecc8c988bc825b1454282849d21b626946af8f2f025a43340e343fb836a01bc06481210422195c2dc88588723069c8a6421183da0a720e3c49110b10326064829302420a742dc85c307ea0544329848f092e215c4dc825b0bb2071c3c98337097e0d7c1084337a0c63d3c1b441c78526071c4fa821106be0cdc6af421193ea3d940ad917312c907268c183a12355032609086530a22213c06485c3117217ec14b87d1006614442cd82c30ca617ec3e88503039225bc1dc852b14aa357a0e4c5c307fa42044f840c983da06c442781210ca6144424784971372182414d825b0c56176c2ec879307220a4406483ef07f60f5c10881c9107d0fee25490f30d4d032614d83fb133203243c8834d158226a452b82b915e90e4614b83f50c5e0e441a6806d14bf03bc0638158909f07b47d88bad06d11fee4b789b88f3705bc3fd8b368ef7053c3bd42b3a1b643748f48a7906b504861b6816f04de0484159879b0f2224bc61f884e85670db461c816f0fb209bc7c683651f6210140d182b294a30ab4528483b9b4a37446ec8ccb1696366a090c36d02de113c137883b125e048486e849d0efe1b2a41dc36d02de113c1378f8d06ca3ec4159c2b3233e30fc37fc6ff23511b5636a898b150d1b566c08cbd1afe35ec6a984b500360072159ca5f0da9048615981208dab20ec07586d495333ec454bc09902bd0d86023826106c12a4e7d88f050a3a46b410746cf8d9e4182548c02920a52a3608489a501aa0d32545c3a91ba11cc66d7824d0e61273e1298892907f166c3da446588ca056a3dad0fd1efe0314136479b805201b407791fb0196273c23346d9907e01bc14f8bf90f6a1e6a205c17b02e6054a117c29d052e06c40f6924d045d048653f8c2715ae04844d78acd12921b642058e148ff7039407387fa839f43740e74a879c36346475d8e3316963b22412c07b21bd03264f680ef09560324136422f8a3a083c0c0822f074d1ace72b86b3067912fe1618311104a154425f8313095201141514a7795b60af44d84945855a0aec4a24a5d854609b2021c38f039629dc021835a8dab297457a89ae82970b0c36a905506ae11f204fc09f02950c1618280e702b5140e2818fed02fd267e156899e8c3f0a64525425b8c3e096a542c9b514fb262c3b544999fda18e20e4c15b1d563c3c07390a50392126240ac81b1029297e07588388537187414d4a55a09643b2525c3090b39276628d851913b1292615b85f293e31b545eb855b168e17cc28884cf1225233677f91a90a3623324f4cec71b0105461f9829c829f05440a78078919b233415c89e893db001486445638bfe158c8f749c9898e18e21f5cf9508260fac4e449e9937a067483f48cd911a0abc466496593522b0452b896511a9) (ReplayFast.packedGroup 6 0x144c026879f0f4a0db42b691fb166e1ed445a47a59fd21e7e28980e50f3e0db2258c64f096221a23cfc0e503460e623b9c0e50ee6068c20b839888cb119417947738a2603941b6455382fa1e92231c1f912e90eee14b855305390ede67183211c410396072846302b50a6e37c90630a5e1dcc7fe40e581ca141c7888497133905663db8078824b08bc2ba40e58a223cb42318eab139e2734072894f107103962888fff08c6125c0ac8125077605f475589cf0ca6039400180e707fa18c41f6849f076d03967968463092e0564092817d1e1e3aac4e789cd01de0f343cf829b0baa0a8c07249cf892e0fd423190cb005208ca4e6cf2d0da90396072820b0b2a3c5234ac4d117ad0eee329846307760f0434a49c78b8642024a9c5190a36299a328c6510bf614342a1875f12a5256611189b286cb25641b2453f844614fc1d849c581fa41d24dbc28f136d26ce0cb80550c8e0a3c8ea90a68f1702343c582e70d05267e4cf86492285267e51b8643147125b64b6880a933324f487c8846932f35e475083431d5926562d78f14932703c48a7497583e207ec080496f9f9a13da4b2c48f12b2434a36ac5130099029e01d80a68b3b0f7c2ce46b38d661b54152470f8e1e296243cc929043221e23e9c6f906b605ec0b9818114861f4a4b1c79b0bb918ce31981e703b63372496cd1d1d7e0c8476647ad892a1eb23dbc3e30f6d244e5db80f1009906e626081b8920f473c57c44ed97ee13b2218c5bf086113e627e84f91fa621ac2d886388b5318442d44307860e0c5a22ec2b9133d10c67fb8582884310c44c3423b9d3a3aec11d8e82828f10844ca8146883f0d6c03e841f08b91ed630387b48bc336d42f08cc491ef0c4c0018f2a89c313944bc89b309c226c2064d18715fa0322301cbfb1e8114c630185fd08b908e62988238919f3a7413c8dca919b3fd456b441f883e0cf2378c63107d9034e06986f0873303c41cc46f180fa106c37848bf8f0e111c4f3453f89be14fa1ccd1a1017506560ca9145123d0d8622d815a80e301c48a5839884db12ac1b0826c9177078473b433988360ce245cc8b903ce076c67148b7997207846a8489387423a6a447c47508f211ec5724863911e111444941d3856e074a093cf0f024d204615689fa803b12dc00e470b9022218c4c446339a36076470e44eb8c66271c4e68439138911be1d9908f08dd12ee25d84ea8b1b16341a1870a89af05fc26b85dc90c7111c51d485d9d161d2e6b683431d1d15a6236874b0ad1215e23681330efd200e2d88802909f0b0472b82a502f601c23b2c5110ec920fe303887c9077446c7e880ed16cd20e678a820a906f25d40bb482790c637423fdc57b0bf6180452447e3885a111457b47bb887e10cc2258b0a8f6b1444302876e8e5b0a3c396401d80360072354c1df0d5118ce2238632864b04ac192452d8a5a241a3cfc65314891e6e2958a4a8ac714142b1474d80c61e7a2efd0b90e9908b62ef822c8d3f188c34f401d89820072168c2bb05a11e4e141885c886328cc2188a388e471c8c67a478182f206044f2477d8ed2050c0a08d4286c70d8c6c242338b760562093c60d002903964f681270d99005607380e50029034611a80d104651da66e08e91027e35b23a0c97504d10bbe329845505dd1aa62d386a88c631874318472383d239ca36cce5723da3e3234cc7c50555196e34c865a8d87264c7bb43bf8d8639e216cc3bf05b11a6634c8db7048e394a34cc249049636aa335c8bd051221da32dce3b1c9209346d440cd819a08c20cad145032918ce228874088cb3cb4232460d824e01fa2f0c1e11b31171e24c82f280873c6c37c80428b732edc02640bf8b1603f405f83dc87170e2c5578a3e897f001c60084a9188912661fa836c87d7125432d433f804619aa165c3ad151508be0039042826f0f8c1f08836821b04cc21440c99582138456140a58c66054a026c04d1fd207dc026c84f009a02940648cf1045e171c3ff810d034e0d7c1f9866906221544005800d012e006486e86910bb22ccc09b410d814a01340648807021a33c41b2809b06a22ccc6af87cf1349043605287d9009a032411785b9021908be064804d19e20294117835f091e12540d387d902de006402f87b121ba17648bf8d5e845f01340648cf107fe0f9411780a519e2201c200879b05960d941a88d5e85970ffc1ef90d308da0d442f089a4845f02943ec804d01920436678851115260d947f683511175013602685c91072013608680a5009a1f642dc85c710b10436052816f009a03247c68a99021a069c1af80bb012e19a402886ff08c63c3a086c04d0a2216c406480a515321f641b2809b166604347b289e70f0e085c22380db125a12642de410d8192029402687d9153214442d8836501362ccc0b78f8d0c9e07b42e1822f00a20fac3f3879306a6043412685bc845f0d942d88fed06a218e437f8a84838f2a4c5d8404d853a02940b7804d038e032401982cb00a208bc24a8497091e43740ac833f13490b2e02680a50596125c1af80bb21ba466a165c7d90cb60ffc1f28858845f196c0b790dd06ca0cfc04d8b331349071e0528661019205bc0e389a5152601420e3d0251fe1013614e804d014a08bc01982970a22166c61c816f1f1a07b43fd826d0ca6209a026c29d0a222a4c7f682970586166c31c89130192))) (q (q (ReplayFast.packedGroup 6 0x30b4499810d108e18ac0d78c0a840304940c38bf3040219e411e8bee840304940c38bf30496304a0c3c1250456136416086d5194a1ffc54e8bf8824b049407882c3030e24f410d82c3058a09c41418926830f049407880a9055a0a7c5ee8b5b003e2d6c039806f1862061c5938c1904021af433f82b9010d061e61882c102ea05f416281530dfd049615684ed04560a7c092818706360b0c1628f390da6010461d4187858a016a092c2c500b608ac15684ed053e0b040ba817d0636144c0c389a50aa61b340924187830e05d41618c3118b601048378b99047a3074407824b18e113b611584d900de06d416281ff02021f6409d42ad84560a7c1628ca5055a2c7c190805a855b01bc10482ad053e08ac25b84d900de013465285330f3a16ac59542ad853e0b040ba817d058a1b544d2805b05da1b34528422b80de0b0416285fd0456303c5bf8be9041213b40268ca501e22cec05582ad115d13b61638c4a8457194414f8b4f09da0d1c1158c0a8ca313b42fe829f058205d40be82c500b615241768bb30d9a1bfa2fecc6d053e13b45b08347045631a2276c4170fb1006e01a801b096e130419084ec854f123c1534531891e0f141fc896506ae12bc24783c507be0f941848531179618ac17185fd0852119a315c3c50c56181c7be45318a623e3a0c9c64b0325122604a84891fd1182e7bd86d48bd702ac3ba45a98366001c04844e7878a271a181c31d03b20c0c21fd11f13dd10d60788920871302ac0434385913203c44fb433998d612bc63042a39346282a12fc9ff043e2352106c51b0419097630585a8849f093c3b989fb176e013483d805b1c761c2436c845c849f1dcc20b89fb176e2eb40b7804d00b63e3422e8e3a847312dc2f541af887e1f8a090c4a90711020e315808281ff01f419c40f984be097203ac42b00e903de27387da81071594151405b81fe03c41c2805b024208e441691b280b710d407f80f113ea11944c68385047246cc14791b703aa02a432891b50da21b7437086930d8e1d0c35180db057210f48b791c1139603e407b801700b6093c33681af2046467c1f7808310561972368c0ff01e211944c68385047246cc14791b72309194607f80f108ca11344c6443581fe03c4232898d047246dc1a78384847303fc0788385086a19448cf83f501ca46d44c6844d01ba08e403682b9202d08e607f80f1086a19448cf83f513ea144417985b10daa1cec20b84f306be1f6411c4651886a03fc0788465131a111c07f80f1070a0ae41418c268ae715b40b7443581fe03c40d0919f024245541c241a181fe03c409082bb034203fc0788385176e0a0c24e885c8343172407f891303410e16494821b1295068607f80f102420aec32b81a713ea06c41af81a107ea172c3b8876f0c463cac2cb86d10a0e1d243a58650834303fc07883f510f903fe4b580ff0342086453141a192d6297c07fc1a112060e1415d864101fe235421a83f310f2243438744359f020dc443c40ff843203fc52b8a5b086a15cc2e78b7910f10e160d0890307ea20bc7c040ff843203fc5248a6081ff08644b58a6312d603fc2d29057050a067410c8659070a42cc52786dd1e961db42c48f60872b115c1ca482f8342240c1f7870f0b16094c0cc8878834306847c0882f14ce237c24288ea94cf144c4b5482f92d608644178a638a26298a0d0c1a11493292443c41a192d6068452fc51311bd06860d0896b057619542a2918f0a0209c446041a192d606842e6851311be0aec80148eb9f02240c15d8c9710f10e1615885d10bd23e040ce8219050a15bc1c2844b14ae0fbc4754a498506067410c896b0a26298c15d864121661b6c3ab918f203a240c1fa8a568efb393c6ae83471c951da63be87691aea04f46e546318c62292252ec0990a69292e79c81fe895f0d444b24189895e0622499c351166913ee27d8bb7009a24cc6e7466781520db227dcdb70cce07545258cd703b2079c0f18da31bfe373c26584fa8ccf353c5258cd70a6636dc05586671b4600d42a48dff098244746d346679496335c6db80ab01e2199c44d8bb70d36379c18e8dee8ccf36dc0f686668ea712dc0f38c4f0ea617aa52cc3511fc21f12525cdb71fd207dc333c6671b9d24ce6db8667858e376a208c507082219bc12c80110cce18142a5849c8d8b1b1464c835b0c4a403a436c86d08a211144d7486d90da2b5a441c9330432220a4b1c96302c5272653a84f713924372524c5b107fd29165c683a5180d1ede7a082631a7d122e2ad87b684cb122c3784105820a09922c3c5bf0b0d25de30e86250c5a2672328ce8b1cfa08fc75f425780de0b041618bef17f2095c4bb46298ca218a21cbc42d087228ea099c133072d04c60988f8c9487036c8b044b189621452519c35f080127ee0f8871e93e313f47d6810093df00dc18e805a93d307d47f449e58b2e1cea27dc5c909f507e674081f91cf60b1c71c49cf9ffa3d040e3473383e2389480041f9976e38e46528d0103f23a240f38d6b002e02ac7428321096e27940f68e13139e1cca4f2c04d01e2226a0fcc1f90d69273e299804c8f8b058c183451d8a3a2f1a154c7c504c60aa24e6c5090022199a4cec17f05c641440ae497580823ce21d8c2231d620ec2439c8731d2a373a498cd3f071e05123d2c285050624c23cfceab02ed1196232877301ca) (ReplayFast.packedGroup 6 0x4dc0de81d1125629bc424828b127e1b7435b8a5709c601640f541d19f6204dc087cfe9152d026609b8fe90722026409b8fe9166601b40de847107660744110810f1b66256c06d89ba83a303c44ae89bd15fe2be41459132821f0ecc0de8221021e25844728900821f06f4145810e837b04dc4ed8fe9037a0e4450e41bd81323fa459981bd12fa24640cc80f1143e192c2238f6b0e8e1b8c84441bd857225f20d7c28304e224e2052c1a3014904de09b8325037a06ec0e88137064a06bc0f6845703be10f222bc4c31fe110f604c8535095a0e360788514864b2eb409b40a58ae602920d7c137080202648208390826f04dc0d78a6d071a03c4537864b125610f44c780db07e60c9221ec13701e206bc536838d14de24ac0cc8283161a1b6c3ab864b01ca15cc53985f714d6115c3ea83f301ae0c9621e8a68835f0e3407881af125606645378283161a1b843a1910b0c321a144c7832521f50e360d780f114a20ae415d898f21f6068c7e58a91210506be0d7838d131e119415d8a72871b0ae40d7c92b033203c45378ff90dc21d0c0d78a6d1f4e1864342898f14e60c961928a6a835f24ac0cc80f114de3fe436f875d155214641af8a64826f28cc53880f114de295c26f892b136e00cc0d78365092a069c49580f114de295c26f864b051e29945da8a690a322ef452380f105e601342688695080e180c1c68489026d06be4958283035e1944536910b0ee6263a328c92b050613640788a6f0c960d7c0728a65131e14648c28bab0dbd06be4958a7321161b843888743082e03c4537864b035e295c8118a6d06be0fcc5328a6901fa3fbc8b780891666263a0d7c92b14e6422c36d87570dba1db415d828309b203c4537864b14e244fc0d74639989e00dc8a043e7892e0f9a245c055140901be037848a8c6f01bc4bb441180de1042319c06f12c518ae0379136896701bc259418980de0622314c06f0c51188e03789c88c1701bc4ce45fd80de1f122f8c06f13990a6e037829a8bc301bc3d645b580de1d9a183c06f060d16ae03787d2819b01bc06645a980de20a2038c06f00e1168e037881284db01bc13644d780de135a2b3c06f0ec904de0378136814b01bc052456180de1dea16cc06f05b1053e037814e8abf01bc41140f780de03da281c06f0a05155603788588aa701bc49d450980de1422285c06f0a1503e603780f88aa301bc418453d80de1f820b1c06f02c50f9e03783e68a3b01bc3de44f980de1f7a27ac06f0f6113b6037875e808f01bc02344e780de1a5a02fc06f00bd00660378018856b01bc15a42e380de0b8a269c06f0ced120e0378638872701bc1c9440980de102223fc06f0abd11f6037855488ab01bc2a8411b80de046a202c06f08090f260378482866f01bc23f42e180de11f2067c06f019d0b1603782e0830b01bc0c2417f80de05fa03cc06f00f1056603781588587060454142c18a323fbc173870d0eb21c9489d853c855b0884404424d853e07e41268dbd198e0c846df429f8482090c27d429580b62a7433d425d80de18da0c5c6250315096614786c88497143c29282130f0a05ec0df84870f8615843f4423f80de164427a86550a4a172c2aa85a1037e1e1211ec06f0f55077e2bb8a5c83bb01bc24182b703fd076e1a886b883b307547f4806f03ba08fc0f2885503b608f40ec81df05d6075402681b30a1e00142a5854506860d1c67088b924162d9c81984d70fa216c414a423f83b2077c11e81dd03aa33940eb88550c663d9466a824d0482147467f81b3000a0bac026850f0b52395c19e83431a6507660ee81e310aa076428e81d51ef107660ee81e703b208fc6d0824d0c6508f60ee81d5047a079c0ec8f7b1c4508f60ee81d5047a076c7bd8cde847b07547bd8d2483bf077c0ee823d03b632da11eccc303bf35540eec23d03be07540ee88551ef6201430581b3000a39ac9058b6719e2395c54e423d83aa08f47b285e0847b0964125823c84b3077c0ea81dd10aa3dec70381e1116e20141208e01068e139c70541e98ab61ee20eec1e903ba38320efc06f19ee075466c81df10aa096467c81b3116e00147bd8cef0c1601341a1834719e633d42a58545206616d43ef4259847e1784125c24d100908fe0ea8f64847b33e445d8e0e8403141c1af911702bd01961008ccb004e374411f823d0402332c01380650496095c413424b80de0804665802700ca1b543da86071bb20efc28886050bfe092c6e88dab0c721f440b1847d1286168c6e984d306360cdc02d425784b20d4c22a83648497144c032c2011996009c6e88065047f375c1a38d4480cb01bc11e8dd90402332c0138dd11b56209c283849d0a6603c42a2854b00ca36946cd81db041208fc6e9804114b108fe82e8238847b01bc1008ccb03f6152427c422b8a0e438a100cbb71ba236ac6a28827068e375c25789651ba63ec418e805a835f09742f84187832e3f9483a417d8942130a0bac99306d904965ce83c8821b1cb42b3895680df2edc0928b4f045601bc092818717e6077c26c81b502ea05f408687ff03fe06bc60986791eca054c12b410d824a061c5f982c3021a1d220d7c29f003e04940c38bf3045612dc037823f0d522fbc3aa8b1b164e1bb452282f0821b04941008b8d024a08ac26c8b23008241bc012818717e60b0c6b08f150c463cdc1e68465186a)) (q (ReplayFast.packedGroup 6 0x423b847908ea127482685e90bf618046408c570286114c1cd81d7016e02e423284b283af0db41b480e506a6058c4d540c187aa000203dc00100f62d0c06083d516d106b6000847708ea2b3445a841505c50306000807b16860f3406080ff8a7a21f2060c0c1000201ec5a183cd0c0e17ec3008b7b06820e745b98b770a0e43bc86781630a560cec232911a8183000403d8b43079a11ec23a80c1219e156c1f081ad0c0e17ec3008b7b02fe0d0414c8b73104a2b8407f849702b106b603d8b430002433c1ef8b6d079a11d42c38b4717020fcc18d8abe8183000403d8b43079a03045b98507018606b42fd860114aa0d4c30541ad800201ec5a183cd01ef14f424e40c3800211ec23c8475107e123c30385450a92152c2338ae101aa2bba060c00100f62d0c1e6847b08f211d4193834116f620fc24786071efa15142a4854b08ce2b84577850501a901ee03d839b00020ee45bb837d0e321cd40608b7b08ee11d45b1814108a617a4120824716ae2d742e180d8818301ec1e2800080f7000403d8b810b0e16fc314407b81822dec03d8b6d00fa2da41d580e280fb44b4000407b81822dec000807b07420eac5bb8b690ab60f7c7a482f480f701ec58a80c116f6000403e912d16d101f619080c280f703045bd82f716d20eac17b8b6908f611d41a08b7310ce0d4403d807d07ce2b82061c47b15620d041a88b72818300040608b8916d1030606083a516ee430c00040c1800203045b480c316da181c2c38b8101c70c6c069c1d701c5030e298800081832e24000401f88f611e483e401d88f611e4463401987be0d44189888f01a6125c00c4013868e3282000cbb7002606b407b80c30686000462182c718c1000600e80c301ee00040608343068e007c0f180130406096c63781f906723172101cc4d03f2080a12dc2490001007606180f7035a00040608343068e078c0098cb1189232840f285a70a0e007464a835104b621a4401851484b711ec23c847515ce2b8c1f78aea840712bc61e40c3835a004c06141e3802606b406181ad018203dc009854908ee11e423a81e30c46259424785b70b8a3ec42aa890707e2116458141e386860d1c2a48c491942127420b825b03122ce426481e3192903de0098b5d035a0b1c5b1401d86361b5c16e4013818206b4000804d0a66143c07b85450a92152c0098b6916f62e041a08b73003a329458a401d88f61d4c00e8b6d20322d22009c0f10a6611ec23a8013190e32041a28c7b0406329459880ab063e31dc1a881db11c60fbc4704203840602ac6528b30840703c423d847511b20d74469401389720d1c1a1801f196232840b2837b002632ac3748ca508fe198c59c848703ce12ea0b2c31b064232546518b3881ef10ac026850f0daa09bc30a847702ca11d407b85490a961514247842b04de18540b2847908ea0d9406a885b160d03560b18633082a177420980d481ef123c42d8b0a81ab135416740c1800206b406080f70daa03541cd847518ae123c2338e57128d03de0d680010182030a06ac001035a03041cd8c81073e31fc1d68b9f01962da41a28c7b01ee0134061cc37058e315a060c3a901862dec1d483a319560304065839b0686328406a80f78a8a152c07b40d58686328406a8c950196013462481e30aea2ce20f1c1e3015610fc13440d587be076a061c3a30736030c5bb841116e60bb45a683310e0a1c0435f86f3040608245a482e516da0b741348b8113d22c52061c3a30736030c632841106863182061c3a3075e0e6c06a80f1009a0d0c1328c9f188e030c24e426588220b1c62140d5873611dc23c847505da0d0c06a850708222e9c014848f12ca12bc5668ac9066a099206ac47908ea327c24780d506da05d456485630a1e152c0b141ad800206b45a88bb717fa0b6c1cd83a9075e0e8c6068b8f1812123c4b28029019610441b68175013e152c16c835a85b7007c1a18c05068e303424784af06da300c2a48c1103f30c6c00981d79e860b720d6cb51035a30145db834317f906b6078849d176e01345fe8bf501860d1c60640c38a0e181412b85ff09061f443d340c187520ebc5d44001970a0c946538bb7191a0d1c6598001095e326a043c3651fc2124427a4001976e32341a38cb305b60c9465381d7167a005c01b82690df61a045f581ad00e600041d98c15195a02ac06080c3010e13ec0fc813921f90ece1da8410864b0d0c5db8c8c83af2e140eb8ca7004e0d0c64641d783ae0b5e905835100f601f41f3836483af326c6528c5100ba305423d847917b2075c01c8bea84d311ec23c8037063a0c02041c625010609a2167cbd70b550b0642886bb10150a2e1e88552847703c449e8a89108d081e250825c83d70bb411d41df83a20c4422a81291ee9074600c8312811f2124047820703a106f6228885a834306f409b8bb30a26077c0de8137176622cc4958197051629b41ae81a114ca0154046828303d50a2e5399155125506f649582830379088607e82c083d704640f541bd826e22cc495819703be06f416786dd0d26088414541bd837a0a2e0758a6c837b06f436e8693026e22cc49581df0443295c4e281eb87e629a20dec137116624ac0cb82d71ea219045368a7301ca06f20efca71026e22cc52b892b03be256453741df8a2629c409b88b31256065c13b8a72837b0ae44c7413781e2) (ReplayFast.packedGroup 6 0xd1c1a18dcb1b8e01f46e2831b2082016a132c265004e0db46e189111a8509960138dc30a1e2d4c6a183470686372c6e3854b0a8a437c819835d0c6205fa12dc17b083d038606f80e111fd020e12d826504de020c2a585451e2a098e69f81c30f6d029e13781b103de2652041c2690a920d7432c825b04ca09bc2878545010607fc0d88f150e8a166c3e881c322fe098c3a040838a8a143c137826501e209a41ae81a50cb2096c5a98f1520b2166c23987d1014e41bc041848f097909a612d83fe84cb202c12dc65504de1524232850f0ede14f41e683c502b50906146828f124908ee0bb88508407070408241fd81fa065c02a878a83f310642f841f58b62120a0f8c6710e3622920f4c03b007a15820c6c4c501e213dc0f283650b92105c61c816f176e079428b84d901e2149c1a9852f06ae1014315818d0a2a3e340f8805b03d2082c21586a70f4507a60f285c901e2105c0b78c39080a063428b862d09b207a4078899883e303c420b816f06a630e4202818d0b922edc0f285170c5a1364384823b03d327ec13541e5834e0d7c262841701e245348c441e3801625a20ebc445145d07364a3842d088a25320e4c2bb141506b62e587710b2e07320b6c1ed071d021e2a480f1010e292a0b2c17f0bba14220b1c863088e1144479413d87da0d6416140e38446221a069c4970351030e142890a800300040b640c180021a72043c04103fd01ee01e906e803f072447d9182803b0bd4080401987720812009ca9d24c624ba000c01f091e01ec00e83470032030c00e8ba9010e000464a80e3082e32c2000c01f092a004c00083510082127c874866909ea11f41f78adf0bb215fa043c0c317520064009801d00022ce404381e919560df438b86f304d20b5c64a40879672030c5d4801900260074624808719620c8438a80d30806325480c8bd0810f000459c801d05d601ec23d85bf13e2118c0f884f717a2303426480ab0606325200cc013003a03041d583a51956006464a80871962000418d855b181a016c29480f79f624772043c01d01820eac1d28cab010e0002060c0c3003a01ec1a38ba88033006400940878ab60e6c91440138182004a039c5bf0a9218a44b7401f803a11dc23a801f159a0bb423b8475003e2bcc23b8475003e2b3400e807b068e01cc23b847508f6007c5748351003a00041e2847708ea11e4581800107022a3c64a831b063a32c459c83f103fa2c244b3827f189101ce00f80f70025007e00f80730002181c49a401f80e6007403d8475003e03c40b18087027a26ba0b1c07b01e2007423a88d9027b0d1c00981650a9232c2043c08500f5007e039801d000211e423a8365010e270c4d7801305da0ccc1a9801f137606b428a87fb0c65021e043801d00f60d1c6354087818601ec09e8143175101ce061815b0002181c310800106ca007422d81e3107e152c15a852300e6021c06a40f7803a000423b8475159a0bb48f940c381ee0d940eb80f70186004c000801d0c0e3e3c238816303c6430c21483090d89058e061800102c60f4c009416388ee11d407b8af3003a0bb45664013803a01ec1a1801281ef030c00e807b06860d1c2478ca0818700041e680010a0e06b406180f70ab63e6c1e084190836058c1a9851f234e29e40028465107503de000850701ee06b6300854b0a2903de00e8001018607941a981ad03c6141c07b85fb02c5078e23c847503c62b2207bc0f7000107962838a550a7a14520d6c50700020d7428a86530bf605740bf40c3891e00041e9896506a6007428380c305da06b20f1c47908ea0bb457741d7879a000207fc5070cde00441de40738c0e0f142a385430b7e168a00ec001225a000400e8c8700e6152400f407380f603040f18c80803b0304640807b003a03fc33e8bfd18ae2f940a1807303ae2cc465282c7186d075e00b838881ff32043328001079a0ee45cf81d718fd00760608c81003a01ec07f8b31063e31dc16b81e281ff000407f8c7703ea21f45fe86d5186e07940fc805d178907e623d847900722f920fac0010a2614f207fc0010082208407f86010bf60c1c1f2817e83af0e841be40c18002181c06090db209a29e4043c505010d030600082b50c0e1702043c607078a0b8c2bf407d86a20104043401d803a01ec23d847708f211d403e8ac715922acc1af88d7010a055c4d5407d803a01f45cf807b000211ec23b847908ea03040fa8c81027e269c4d789ad06be0d741a28c7b0666127430085d903ad07d624780c108ea01f400e8b9f00f626bc09e8c568183007403e8b9f08ee11d4060848f159a116c55f847501be2522060c07d00f611ec23a8c81018207e40fa8ab683f301f4640801d00f611ec23b81a502aa04ac55a81f586a2078e1a28c7a8183007423d8477018203940d2815502f604ac55a835d0565030600e84bd000211ec23b8475159a2adc277812b02aa05cc2ac8299094e0d6c37883b908021064171401d80f6000400e83d51526016c5fe401d800200741ea8c76803b000406081e3003a07e42a48c7b003f141c24e904d0bf618041e490ef23d229541a984ec803b11ec23c801d003e0c045e28b31005e07d47c841e38182321c16e86f70e6e1bec33a81f918f6078c59880371eca07545ea8bfc83f31bd4381833117c9078e00081e3056a144c02e85810b22128a0f1c5070046)))) (q (q (ReplayFast.packedGroup 6 0x3b6057870b01da23e41fa826d110a043c14789790fea0a7a076c0af0e16114449282cf05b502be215819b057a11340908815143a0ae448f80ed114a144c51b82231ff61b84343848b015d03b60788a370c96247c0c780ed07e2289c07e916e81db03c451b864b123e043c19580ed026a24dc16986dd0dbe1db43ae8a0509be427a076c0ed1f1a04dc49b8c92826f0dbc1c183db144d048615e843b089a10ac0ed8fe901e204845188a1f04020bda090c35f01e204841fa83f3026e064e4ff808f141a246450c8093044104867f4835f01e2043c0c9808f04020fbc09084df05ee24745088a25051e42ea17bd0e107720bba090ca0300b6048452e419383261e5c17e89fc8327043c26f853b0ec61b8c405819283b70af4226851303b6227c0428a1f13fe246402a82830761076e15e851303b60fbc48d83f5021e0ce42c5837683b70af41f781db14020b3e1fa8379021d076e15e842b089a10ec28982cf00d60fd408784fd051e0a741f782ef225a0ee420381db21c10b3e50d8a0311460b3c2898a30859f24744ac83f5021d0af60cd8983057a25f42198981059e01b447c8a430bb225f4329897905da3fa417b87f506be0fcc179897b08aa444c4bf42f785e63332167c979057a066c4c188f912fa0bb408782cf00d61fd44be8a4300da15c427d912d19990b3e08780f1130a13847f489b707221e1a15ec19b130623e415e810f12f20b3c07883ef051e2614270835f12fe190c5da897a853f065c087829f226a26141ae897a859f043c4bc888511f20a3c29f851313090af60cd83f513050a7e3218533032e01542728f3a833710ac223881b102e144c47c819b0bb226144bc91190dca261408784e5051e1aaa136c3ef12fd09164c88fe8847708ec40541e1853e0914032418b8c36062a00dc1e10035091e123887283c7000c0f140998132068212cc19904b100fe1dc803e841f03c417b4203895215a20f4c26d0b2901ee79786b280e311fc038406f84de25b201fc18100dd008e65283cb004635843f2906f00f62d4c02081e921960f3401f850f055e020c37883ff0e8a2d9c105403f9fd232943f2846520de00fc86583cd008208bc01183cb082e083c15e820324c6126478a82cf00b62a7471d42cf978622f45af8304857b08c41678472855f143c2a48802830f1a6c0ec401d803a021e5db8100803b1524283801d067a148c078806b010e0d74318854b09ad0076078800516a600720b4c2e3100504e6428826f0f3d043e1578a39027228f408788f50436069c4f18fe92299043e0c38169021d061e1578a39021e039415c8986821f290415d810e82d304e451e82af147203944c38ffb0dc21a1c491816911521fcc0574169827228f41578a3901ca261c1af90051429043e5048139147a192c1578a39021e248c0cc82d50dbe1d74890853b0a32061c50a835f115104e61578a390272261c0728a41124603c4454819d057a020c7f48f6d0dba1a4c50487f3138a28ac1f78a2105e60bb414e8d04827304e4289816912450abe1578343067622a4078810e8677248c1578a4106861e244c342af8686261c2428513055e0cec47a8e5708420ae47d9433b855e3fa40b78f8c855f27e41a18987023e1214289899f055e111c19d837e86871194520834312460a0c3464343868628f447a821b13c60d167f486608687119452082bd0106463a15ec2bb148105a60878a41130e03c40a688a8821f248c52089870c82043c224834e821f29040b488a906be05a44548a3d057a2bd408789e282d305a451e418789be0d0c19c80e5054602a447a816b85060154937816b030d0d0e26f8a39067202a447a828301d50ce619c89208677248c06d89868673248c26f8914866b24844538055140d0cce141890a866311f42c2432587f20ff418fc6570f1904f609e83fe86270d4c0b243078b2613c42904303987205da180c5970b5d0bde292852322950bae078804d04690b96881815a85bb243c808891685b70fbc51641e9878e07a216cc4cf231109962fd826484af144c5e78235820618142ff8607056608d42ff86050566040c23286070a221ed412b84831f8e3c5482c80330cb50ace0c682b284af166c78a410382061444303825708be0f1c318848305b2016c32d42d98a5e0d92153c06d006e0384458428d9f62016a12bc2570c0a181c15342578c0a17fc1e48081020609742a1824e820718142ff82d9051a144c16c89652206123c1b682db0c5a095c1ab829907fe40c4203810302f21d347f442db89060db416c840107fe0fa422c83c307ca101c93991ed0aa10b663da85ff091e09740c68174814b15b405b844f01490b3e30e86250c5a421420442478492091c27d42c78ae647ea13cc8cf04f2224a161c549099613da15ad14700da0192159c25d051b0f2404042359016279442841d7872e075c51a42318462225411a427fa37228ec2258a1c84d3212c3e0407d82f6174a01bc269006e440c6e14037806e15246a1807d19920d0c6e3828d049e127201bcdcd1b520acc03e8cc91a8609a405581e70686371c283904d056a315401b827e856b09a4175839b08223082159cd4300fa332413485331b5202ac0f383430d5e37142578dc6851b09a418e827f895e3712134cbb71a86372c1a38dc284cb18040bf407d804e370c20b8dcd04ca02dc7f48da91a86) (q (ReplayFast.packedGroup 6 0x15448c401b8a1e144c1b2805106a215142a5880701e21dac4c589b508da035429889730f9e3ff449681d9020209bc2c6880d005a078441e84d3084e39fc73e8e11003633ea07dc0f50a8a0d7428780fb23ba016c6ae8e4b068e123c72740fb8c5e016c3c2848f01f6060c108820a81f703c41fa853d00da200c03281ed01c2097a07ac35d12ca26d402882d714f9039e5db88068123217c31b8f13012211cc09840e381c604b467f40e3863a0c8474340df84de402206ec65709e616dc2b385548137260c15f88a5123e00ac08940898112026c50f892101ba422c36e86930506037c19a811681bb28fc23289851242026c15c82b4819f191c14290488137026c044836c813700ac04d8089066a033a04dc46108be026a067cfe9019d026e04d8984819f0fd4426829d1a19026e51f8089114e05344904089886a033c50f809b130a037404483ef021e0de451440dd946e00ac04d89850c9a0d3c21a409b88ca03744fb80cf143e026c0d1906b1fd205bc599815501ce150204dca3f0ba219040678a1f086a0664230845b146e28c4091840f1426026c7f48b3281bb033c50f9257078e21fa067c435019e28dc044810f01ba03941b88a3e81bb10d40678a370112043c323898500560d3a067c4350506033c21a408981120fd41f98fe91452287c503843506be123c50982fb00560bb406e8fcf09a234b476981111e5a37aa06ecea511ee3a72067c44322b626142328a3e81133fa4137843503320d7c1f98a29019e281c21a80fd1426038c4c280dd022a1a3c173808902bd038e21a84650e3a28fa067c3f5143d0326071889081833c2c529821911a102fe1fa865710fa172a05dc03320b23c5204cc5110ace12c4112409380f2033c099405f81e2242410b400f81e22a4c17c800f124227840cc809906be069c2688a1313d6024c80887130dc6030408e81d100be0fcc86e810f08ca1a447b98258813303c4549800f12423fa41c7917b146e193478f873f0e4a00ac05d8fcf13d602645db8a3f046a20d205dc0f1124245ec17c8d3f145203f41ee90ad0b12043c0f19202801f2a4c06482f9152602fc0cc8fe9071e03c410d800f09a234fc04d835f13ba279c07e904f0b1209ac0b880ba801f086c17c8a93017e3fa4078872f13aa03ec07a89e72046003c39f80d70e4a1db4806837313ba043c1f8879110c103d6078917b06be27647ae810f07e6195c188869f08aa17ec86e40c985f202fc0cc838f01920d7c4ec84d110a241fa064c0bf019206644ef851b0b3241fa064c19920461ab47b780eb0c1e1cfc087827b0c2e1c944ea81771a7e03d41ee89dc817f03c448782170a362aa43b087430e220b741af891f0056445204cc02b01e22484054825122661a342c783850f0e035c43f408f8efe269436584eb1af90236263808080ef01dc00184be80fb114431e4075848e0efa034c7eb034100ae0578465015e10ac04c806904fe069403e812b00ea112c4558925033a023c1c58fe906ba020c0158a0b142e0bb402a808d1a0a04640a88a2c811f2494455812b034a00ac505806b05da02fa03ac07d015e01a413f80991232227c064810f00ea26cc4ff407580d202bc13f809900fa0324196889f1232288c04782ff1fd2395c1ae82f30a4a1fdc4ff8a0d00aa1a2c8ee80748193288c320889f12320fcc50c89ff01fa0154064808f072a020c3fb8faa819327fc1f98a19113e24640fe8a0d06ba05ac50f40bf80aa33ba03ec06900fa288c2198a3480fb112c21c8a1a80d30264064844500d21904452819d06ce0484308807d017d048603480c9088a0d9c04c864100fa03240348099088a0d9c452819d0d42085442240bf84a6043a03ec8a507e2281448f8599144e01548af40698192026403e80bf07ea043c090813510ea01a40ce82d10c2641fa090c10f114e0fbc6888a28817f0fd4405407d815e032404c83ef017e020c03e40bf87ea465a03ec35d07de0fd4087863b00fa21d444e88a10332449c17d8729017e1b8c2f682d280fb02bc1f783f5021e10e403e8d11123501f6215835d07de0fd4087863b032e015403e8a0f065217b4477407d80aa0fbc1fa810f0c7606948a98a25025626cc10c89dd1cae27cc1588fab01ea01f403c40c9813222ac06483f5124a043c1208121147e0fbc1ae8a0b145a454c50b412187ea043c4928959141503260eb8a3b01920a0c49240c9987e395c40840998132075c057842b0241026607881370282026409c844b019104e607882a2813304dc21580af034603c404c8fe907e6288c5058a2d06be10cc1768a17146a0bec095802b03a2437402686610b5204e474b4141826e03c40a0810f07e60d7c04c8a23147e282c5168a170c960bb417d851906461bf43ad853681330d7c1f9813701e2112c04c8193143d050609b80f10b4a05042258099143e2464047832d0a3614e20a0c137085602bc5118241086628d40958a0b0b4a068c07882ed09fa00ac0b0413781e202bc1fa810f026e28fc49282a3136e0d141564137815e0fd4087842b01e210e409b882d067104de1fa810f024218d448e4121825647ea076c0d702ad02be057870b024203b422888f9026b0fd40cc8277021d03b6057870b024203b40788989147e2494325818f05b60fd4087858b04820a8c715814121ad03b60768121815e26844be84511445) (ReplayFast.packedGroup 6 0xd4430680150b860fea018c5b901e2002c00d8005036216ec5db800d0d9a05cc0b8803507e207b483181f70a920d741e785c30a4608f42c8854b08ca16843e185dd062e0b841ad8327008a00c454e8295029e1df2022c05b00a21f9c0e689471f7a1cf438383490486038a01ac5b90a9600142a4835d03da0ffc14b879b02961682018c01b00623cb41724031800a07dc2dc8549001a33c41a880e71abe0f1c1e28730805b0a3400281f70b72006c287854b0a920d74291800b08ca03c41378031005a006c005800d078e049a016c5b90a4600141ae854b0036143c005846501e209bc205835b05f217f401a824b0252062c184802d054a089c15d82c91106011447686cf1191011610c8055149a3c0c53d40358b72152c291800b0a1e006c205835b0bfa00340ad83c50a9211943d4824c806301442fe85cd079e00d2006c5b90036143c2a580050a920d74291800b08ca03c40ea826f0a7a00340ad8f0f1d5600a48378d6101de27b42dd83cf066e0fe431886f1017a1734905830b08461f0c6af814703da03cc02d803112a200d653e807680631eec37586c305da0edc00b80351dae00c471a400d81aa119a005c5b90a8a16e4026800d052e164432a80450146002a022c0030036013414b836512ca06941fa84408017002c2dc80050a920d6c5b38313038a135a006c04d003616e4652804b08ca0a5c863865500e201642dc80f10036013414b85910caa3294025800d04620114079804900060bd400584650a920d94291830d02fe05942d085cd0bba153402b805b002618ba02bd26308ca09bc02b8807039a23140a7873080af0f3c931846500ae10ac0a7824d00ef1dac2c6826880af11940ad814701ae2a144a281cd128e163c1db8fd500ae230a038c3f3020e0d92026c0030b72006c2878ca50016001414881c109561fb40268071020e0c3c2d083650b7219642a282e080e31194016865900b30d740d2874503bd0136006800307763c3c339840a803700140f6801b0b7203c4014804d0352061402c80e9041e0d941ac85f9018a157c06385910caa3cb428985490a4225c40474059809a006c01485b901e2143c00281a9222235040748297030a0314065859b103a070c09e4057898234f41b184db096a0c8410482df1a61013600285b90a1e006c014835d01e201b41fa8497222235040748297018e166c04d81e8803716e428780050a92015c2a5854500360fd41f7807101420a5c07c809a803700140fb85b90a8a013411e85cd01e2001418c85c300ae16441b2854b0a2609bc00d892f10da2edc03d85a100ee016c42d88cc803716e42a280570a2601342e1823d176e01642f2846d00360f5a02cc5b90a26152402c401b976e16e40788005009a06a402b83f105221ddc00d409b8b3606ec3f840718b7215142a5850f0f1e013424b805707de123c2dc835d0a96144c2a284f901e2189404d8bb703a20f5c20e807081371894026848f0b7215142a58057000a15245db81ed0a3a128a026cbb70b720d942a585130a8a13e402b850f000a152431883ff00f61684026829680f705fc2b282030a39006e2dc85450a96144c2a4801b109e269203bc1bf20c501664d2801a80af016403d85b90a2614f42a2854b05e600142a491f1062a11fc2d0809b00ae0ff41ef859d03e601da04dc0e115ba13ea03dc0590b72144c29e85450a960bcc2c8817f09360d340fc8a8d120a0b2c40f40598b7215142a5851301e20014137807b0b220a4418c817f0b9a016447481bd111901662dc8513021203c418c85b90a2609bc02c89a9138224044cd864100aa405202cc26f037a16e404282f30a2615241378ac512c2015406d8059015901ee2dc851301e209bc04d807b158a26a456e82a0813723a444688e715020a8203dc5b90a26042417980050a9201ec23781f701e901ee2dc854b0a260424002826f01d6026c089808501f6033c0d082a100f5044e4e082e9033a47da07dc109010a09d2075c5b90a2600144df8b0103220214320878315e22a8412581a0813716e428980050ade2704323808515e2033c0d0807b823e092c5514057891e015a03cc15d04c901de23587e70b7a0ebc1d6921b0fce1fbc2de404d8952070c30f40058b72152402685131fd20014247829d1ef20fd4179806d151a03ea026c005034a123c14e83f5088200a40ad4005800a01341b640059ef601340d9800506ca3ec47b2806b02ea1ad4149809b02da01dc03d8078813701340d980050a1e026c19e854b02ea0a4c3e885cd0b360f3c00183651f623d9403585130d6a09bc0ec81d7022a08b43e1861f022e0d9c7de873f0e8e1a4c37180eb02260722075c95f01d5044e026851304de044c4e290b31459045e61381f10c5d04562a583650a1e144c2f38f75022a052c18b409b8a960134287817505261f442e6859b0366001c0028f6500d6144c35a826f1e963cf403c81d90fda1bbc4d2809a80f3152c28781750fa2166c1b28fb102da098412d811506aa40cc03c815b03510456289835b0816269400d805b0c5d044e3c988aa813706541d3886f013600ac7c1880d0226262206ac0d507f101360788f7b009904467f48cf080b335346a3831b0682352416b8d4a80af152c1b2849b08d2143402b80d507ed00262eb85d500121dc202bc50d03e9014e029811100b2015c43d4111913e))) (q (q (ReplayFast.packedGroup 6 0x6342e2807306063d942ef8074801f01340028bb7001a30e401c800f0e56202c42882c10476016402b90fd0d3616f402f8ff113a214b42fa400f801a003c54c8044801f00e4007800503b23d9402b8f9f006d011601c800f000a00fc0788057008a022448a8a051f3e192401b86a5005217e48888a011e82072a022c039001e00340b780050fba0114497400f800a2edc0068407030e003a01cc00d02de00145db803f01e207fc02b8a9900c200e4203901900a22ec201cc061001a2a640028057176e016c71d8039125d018601f8365001a001402b81ff02de2edc078806103861a640288353093a0d442b3814507fd014600281ff03861a640d8805106ea17cc0474061801a001402b81ff02de2edc01f80f11e2a12c425385110a0e40ac0474039846a00e202cc77919e1003e0028bb7001a003a026c059007e03c463a80610b8a155402c803f07f201840788431031a09747f88005176e00242ed8365126245ec93888510099018601f8c7500b20014030873b0aee099414c836480c30164002806300c2186c198877080c703c453c406180c63fc4030400f801e101a030c03f07f200140068f6502de1e4415589a512620194428806080c73fc401f83f9000a2edc00680f103fe12740d8878102de0aac03184cd038618ac0474063807e03c45d8927280c3001401f80f114fe002c034821b112d016601f840080af068c01f800d073101461b5807e807f03c402b803f03ca03740068005007e01b461c80f1092a0acc04684dd01bd00fe1af800d00ae057c04b8095000a018402c80f103fe2edc0d88f05080e123c24a8825007e0144163806316e23c5426f81c306ea17cc4e9406385b2178c1fa80990a16161202bc05710a203c403184fd001a001432b81e50a0213741814063976e015c030835f001a03c4031884d00e2080401f407189be138c087406380ae001402c835f001a03c41f983f510a2165c192806304ca0b641814057800a0d7c5db805680db2edc025406180b2016c5db806080c721ac05f4061801a08041974059834e00348a640338b6e1552006c0051fd202dc05c800d014a139a006c00d0066105c3b88fe9016e02e403a8799019a003420b84c30ee21f2c7f4806301e2017424e8836806700147f4805908ca00cc03180b701722edc0c2846505d60524018803880b3017402c829700b200cc5db80611e2a1c22030c0f1093901667f480f100c602dc05c838d000a436c28287c704ce1e6411b40339fd2018403180b7017203c40028bb700b200cc038805d00ee437486d838d093a0c5c28292730f3201b42a9826680ef02e40028fe9176e018403180b705d604c401c8f150f8e099c3e6840880e301747f48417000a2edc030806301e234fc0368f1506ca00e43cd80a50206127442b406d86be3c5402b4059800a3fc47d880bb00af259401c403f92ca051a006c03f01e20034444403f81e2003401ac51514f21414171400d9fd2018403180b7017203c423284e7001a15f42bb8f2b000a430401f813114ba154c01a8149003e01741338852806b00342bb80b701723fa403180610262154c20b80050c9e03c401a926510e212c201ac00d0aee29747f4805b016e02e403180610262154c002857d21823cac2328039006a06bc22681ea807f15dc2be803f01250036006857b016e02e47f4806300c204c42a9800504ae0bd401c87fb04ce3c52006cfe900c63cac8288005218a160c2ae805d001a00e202acbb7002e040c24e8a79091e49ca026c017020608aa025c549002e040c31190db0a2a141410340178416141c01180390096005c2a490e30ee60da41a887a102160d1c68287a302863ec42f58578802f012c01180170c8a1e52025c039041615e4025836906a60d54109805a809715e4105854501ee016a01cc5790416141c88b80f10046057c1008a9916660d2c1a9835100b61e84203810b21c60d1c45f81891d2e38bc0ea84cb09e6385c1ff83d90071008e1058507004603c405c80b7082e3fa4030806310321544025835306be1454318846504ca1cec20083ff00364242025c0230416141c7f48061082e018c40c855101720b5c0268e3d06ca43b486f85071fd2018403188190aa202dc05c80f10096015402b85d90939015e24a85e10fa21eba02ac0f10c4e00cc8c0842507ea0562025c04b21d90136876842f00aa016c025cff120b2189c04e83e30849008e1058c8304160d4402684170096008c02ac40d068e20cc75240238416141c5a9833d009a012c1b68745085e008c3b489b10446222a026c20b00ba0072025cc831d3a0db45a98507067a35bc71e8023006e055c09f8fb10191005e1058e9d1ade341400b8055009604042a28e3d203202ac203804d23ba016a02acd6f1a0a005c10585070152445c0af804d9a0a3a7c1a583511d2e101c31c81e71c79012e682850706d214547458e3d1f6211940a185ea80930a041418918808b3e3422e4035850609c447e403181860a24199402d81b24344006401b8052061200ac279006d00364a08f14801701b43eb8036800b006c0028365034a25940068029001608ca006c01b000a25940ad4005806a002c2dc8523003600142a48bb703da06c400685bb0d9a05cc018822506a2183400a8361005a006c5db800d001616e400281b10b761b340b985230a9200d40f68031044a) (ReplayFast.packedGroup 6 0x17cc2cf8007046e176c7c681dd056e05e45f140078b3e001c00881b3038616ba01bc9cf005900be002802d1762001401682631ff900b600081fe803f006c00f40278036007c012cfb1002b006c00a400d801a014a010c00d0631007e006813a8033003444d4015801a0da2000c0270002008400a800d086e006c012806700d62d4c02e801906da01040fd8bc3004a0fd478a80a7005a0dd42cf85f28033003403581fb004200540128067008200e411780011aca10dc5e1805d0122041400c801f035d0066006843700ba00940338001045e01ac00a8041004207ec04881051786006401183f31e290006013800d0046000400a806b03f6123c7398e5d068e359a000c021002a003421b801b004a019c020806b03f62d4c02e80371c7e399400083010b8e00e47308e550752008c1fa81ae8003003400d836d004a00340338041086e005401b8e3f1e2a0174012800d00ce010421b8015006e38fc0218e65005217bc24b82c5023a000401d835b0a0e0132000c00d004a019c020801500ba382426081ab096a10dc71f85a7003600f4017806b03aa013c833804504aa34fc122804d0372162427f8f290d621d4427489530c960a1c0ce895710862b9c25280fd0a9e0002022d007050e0432021c025001a019c0208437002a00dc71f800d086e0094033803d00ba18b48044039801a006c5e7403780420c6c00a800d086e009c71e8e5f0492392a014c00d11010086006801b06da00dc0068437004a2d4c02e802106020054033803b007a0fcc3a4802907ea069417990cb058a0f4409581b707261f22014c05d001a10dc0128b5300420c040144037801a10dc0128b5300ba00841808465004600a63a483f5054d008e006801b06d90086006801b06da003421b8183004e123c00b4013802638ea00ac00d0036017483d800d086e006c0128067007a08bc02e8877002a119439380c901b600dc36981770cd500560068437003601ac43b802500ce08bc5a9805d060a00842478497058a008c36988ad005222f41fa833f07e60bcc00a8bb28053059c8c680c102520322011c00d10ee00ec01e8025009e34fc0828177048a0dd44aa866b117a162414580fd0c7615bc18c90988043003421b801b004a019c01e805d11e219340108d3f02ee0ffa010c00d10ee013c3698f031159002e00d800b15b6252c002803f05060aec71d400b804603944a5800500420a0c0054021804200341b6402187ea2b6401089b112960fbc1bc8aca8043252c0108acf01ca2b6c2e783f515b210e42b78b788043008c1fa802300422b6c07289b112960fbc565837915b1008601183ef159600841fa894b15b218ec07e803f051e03b409240218042252a011c667001a236a010c03f1362066432085e914ee0b54370800d00fa236a00ac7b3040a005200dc5130046148c025801b06b606041ae854b0a9200142878631004200a404f80cb070e494c1e6876e8043008c291854b01e20d742878631176e0014025801b06b605cc051818102f615240108a4b008a054c01c876f126a082c02e81b1108e1d2404f80b5008d00e61ad8181206220e2018cf15002d008600d8023000a2edc7f481010086148c025835b02e605ec37c835d0a9615240a98021126a06b405940218046148c025801b06b605cc0bd81531fd22edc1ae854901e20084088804702c6087c0574021807e357a00ec0850061006e028802306aa0d74078808301a6006c00e803f125e21b401c8064803b012c028801d176e1524432401d800a008c01081ef003901460118bb70042141c1ae854b0a92148c1a5804b01e214cc002801d00a2101c5a98631002e40cc0bf405183aa00fc71e8e471c7e08e43a8865f189e07bc67540219fd215240258bb7004204440028841080d00865db850700460d742a4852301e2001401f805102d21dc42e6856b00aa3d940108083126a21b439140559136282c502819f0c7d01465db8f650f2e0086011803f0a920d2c025800519d638f47238e3f004212dc627865f0dce0bc400b87fd01fe1f22023c48d1dde0c8490d402380462edc023805100aa2edc02585491081015602582cc80a3011c01f8083176e01446ae8e4b068e259472740518a2624ba023cbb70046143c0028101009615242a2854b06ca101c01f8e3d085e124c38482731b223f8402387d103a5008e0028027004615142a5805d00a20014078850f004a013478a40518096001418382af08fa1682026cb530e71008e4b28022809703c4002804b1e0a2edc4ba81008097012c02e804b1fd215240788041000a292a025c005009615240ff804b09aa3e4c29181c70a960112025c00500960e3c043404b8a460014050906306123c6c2a587b6807f0034002805b007e3ec41b2403f809600fc395848f176e005a025d07900b500fe02d85250a26001482c823f04fa013401f804b0cb20d7427c91dd00a201542308bb70415015654e827d1c5a1202028c00515ba0bcc4cb404b80b6001411f851320b2013402587be809b016c2a5824a809709f454e8c3e808b001428787f90452253a01fc8c111ba232c0b388de807324bc7d991f4801f012c203400d801e063401c8ff1000a0034078873318721c8401f85110b6a13cc2648f1500a900fe07890dd01e21274006805702de2edc01f8699011d00e600780f10e3e2edc006800513e2)) (q (ReplayFast.packedGroup 4 0x1e2005c02d003e04440ec800b12f2006400e868913ad001e1fe8003800a001c0018073005e00cc0078f1520b21e94014801b043a022c0728021001a02c434186c1004d003e002800708be005a003d12d0007117c3298005176e0fd40198003005a26e40e1803080072edc1618013082e1d3c00281b100063c5400780108007001c001403388be202c14e8016804f08340da802c8037006c5b8401d803646da009c01b1fed003600e802880130014006802f0c9e00240098608801b008c1fa82f300460fd4013802f00723fa4232812f000a01240068cea805f16cc00a85ad04c900ae00d85028027001412b40118036093a001c00504cd000601180030022005400d800507d6123c24b90dd176e02040098001093a145453c81ff1f621414017835b006a05ec78782a9134a219401f862e80272edc2478005002d000e00a8fb10022008c00d84fd0006043c002801f091e222401588008007004400a801b03aa13f40ec81b31f62000c0e74011804600dc32b8013003600145db90db00661dc418f800101a207fc0378010806f0fcc32b8013003600147e28ffd21b600cc0be8771063e125c01ac0150036127414d835b02f6046a009c01b0069004600080050026101c8728a930021004e01f80128067006c0194011800a00dc00f4007800a) (ReplayFast.packedGroup 2 0x8c000848f0006005400585f3061200240034003801a00140048003001e180c1fe400f8012000c17980050061002e006800305e6001401280090ca6039425485d5002626e42ab847d0ab600ac1fe860307da472c00280090015003600a85d905de00341a991990531003617780030a22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26288 : (runProg 6 (evenMask 217) (s26288,get4 s26288 0) p26288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26288 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4368,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),(R Z5271 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6366 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u118 Z3214 118),(R Z7307 u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4749 u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5508,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6555,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R Z7587 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z550 79),(R Z4914 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1787,Z5852,Z1787,Z1787⟩,⟨(R u49 Z2719 49),Z6817,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,Z7850,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z751 79),Z5068,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2108,(R Z6091 u70 70),Z2108,Z2108⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z6991 u70 70) u94 94),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4504,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1200 32),Z5296,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2342,Z6410,Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z7358,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4778,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1470 u31 31),Z5691,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2516 49),Z6615,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3455,Z7651,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z622 15),(R Z4934 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1834,(R Z5974 u88 88),Z1834,Z1834⟩,⟨(R u127 Z2837 127),Z6842,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3713⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5134,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2143,Z6132,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7065,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4640,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1294 26),Z5312,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2360,Z6462,Z2360,Z2360⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7504 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4828 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5771 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6727 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7701 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z690,(R Z4998 u76 76),Z690,Z690⟩,⟨(R u38 Z1929 38),(R Z6030 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2885 u40 40) u54 54),(R (R Z6887 u70 70) u88 88),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,Z3761⟩,⟨⟨Z951,Z5177,Z951,Z951⟩,⟨Z2172,(R Z6252 u94 94),Z2172,Z2172⟩,⟨Z3112,(R Z7107 u94 94),Z3112,Z3112⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z173,Z4700,Z173,Z173⟩,⟨Z1375,(R Z5471 u100 100),Z1375,Z1375⟩,⟨Z2387,(R Z6503 u94 94),Z2387,Z2387⟩,⟨Z3319,(R Z7535 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z478 26),Z4876,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5819,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z6771,Z2665,Z2665⟩,⟨Z3618,Z7763,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z727 15),(R Z5041 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2066 104),(R (R Z6058 u70 70) u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),(R (R Z6951 u70 70) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩,⟨⟨Z980,Z5219,Z980,Z980⟩,⟨(R u108 Z2218 108),(R (R Z6308 u85 85) u94 94),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),Z7131,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4444,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,(R Z5275 u100 100),Z1130,Z1130⟩,⟨Z2313,(R Z6379 u88 88),Z2313,Z2313⟩,⟨(R Z3226 u94 94),(R Z7311 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z300,Z4756,Z300,Z300⟩,⟨(R u26 Z1410 26),(R Z5615 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2477 u44 44),Z6560,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z557 79),(R Z4918 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,Z5864,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6821,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3680⟩,⟨⟨(R u79 Z755 79),Z5072,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2115,Z6106,Z2115,Z2115⟩,⟨Z3018,(R Z7000 u70 70),Z3018,Z3018⟩,Z3882⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4564 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u26 Z1236 26),Z5300,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z7392,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z353,Z4782,Z353,Z353⟩,⟨(R Z1496 u94 94),Z5702,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),Z6628,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,Z7659,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4956 u76 76) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1873 38),Z5984,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2847 127),Z6848,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3724⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5150 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2153,Z6155,Z2153,Z2153⟩,⟨Z3093,(R Z7083 u88 88),Z3093,Z3093⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4652,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1301 26),Z5439,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2364,Z6479,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7511 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4837,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1621 32),(R Z5775 u100 100),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2623 113),Z6736,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3569,(R Z7727 u94 94),Z3569,Z3569⟩⟩,⟨⟨Z695,(R (R Z5017 u76 76) u100 100),Z695,Z695⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R Z6039 u70 70),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u118 (R u104 Z2897 104) 118),(R Z6892 u70 70),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,Z3765⟩,⟨⟨Z963,Z5187,Z963,Z963⟩,⟨(R u108 Z2176 108),Z6260,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3117 108),Z7112,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4716,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1390,Z5488,Z1390,Z1390⟩,⟨(R Z2396 u102 102),(R Z6518 u94 94),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3327,(R Z7542 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4888,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5828,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,(R Z6789 u85 85),Z2669,Z2669⟩,⟨Z3633,Z7773,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z732 15),(R Z5050 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6063 u70 70),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2961,(R (R Z6958 u70 70) u88 88),Z2961,Z2961⟩,Z3858⟩,⟨⟨Z990,(R Z5237 u100 100),Z990,Z990⟩,⟨(R u108 Z2225 108),(R Z6338 u85 85),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3177,Z7137,Z3177,Z3177⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5287,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2326,(R Z6391 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z7321 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4765,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1429,Z5647,Z1429,Z1429⟩,⟨(R u104 Z2494 104),Z6572,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3433,(R Z7639 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z579,(R Z4924 u76 76),Z579,Z579⟩,⟨(R Z1812 u100 100),Z5870,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6828,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3686⟩,⟨⟨(R u15 Z760 15),Z5098,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2130,(R Z6116 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R Z7015 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3942⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4576 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5304,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2352,(R Z6450 u94 94),Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R Z7431 u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4803 u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1504 32),(R Z5761 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2537 113),Z6691,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7677,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z658 79),(R Z4964 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1897,Z5991,Z1897,Z1897⟩,⟨Z2855,Z6859,Z2855,Z2855⟩,Z3739⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5154 u100 100),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R Z2157 u44 44),(R Z6234 u85 85),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3097 u44 44),(R Z7089 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨Z156,Z4668,Z156,Z156⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5447,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u38 Z2368 38),Z6491,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3292 127),(R (R Z7519 u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4846,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5781 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6742,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,Z7735,Z3579,Z3579⟩⟩,⟨⟨Z710,(R Z5029 u76 76),Z710,Z710⟩,⟨(R u104 Z2004 104),(R (R Z6047 u70 70) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),(R (R Z6918 u70 70) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3793⟩,⟨⟨(R Z967 u81 81),Z5191,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2180,Z6279,Z2180,Z2180⟩,⟨(R u63 Z3128 63),(R Z7118 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4732,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5492,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2400 u102 102),(R Z6530 u94 94),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3353,(R Z7556 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z510 u90 90),Z4898,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1736,Z5841,Z1736,Z1736⟩,⟨Z2678,(R Z6797 u88 88),Z2678,Z2678⟩,⟨Z3642,Z7793,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z743 79),(R Z5054 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2084,(R Z6070 u70 70),Z2084,Z2084⟩,⟨(R u26 Z2981 26),(R Z6973 u70 70),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3863⟩,⟨⟨(R u82 Z1000 82),Z5251,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 Z2271 108),(R Z6352 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3199 u54 54),Z7146,(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1190 32),Z5292,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2338,Z6402,Z2338,Z2338⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7340,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4772,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5668 u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6590,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩,⟨⟨(R Z590 u44 44),(R Z4930 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1817,Z5960,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z6835 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5117 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2135,(R Z6126 u94 94),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z7054 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4624,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1287 u81 81),Z5308,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u38 Z2356 38),Z6456,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3263 127),(R Z7500 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4809,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5766 u100 100),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2549 49),(R (R Z6717 u70 70) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7689 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z671,(R Z4984 u76 76),Z671,Z671⟩,⟨(R Z1919 u102 102),Z6015,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u54 54),Z6873,(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3756⟩,⟨⟨Z941,Z5173,Z941,Z941⟩,⟨(R u108 Z2165 108),Z6244,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),Z7095,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨Z161,Z4684,Z161,Z161⟩,⟨(R Z1364 u31 31),(R Z5467 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2380,(R Z6496 u94 94),Z2380,Z2380⟩,⟨(R u127 Z3298 127),(R Z7525 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4864 u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1659,(R Z5786 u100 100),Z1659,Z1659⟩,⟨Z2647,(R Z6765 u88 88),Z2647,Z2647⟩,⟨Z3614,Z7745,Z3614,Z3614⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5037 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z2010 104),(R Z6052 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),(R (R Z6942 u70 70) u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3826⟩,⟨⟨Z976,Z5214,Z976,Z976⟩,⟨Z2189,Z6291,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7125 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4741 u76 76) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1399 32),Z5504,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6536,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3373,(R Z7567 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z517 15),(R Z4904 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨(R (R Z2696 u100 100) u114 114),(R Z6805 u88 88),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3649,Z7814,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z747 79),(R Z5063 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2095,(R Z6080 u70 70),Z2095,Z2095⟩,⟨Z2994,(R Z6981 u70 70),Z2994,Z2994⟩,Z3873⟩,⟨⟨(R u82 Z1011 82),Z5256,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6358 u88 88) u94 94),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3203 u54 54),Z7162,(R Z3203 u54 54),(R Z3203 u54 54)⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4424,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z5272 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2300,(R Z6367 u88 88),Z2300,Z2300⟩,⟨Z3215,(R Z7308 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u38 Z256 38),(R Z4750 u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5595,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6556,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,Z7593,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z551 79),(R Z4915 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1788,Z5853,Z1788,Z1788⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6818 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3665⟩,⟨⟨(R u79 Z752 79),Z5069,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2110,(R Z6092 u70 70),Z2110,Z2110⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6995 u70 70),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4508,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1202 32),Z5297,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2343,Z6412,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7359,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4779,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1492,Z5692,Z1492,Z1492⟩,⟨(R u49 Z2517 49),Z6616,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3456,Z7654,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z634 15),(R Z4935 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5978,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2840 127),Z6844,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩,⟨⟨(R u79 Z786 79),Z5135,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2144,Z6136,Z2144,Z2144⟩,⟨Z3068,Z7067,Z3068,Z3068⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4643,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1295 26),Z5431,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2361,Z6463,Z2361,Z2361⟩,⟨(R u63 Z3269 63),(R Z7506 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4832,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5772 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6728 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,(R Z7702 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z691,(R Z4999 u76 76),Z691,Z691⟩,⟨(R u38 Z1931 38),(R Z6031 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 Z2886 118),(R Z6889 u70 70),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3762⟩,⟨⟨Z952,Z5179,Z952,Z952⟩,⟨(R u108 Z2173 108),Z6254,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3113 108),Z7108,(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z179,Z4704,Z179,Z179⟩,⟨Z1382,(R Z5472 u100 100),Z1382,Z1382⟩,⟨Z2390,(R Z6504 u94 94),Z2390,Z2390⟩,⟨Z3320,(R Z7536 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z481,Z4879,Z481,Z481⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5821,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2666,Z6775,Z2666,Z2666⟩,⟨Z3619,Z7765,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z728 15),(R Z5043 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2076 104),(R (R Z6059 u70 70) u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2955 113),(R (R Z6953 u70 70) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3832⟩,⟨⟨Z987,Z5220,Z987,Z987⟩,⟨(R u108 Z2219 108),(R Z6310 u85 85),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),Z7133,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,(R Z5276 u100 100),Z1135,Z1135⟩,⟨Z2314,(R Z6386 u88 88),Z2314,Z2314⟩,⟨(R u63 Z3232 63),(R Z7316 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4758 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1411 32),(R Z5616 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2478 u40 40),Z6566,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3412,(R Z7633 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z562 u76 76),(R Z4919 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1809,Z5865,Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6823,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩,⟨⟨(R u79 Z757 79),Z5090,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2116,Z6108,Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R Z7001 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4567 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,Z5301,Z1254,Z1254⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨(R u127 Z3256 127),Z7396,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z365,Z4783,Z365,Z365⟩,⟨(R (R Z1497 u85 85) u94 94),Z5704,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2532 113),Z6659,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7663,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z648 79),(R Z4959 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1874 38),(R Z5986 u94 94),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2849 127),Z6850,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5151 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2154,Z6156,Z2154,Z2154⟩,⟨(R Z3094 u44 44),(R (R Z7084 u88 88) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1304 26),Z5440,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u38 Z2365 38),Z6482,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7512 u88 88) u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4839 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1623 32),(R Z5776 u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2624 113),(R Z6737 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z7729 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z696,(R (R Z5018 u76 76) u100 100),Z696,Z696⟩,⟨Z1977,(R Z6040 u70 70),Z1977,Z1977⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z6893 u70 70),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3767⟩,⟨⟨(R Z964 u81 81),Z5188,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 Z2177 108),Z6264,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3119,Z7114,Z3119,Z3119⟩,Z4132⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4720,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1392,Z5489,Z1392,Z1392⟩,⟨Z2397,(R Z6519 u94 94),Z2397,Z2397⟩,⟨Z3335,(R Z7543 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z507 u76 76),Z4891,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨Z2670,(R Z6794 u88 88),Z2670,Z2670⟩,⟨Z3637,Z7783,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z735 15),(R Z5051 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6064 u70 70),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2965,(R Z6970 u70 70),Z2965,Z2965⟩,Z3859⟩,⟨⟨(R Z996 u18 18),Z5244,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2229,(R Z6347 u85 85),Z2229,Z2229⟩,⟨Z3184,Z7141,Z3184,Z3184⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4468,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1179 u85 85) u88 88),Z5289,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2327,(R Z6398 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z7331,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4767,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5649,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u104 Z2495 104),Z6580,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3434,(R Z7640 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z586,(R Z4925 u76 76),Z586,Z586⟩,⟨(R Z1813 u100 100),Z5871,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6829 u94 94),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3688⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5099,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2131,Z6120,Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R Z7023 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4580 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5305,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u38 Z2353 38),(R Z6452 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3260 127),(R (R Z7440 u85 85) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4806,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1506 26),(R Z5762 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6699,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3501,Z7682,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z659 79),(R Z4965 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,Z5992,Z1911,Z1911⟩,⟨Z2859,Z6860,Z2859,Z2859⟩,Z3741⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5155 u100 100),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z2162 u44 44),(R Z6236 u85 85),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3100 108),(R Z7091 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨Z158,Z4672,Z158,Z158⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5451,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2371,Z6492,Z2371,Z2371⟩,⟨(R u127 Z3293 127),(R (R Z7521 u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4860 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5783 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2635 113),Z6744,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z7737,Z3589,Z3589⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5032 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u104 Z2006 104),(R (R Z6048 u70 70) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2921 49),(R (R Z6921 u70 70) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩,⟨⟨(R Z969 u81 81),Z5192,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2181,Z6280,Z2181,Z2181⟩,⟨(R u63 Z3140 63),(R Z7119 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4733 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1396 26),Z5493,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2401,(R Z6532 u94 94),Z2401,Z2401⟩,⟨Z3357,(R Z7561 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4900,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5843,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2682,(R Z6798 u88 88),Z2682,Z2682⟩,⟨Z3644,Z7795,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z744 79),(R Z5055 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2086,(R Z6071 u70 70),Z2086,Z2086⟩,⟨(R u26 Z2984 26),(R Z6974 u70 70),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3864⟩,⟨⟨Z1004,Z5252,Z1004,Z1004⟩,⟨(R u108 Z2274 108),(R Z6354 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3200,Z7148,Z3200,Z3200⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4492,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1191 32),Z5293,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z7349 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4774 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5670 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2510 49),Z6599,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩,⟨⟨(R Z591 u44 44),(R Z4931 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1821,Z5966,Z1821,Z1821⟩,⟨(R u63 Z2815 63),(R Z6836 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨(R u15 Z765 15),Z5120,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2136,(R Z6128 u94 94),Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R Z7057 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4628,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1289 26),Z5309,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u38 Z2357 38),Z6458,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3265 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4810,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5768 u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2594,(R Z6719 u70 70),Z2594,Z2594⟩,⟨Z3519,(R Z7693 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z680,(R Z4987 u76 76),Z680,Z680⟩,⟨(R Z1920 u102 102),Z6018,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6878,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,Z3758⟩,⟨⟨Z948,Z5174,Z948,Z948⟩,⟨(R u108 Z2166 108),Z6246,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3109 108),(R Z7096 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z164,Z4688,Z164,Z164⟩,⟨(R Z1366 u31 31),(R Z5468 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2381,(R Z6498 u94 94),Z2381,Z2381⟩,⟨(R Z3316 u96 96),(R Z7527 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4865 u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5787 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6767,Z2652,Z2652⟩,⟨Z3615,Z7755,Z3615,Z3615⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5038 u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2029,(R Z6054 u70 70),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3828⟩,⟨⟨Z977,Z5215,Z977,Z977⟩,⟨(R Z2212 u44 44),Z6292,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7127 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4744 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1400 32),Z5505,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6539,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z518 15),(R Z4906 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1770,Z5849,Z1770,Z1770⟩,⟨(R (R Z2697 u100 100) u114 114),(R Z6807 u94 94),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3651,Z7837,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z748 79),Z5065,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2104,(R Z6087 u70 70),Z2104,Z2104⟩,⟨Z2997,(R (R Z6982 u70 70) u94 94),Z2997,Z2997⟩,Z3874⟩,⟨⟨(R u82 Z1012 82),Z5257,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6362 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u118 Z3208 118),Z7167,(R u118 Z3208 118),(R u118 Z3208 118)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4432 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R Z5273 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2302,(R Z6371 u88 88),Z2302,Z2302⟩,⟨(R u118 Z3217 118),(R (R Z7309 u88 88) u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u38 Z262 38),Z4751,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5610 u100 100),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2454,Z6558,Z2454,Z2454⟩,⟨Z3395,Z7596,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z555 79),(R Z4916 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1789,Z5857,Z1789,Z1789⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6819,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3670⟩,⟨⟨(R u79 Z753 79),Z5070,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2112,(R Z6099 u70 70),Z2112,Z2112⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6997 u70 70),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,Z3880⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4512,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1205 u22 22),Z5298,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2344,Z6414,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7361,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4780,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5700,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2524 49),Z6620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7656,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z645 79),(R Z4936 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5980,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z6845,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3719⟩,⟨⟨(R u79 Z788 79),Z5137,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2145,Z6140,Z2145,Z2145⟩,⟨Z3071,(R (R Z7071 u85 85) u94 94),Z3071,Z3071⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1298 26),(R Z5433 u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2362 38),Z6470,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3270 63),(R Z7508 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4834,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5773 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6734 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3564,(R Z7708 u94 94),Z3564,Z3564⟩⟩,⟨⟨Z692,(R Z5001 u76 76),Z692,Z692⟩,⟨(R u38 Z1933 38),(R Z6032 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R (R Z6890 u70 70) u94 94),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3763⟩,⟨⟨Z953,Z5183,Z953,Z953⟩,⟨(R u108 Z2174 108),Z6255,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3114 108),Z7109,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4708,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1388,Z5481,Z1388,Z1388⟩,⟨Z2393,(R Z6511 u94 94),Z2393,Z2393⟩,⟨Z3324,(R Z7538 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z492,Z4886,Z492,Z492⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5824,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,Z6776,Z2667,Z2667⟩,⟨Z3620,Z7767,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z730 15),(R Z5044 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z6060 u70 70) u94 94),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2956 113),(R (R Z6955 u70 70) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩,⟨⟨Z988,Z5221,Z988,Z988⟩,⟨(R u108 Z2223 108),(R Z6311 u85 85),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),Z7134,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u31 31),Z5285,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2318,(R Z6387 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z7317 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4761,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1412 32),Z5630,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6567,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3420,(R Z7634 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z567,(R Z4920 u76 76),Z567,Z567⟩,⟨Z1810,Z5868,Z1810,Z1810⟩,⟨(R u118 Z2781 118),Z6825,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3683⟩,⟨⟨Z758,(R Z5092 u100 100),Z758,Z758⟩,⟨Z2122,(R Z6114 u88 88),Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z7012 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4568 u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1274,Z5302,Z1274,Z1274⟩,⟨(R u38 Z2350 38),Z6438,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3257 127),(R (R Z7423 u85 85) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4800,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5705,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2534 113),Z6671,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7666,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z656 79),(R Z4962 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1875 38),(R Z5988 u94 94),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2850 127),Z6852,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5152 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2155,Z6158,Z2155,Z2155⟩,⟨(R Z3095 u44 44),(R Z7085 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4048⟩⟩,⟨⟨⟨Z139,Z4660,Z139,Z139⟩,⟨(R u26 Z1307 26),Z5442,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2366 38),Z6483,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7514 u88 88) u94 94),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1624 32),(R Z5779 u100 100),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2632 113),Z6738,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z7731 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z697,(R (R Z5019 u76 76) u100 100),Z697,Z697⟩,⟨(R Z2001 u40 40),(R (R Z6043 u70 70) u85 85),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R Z6898 u70 70),Z2912,Z2912⟩,Z3773⟩,⟨⟨(R Z965 u81 81),Z5189,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 Z2178 108),Z6272,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3124,Z7115,Z3124,Z3124⟩,Z4140⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4724,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1393,Z5490,Z1393,Z1393⟩,⟨(R Z2398 u102 102),(R Z6522 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3351,(R Z7545 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4893,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u38 Z1723 38),Z5835,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2671,(R (R Z6795 u88 88) u94 94),Z2671,Z2671⟩,⟨Z3639,Z7786,Z3639,Z3639⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5052 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6067 u70 70),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2977,(R (R Z6971 u70 70) u94 94),Z2977,Z2977⟩,Z3860⟩,⟨⟨(R u82 Z998 82),Z5245,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2241,(R Z6348 u85 85),Z2241,Z2241⟩,⟨Z3196,Z7142,Z3196,Z3196⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4476 u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1180 u88 88),Z5290,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2329,(R Z6399 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z7332 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4769,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5650,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6587,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3436,(R Z7642 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4927 u76 76) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1814 u100 100),(R Z5955 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z6830 u94 94),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3697⟩,⟨⟨(R u15 Z762 15),Z5100,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2133,Z6122,Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R Z7031 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4584 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5306,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2354,Z6454,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7449 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4807,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 Z1507 26),(R Z5763 u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2543 49),(R Z6713 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,Z7684,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4981 u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,Z5994,Z1912,Z1912⟩,⟨Z2866,Z6870,Z2866,Z2866⟩,Z3745⟩,⟨⟨Z917,(R Z5156 u100 100),Z917,Z917⟩,⟨(R u108 Z2163 108),(R Z6238 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3101,(R Z7092 u88 88),Z3101,Z3101⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z159,Z4676,Z159,Z159⟩,⟨Z1341,Z5453,Z1341,Z1341⟩,⟨Z2377,(R Z6494 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3295 127),(R Z7522 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4861 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5784 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2636 113),Z6745,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,Z7740,Z3593,Z3593⟩⟩,⟨⟨(R Z719 u70 70),(R Z5033 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u104 Z2007 104),(R Z6050 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),(R Z6929 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩,⟨⟨Z970,Z5209,Z970,Z970⟩,⟨Z2182,Z6282,Z2182,Z2182⟩,⟨(R u127 Z3151 127),(R Z7120 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4734 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1397 26),Z5496,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6534,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R Z7563 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z512,Z4901,Z512,Z512⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5845,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2691,(R Z6802 u88 88),Z2691,Z2691⟩,⟨Z3645,Z7804,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z745 79),Z5058,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2087,(R Z6072 u70 70),Z2087,Z2087⟩,⟨Z2986,(R Z6978 u70 70),Z2986,Z2986⟩,Z3866⟩,⟨⟨Z1006,Z5254,Z1006,Z1006⟩,⟨(R u108 Z2280 108),(R Z6355 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3201 u54 54),Z7151,(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,Z5294,Z1192,Z1192⟩,⟨Z2340,(R Z6406 u94 94),Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z7350 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4776,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5671 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2514 49),Z6600,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7648,Z3452,Z3452⟩⟩,⟨⟨Z618,(R Z4932 u76 76),Z618,Z618⟩,⟨Z1822,Z5968,Z1822,Z1822⟩,⟨(R u63 Z2826 63),(R Z6838 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3708⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5124,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2141,Z6130,Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z7058,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1291 26),Z5310,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2358,Z6459,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z7502 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨(R u32 Z1516 32),(R Z5769 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2596 49),(R (R Z6720 u70 70) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3524,(R Z7694 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z688,(R Z4988 u76 76),Z688,Z688⟩,⟨(R Z1922 u102 102),Z6027,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2883 u40 40) u54 54),Z6880,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,Z3759⟩,⟨⟨Z949,Z5175,Z949,Z949⟩,⟨Z2168,Z6248,Z2168,Z2168⟩,⟨Z3110,Z7097,Z3110,Z3110⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z165,Z4692,Z165,Z165⟩,⟨Z1369,(R Z5469 u100 100),Z1369,Z1369⟩,⟨Z2384,(R Z6499 u94 94),Z2384,Z2384⟩,⟨Z3317,(R Z7528 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z472,(R Z4866 u100 100),Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5788 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2656,(R Z6768 u94 94),Z2656,Z2656⟩,⟨Z3616,Z7756,Z3616,Z3616⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5039 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 Z2064 104),(R Z6055 u70 70),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩,⟨⟨Z978,Z5216,Z978,Z978⟩,⟨(R Z2214 u44 44),(R Z6302 u85 85),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z7128,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4747 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1401 32),Z5506,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6540,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3376,(R Z7578 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z519 15),(R Z4908 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1782,Z5850,Z1782,Z1782⟩,⟨(R (R Z2699 u100 100) u114 114),Z6809,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3654,Z7839,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z749 79),Z5066,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2105,(R Z6088 u70 70),Z2105,Z2105⟩,⟨Z3003,(R (R Z6988 u70 70) u94 94),Z3003,Z3003⟩,Z3875⟩,⟨⟨Z1016,(R Z5269 u100 100),Z1016,Z1016⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6363 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3209,Z7169,Z3209,Z3209⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4440,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5274 u100 100),Z1129,Z1129⟩,⟨Z2312,(R Z6378 u88 88),Z2312,Z2312⟩,⟨(R u118 Z3220 118),(R Z7310 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R Z268 u22 22),Z4753,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1408 26),(R Z5613 u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6559,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3397,Z7602,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z556 79),(R Z4917 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1791,Z5859,Z1791,Z1791⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6820,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3672⟩,⟨⟨(R u79 Z754 79),Z5071,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2113,(R Z6100 u70 70),Z2113,Z2113⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6998 u70 70),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4560 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,Z5299,Z1235,Z1235⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7387,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z349,Z4781,Z349,Z349⟩,⟨(R (R Z1495 u85 85) u94 94),Z5701,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2530 113),Z6627,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7657,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z646 79),(R Z4953 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6847,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3722⟩,⟨⟨(R u79 Z793 79),(R Z5149 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2146,Z6147,Z2146,Z2146⟩,⟨Z3086,(R Z7081 u85 85),Z3086,Z3086⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1300 26),Z5436,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u38 Z2363 38),Z6471,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7509 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4835,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1617 32),(R Z5774 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2622 113),Z6735,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3566,(R Z7711 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z694,(R (R Z5014 u76 76) u100 100),Z694,Z694⟩,⟨(R u38 Z1942 38),(R Z6038 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 Z2896 118),(R Z6891 u70 70),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3764⟩,⟨⟨Z961,Z5186,Z961,Z961⟩,⟨(R u108 Z2175 108),Z6256,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3116 108),Z7110,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4712,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1389,Z5486,Z1389,Z1389⟩,⟨(R Z2395 u102 102),(R Z6512 u94 94),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3325,(R Z7540 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z503,Z4887,Z503,Z503⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5826,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z6778,Z2668,Z2668⟩,⟨Z3632,Z7772,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z731 15),(R Z5047 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6062 u70 70),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z6956 u70 70) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩,⟨⟨Z989,Z5235,Z989,Z989⟩,⟨(R u108 Z2224 108),(R Z6316 u85 85),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,Z7136,Z3175,Z3175⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1176 u85 85) u88 88),Z5286,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2319,(R Z6390 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R Z7319 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4764,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 Z1413 32),Z5643,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6568,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3432,(R Z7635 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z576,(R Z4922 u76 76),Z576,Z576⟩,⟨Z1811,Z5869,Z1811,Z1811⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6826,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3684⟩,⟨⟨(R u15 Z759 15),Z5095,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2125,(R Z6115 u88 88),Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z7013 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3934 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4572 u100 100),Z88,Z88⟩,⟨Z1277,Z5303,Z1277,Z1277⟩,⟨Z2351,Z6448,Z2351,Z2351⟩,⟨(R u127 Z3258 127),(R Z7424 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4801,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u32 Z1503 32),Z5706,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2535 113),Z6672,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,Z7674,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z657 79),(R Z4963 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1880 38),Z5990,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2852 127),Z6855,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5153 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2156,Z6168,Z2156,Z2156⟩,⟨(R Z3096 u44 44),(R Z7087 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z141,Z4664,Z141,Z141⟩,⟨(R u26 (R Z1309 u18 18) 26),(R Z5444 u100 100),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2367,Z6490,Z2367,Z2367⟩,⟨(R u127 Z3291 127),(R (R Z7518 u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5780 u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6739,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,Z7733,Z3578,Z3578⟩⟩,⟨⟨Z704,(R (R Z5020 u76 76) u100 100),Z704,Z704⟩,⟨(R Z2002 u40 40),(R (R Z6046 u70 70) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6900 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3774⟩,⟨⟨(R Z966 u81 81),Z5190,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2179,Z6278,Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z7117,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨Z194,Z4728,Z194,Z194⟩,⟨Z1394,Z5491,Z1394,Z1394⟩,⟨(R Z2399 u102 102),(R Z6523 u94 94),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3352,(R Z7553 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4895,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u38 Z1729 38),Z5839,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2673,(R Z6796 u88 88),Z2673,Z2673⟩,⟨Z3641,Z7791,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z742 79),(R Z5053 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,(R Z6068 u70 70),Z2083,Z2083⟩,⟨(R u26 Z2978 26),(R Z6972 u70 70),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3861⟩,⟨⟨(R u82 Z999 82),(R Z5248 u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u108 Z2269 108),(R Z6350 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3198 u54 54),Z7144,(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4484,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1187 32),Z5291,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2330,(R Z6400 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z7333,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4771,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5665 u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6588,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3437,Z7643,Z3437,Z3437⟩⟩,⟨⟨(R Z589 u44 44),(R Z4929 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1815 u100 100),(R Z5956 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,(R Z6831 u94 94),Z2806,Z2806⟩,Z3699⟩,⟨⟨(R u15 Z763 15),Z5101,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2134,Z6124,Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R Z7033 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4588 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5307,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2355,Z6455,Z2355,Z2355⟩,⟨(R u127 Z3262 127),(R (R Z7490 u88 88) u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4808,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1510,(R Z5764 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z6715 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R Z7688 u94 94),Z3510,Z3510⟩⟩,⟨⟨Z669,(R Z4983 u76 76),Z669,Z669⟩,⟨(R Z1918 u102 102),Z5996,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6871,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3746⟩,⟨⟨Z940,Z5165,Z940,Z940⟩,⟨(R u108 Z2164 108),Z6242,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3105 108),(R Z7094 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z160,Z4680,Z160,Z160⟩,⟨Z1343,(R Z5466 u100 100),Z1343,Z1343⟩,⟨Z2378,(R Z6495 u94 94),Z2378,Z2378⟩,⟨(R u127 Z3296 127),(R Z7523 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z459,(R Z4862 u100 100),Z459,Z459⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5785 u100 100),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2645,Z6747,Z2645,Z2645⟩,⟨Z3613,Z7744,Z3613,Z3613⟩⟩,⟨⟨(R Z720 u94 94),(R Z5034 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z2009 104),(R Z6051 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩,⟨⟨Z975,(R Z5212 u100 100),Z975,Z975⟩,⟨Z2187,Z6290,Z2187,Z2187⟩,⟨(R u127 Z3152 127),(R Z7124 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4736 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1398 26),Z5503,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6535,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R Z7565 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z513 15),Z4902,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5846,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6803 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3647,Z7812,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z746 79),Z5060,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2090,(R Z6079 u70 70),Z2090,Z2090⟩,⟨Z2992,(R Z6979 u70 70),Z2992,Z2992⟩,Z3868⟩,⟨⟨(R u82 Z1010 82),Z5255,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6356 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3202 u54 54),Z7159,(R Z3202 u54 54),(R Z3202 u54 54)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1199 32),Z5295,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2341,(R Z6408 u94 94),Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z7356,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4777,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z5686,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6607,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,Z7649,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z621 15),(R Z4933 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1828,(R Z5970 u85 85),Z1828,Z1828⟩,⟨(R u127 Z2834 127),Z6840,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3710⟩,⟨⟨(R u15 Z767 15),(R Z5128 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2142,Z6131,Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z7062,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4636,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1292 26),Z5311,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u38 Z2359 38),Z6460,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3267 63),(R Z7503 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4812,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1519 26),(R Z5770 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2597 49),(R Z6723 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,(R Z7696 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z689,(R Z4989 u76 76),Z689,Z689⟩,⟨Z1923,Z6028,Z1923,Z1923⟩,⟨(R Z2884 u40 40),Z6882,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3760⟩,⟨⟨Z950,Z5176,Z950,Z950⟩,⟨Z2169,(R Z6250 u94 94),Z2169,Z2169⟩,⟨(R u108 Z3111 108),Z7104,(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z167,Z4696,Z167,Z167⟩,⟨Z1371,(R Z5470 u100 100),Z1371,Z1371⟩,⟨Z2386,(R Z6500 u94 94),Z2386,Z2386⟩,⟨Z3318,(R Z7530 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z475 26),(R Z4867 u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5818,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z6769,Z2664,Z2664⟩,⟨Z3617,Z7758,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z726 15),(R Z5040 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2065 104),(R Z6056 u70 70),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2952 113),(R (R Z6949 u70 70) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩,⟨⟨Z979,Z5218,Z979,Z979⟩,⟨(R u108 Z2217 108),(R (R Z6306 u85 85) u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),Z7129,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4188⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4748 u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1404,Z5507,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R Z7585 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4911 u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1786,Z5851,Z1786,Z1786⟩,⟨Z2700,Z6815,Z2700,Z2700⟩,⟨Z3656,Z7841,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z750 79),Z5067,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2107,(R Z6090 u70 70),Z2107,Z2107⟩,⟨(R Z3012 u114 114),(R (R Z6989 u70 70) u94 94),(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z3876⟩,⟨⟨(R Z1021 u88 88),(R Z5270 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6364 u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u118 Z3211 118),Z7171,(R u118 Z3211 118),(R u118 Z3211 118)⟩,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26288 ok26288)
