import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s26590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 1974417) (lf 1008892084880736284) (lf 1974417) (lf 1974417)) (node (lf 135804116164807) (lf 927853679062138956) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 1099000918718709842) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000833945388945089052676) (lf 112161125400616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737953542185) (lf 864786790262095912) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733389981) (lf 122604673400840) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980549853) (lf 909818389160312844) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319049) (lf 981891933633462330) (lf 1319049) (lf 1319049)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 860285396503117862) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 8117540261217354580006) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 136352529055828) (lf 6509830161) (lf 6509830161)) (node (lf 7449731143) (lf 112163071557696) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 122608834625596) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 945863679390810172) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 10939924496) (lf 1597579) (lf 1597579)) (node (lf 6863008549520194945170) (lf 102265050841116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711950553) (lf 8855419052257054507084) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554745) (lf 74770817318920) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 918841538044854318) (lf 11745222791) (lf 11745222791)) (node (lf 33539064422427) (lf 1008908577555300392) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 1004418174752014344) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 120952453562380) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 1080969474624847936) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 981883680853753908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260715) (lf 1099005860212703274) (lf 3260715) (lf 3260715))) (node (node (lf 6778331141) (lf 1117015863829921888) (lf 6778331141) (lf 6778331141)) (node (lf 6510206993) (lf 9298086860234290741312) (lf 6510206993) (lf 6510206993)) (node (lf 7852679219) (lf 1004411581708681284) (lf 7852679219) (lf 7852679219)) (node (lf 3293529) (lf 1044956066809086012) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764803079) (lf 89620666974236) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 10469670940) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675210) (lf 9298239990318203011150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302006923448) (lf 7748461248061741924360) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1466515) (lf 981883685752750132) (lf 1466515) (lf 1466515)) (node (lf 68723570860061) (lf 16107044904) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 14965620748) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 1098997064119549964) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164998020239958028) (lf 16644333688) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99739700883462732043010058) (lf 138550679928886) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880550) (lf 891817741525762098) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506487) (lf 8560262125584258891826) (lf 3506487) (lf 3506487))) (node (node (lf 1035923583015338118) (lf 9664004112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222074355730) (lf 123158993305676) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 1099000917779185732) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309923) (lf 9002983993249698086980) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740061023700435124228) (lf 981874339434151964) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101717107957927) (lf 9150512887853136592924) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767885) (lf 9298140915524447191126) (lf 53332555767885) (lf 53332555767885)) (node (lf 9298289549712696230074) (lf 9002893888271801679880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 1008906383028650038) (lf 3691175955) (lf 3691175955)) (node (lf 1564847) (lf 105564793733166) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 115461539381260) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 7231952430489609371686) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 113262784577614) (lf 1564833) (lf 1564833)) (node (lf 5167996941) (lf 136351925076026) (lf 5167996941) (lf 5167996941)) (node (lf 16980517069) (lf 1004413779926663224) (lf 16980517069) (lf 16980517069)) (node (lf 3195205) (lf 9002893914660080746552) (lf 3195205) (lf 3195205))) (node (node (lf 1342130966965346314) (lf 131951059927056) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 64327403610181) (lf 16912449620) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980596) (lf 972888576562495562) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3424633) (lf 9003002018643323879512) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 9518817189505810874372) (lf 734172510832263184) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 32439284441139) (lf 6862999529118679597084) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 9150512914241415659596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 1044953873624399960) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9887797112474236461060) (lf 10939433000) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 94300641436780481776877608) (lf 12080021544) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 139103322218653) (lf 860288693024784392) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 97860561813516) (lf 1056863) (lf 1056863))) (node (node (lf 1777801) (lf 1080971125435793466) (lf 1777801) (lf 1777801)) (node (lf 1613893) (lf 12080283700) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 122606687060006) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 9003001991155533185062) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 1008923977362178134) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 119859653066816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 115455096930364) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 1098986069003108412) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 927848735286345744) (lf 1089541) (lf 1089541)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 963883575726997582) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283609) (lf 6789149491433807593480) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187857) (lf 981891932828155950) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 918839882200645672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 990866691188293640) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 972885277557686284) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 13691543628) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 8265123228703135580212) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 122608700391466) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 882803388063383602) (lf 3457327) (lf 3457327))) (node (node (lf 1315106070263562244) (lf 1117024659922944112) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 7583932433) (lf 1080969471202066496) (lf 7583932433) (lf 7583932433)) (node (lf 16846332147) (lf 945863686705791044) (lf 16846332147) (lf 16846332147)) (node (lf 3473755) (lf 8117459212916736180292) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1080981565829988436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 9002839845076273135624) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 1135006073083625524) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810909) (lf 1008918473160097832) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 12818284556) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 91263491981350) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 927853684363739212) (lf 270363) (lf 270363)) (node (lf 120410416455883) (lf 1116992771199762486) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 990896933328093234) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 882806686598266936) (lf 3391803) (lf 3391803))) (node (node (lf 2751782921) (lf 98965710602256) (lf 2751782921) (lf 2751782921)) (node (lf 981902380672499858) (lf 13825114190) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434528969722038816768052) (lf 1004421477447696454) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3309929) (lf 9002920943954426413126) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9731907717) (lf 1080953531236483100) (lf 9731907717) (lf 9731907717)) (node (lf 7010591510958326464662) (lf 1080949679992766492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 105012488036360) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227619420) (lf 7969939270536971042824) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1237127) (lf 1116992774085738550) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601592) (lf 138550143057966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 118753631862796) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 882796790993616934) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 1008919579315667022) (lf 1564827) (lf 1564827)) (node (lf 6241755205) (lf 8855355991966666555450) (lf 6241755205) (lf 6241755205)) (node (lf 1876173) (lf 1004421476508172344) (lf 1876173) (lf 1876173)) (node (lf 3342661) (lf 8117477220718175928376) (lf 3342661) (lf 3342661))) (node (node (lf 11142328850567594852390) (lf 7896134284241535614992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1044946171204460618) (lf 8121147447) (lf 8121147447)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 810737552788455440) (lf 1335429) (lf 1335429)) (node (lf 11289920815357227335731) (lf 810733700471226396) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 66526426882133) (lf 1008918473160163404) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 1099000919121363032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239495) (lf 123156241842216) (lf 3154239495) (lf 3154239495)) (node (lf 136902151184567) (lf 864791188308672552) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520860) (lf 122604673794056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 909828284765110284) (lf 974943) (lf 974943))) (node (node (lf 972878685320429704) (lf 12886237248) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11953940561512599404548) (lf 131953475846196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 909832139229970470) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 107756703416362) (lf 3227941) (lf 3227941))) (node (node (lf 1843361) (lf 1135024766928781398) (lf 1843361) (lf 1843361)) (node (lf 999912930287337614) (lf 138551351017536) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 122610042732604) (lf 16175194345) (lf 16175194345)) (node (lf 3539285) (lf 990902974870536252) (lf 3539285) (lf 3539285)))) (node (node (node (lf 106501) (lf 981891930814890000) (lf 106501) (lf 106501)) (node (lf 4094074931) (lf 864776895999770652) (lf 4094074931) (lf 4094074931)) (node (lf 104576584825607806998102042) (lf 1117005965339295822) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905641107641) (lf 8560036922513145774088) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87970662170760) (lf 837768497676632116) (lf 87970662170760) (lf 87970662170760)) (node (lf 137451705688242) (lf 1116998268757737512) (lf 137451705688242) (lf 137451705688242)) (node (lf 123709890961569) (lf 1044957718224109576) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445859000902036996286) (lf 945866977925742604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 1335380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177349128326) (lf 105565330604086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044840) (lf 127556167467050) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227955) (lf 1098976173398392882) (lf 3227955) (lf 3227955))) (node (node (lf 25841275035655) (lf 1135043458626453624) (lf 25841275035655) (lf 25841275035655)) (node (lf 1728595) (lf 9150548936441364922432) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1004421477313478724) (lf 16577880243) (lf 16577880243)) (node (lf 3277149) (lf 8117477227315245695044) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 7896125283639350624284) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057755) (lf 1135026961187029076) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 990866690986704904) (lf 16980599019) (lf 16980599019))) (node (node (lf 1482899) (lf 13087719478) (lf 1482899) (lf 1482899)) (node (lf 1564735) (lf 131948912214056) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 107758515421196) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 1044926379994726438) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 981896879892283468) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 864793388674187322) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 1098983324385181746) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 990893079265771576) (lf 3375425) (lf 3375425))) (node (node (lf 3825541129) (lf 105562780467216) (lf 3825541129) (lf 3825541129)) (node (lf 51133264076883) (lf 131955220676686) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104664576181) (lf 1044943978019749958) (lf 139104664576181) (lf 139104664576181)) (node (lf 3457393) (lf 8117513259410799607882) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2885787659) (lf 98966985670696) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 8265105201110486532124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 107764958093380) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020088513050675216444) (lf 8560262102494514708488) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (node (lf 12953526433) (lf 819754093865517108) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 122610311200780) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1044926379994873894) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 1135020368882270286) (lf 1826967) (lf 1826967)) (node (lf 121509793849541) (lf 1116994970223018042) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211051) (lf 1044957721445335096) (lf 7584211051) (lf 7584211051)) (node (lf 3293511) (lf 8117540271112959230008) (lf 3293511) (lf 3293511))) (node (node (lf 16040452263) (lf 1116971880478834704) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 136354072559706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 972892974609006674) (lf 16712130803) (lf 16712130803)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 837759150552727568) (lf 1335431) (lf 1335431)) (node (lf 100617462112403) (lf 100066027552796) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248956297302) (lf 8855401037858544992332) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445145505848) (lf 1099005865245966440) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745239183) (lf 136350381572136) (lf 11745239183) (lf 11745239183)) (node (lf 16711688377) (lf 864793387331960872) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 891817738707189768) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 107756703416332) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 3959660571) (lf 3959660571)) (node (lf 125357547602052) (lf 8043699249423435006004) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 134148203708458) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 1135026963804553306) (lf 1368227) (lf 1368227)) (node (lf 6510207053) (lf 9150503900445091135552) (lf 6510207053) (lf 6510207053)) (node (lf 1974505) (lf 127558314950716) (lf 1974505) (lf 1974505)) (node (lf 3490135) (lf 1044950569250865212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 1080971122617221136) (lf 13221568645) (lf 13221568645)) (node (lf 7852204085) (lf 9150449837458353291292) (lf 7852204085) (lf 7852204085)) (node (lf 121510733373595) (lf 9298122896727891165262) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360920) (lf 828737102253850632) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570256915) (lf 918833290969448500) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026781) (lf 688168) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 105014500835340) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 972892974139195404) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875817996) (lf 15033720928) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 50033081294923) (lf 117659958689846) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 122607492366386) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424565) (lf 9002902918560800620594) (lf 3424565) (lf 3424565))) (node (node (lf 100617059360903) (lf 8264843985735028801552) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 113263388508236) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1044942872669577284) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3440993) (lf 8117513256112264724548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7305658333200028598407) (lf 927848736091652124) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93694038668630720082395158) (lf 9150503880653881835548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294557) (lf 1117024657037197396) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 7748515291257270468616) (lf 16846315707) (lf 16846315707))) (node (node (lf 1482885) (lf 107214598209590) (lf 1482885) (lf 1482885)) (node (lf 516143) (lf 1135043453861691432) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 122608834625548) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 7969795171841569341478) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 1080976071694614604) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 112162668904506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072811) (lf 882810542673657912) (lf 2072811) (lf 2072811)) (node (lf 3506497) (lf 7748515317645549535288) (lf 3506497) (lf 3506497))) (node (node (lf 32438747488267) (lf 9664364560) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672045651) (lf 14630469716) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 1098987173548294214) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3309941) (lf 8117540285406610391122) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13624369291) (lf 105564055535656) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136309) (lf 9150593952646429409308) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977997) (lf 120959097626716) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980599005) (lf 801731996492808204) (lf 16980599005) (lf 16980599005))) (node (node (lf 1237129) (lf 927848738104918074) (lf 1237129) (lf 1237129)) (node (lf 565315) (lf 837768492375031860) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 134153237331980) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 8560172046994641551398) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 123156241842260) (lf 2214830097) (lf 2214830097)) (node (lf 120960038027460) (lf 9298140900131284402234) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 107758515421244) (lf 7449731119) (lf 7449731119)) (node (lf 3260747) (lf 9003002001051137835064) (lf 3260747) (lf 3260747))) (node (node (lf 1974447) (lf 864776894657396764) (lf 1974447) (lf 1974447)) (node (lf 119311441748119) (lf 138553498501216) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 1044950569250971730) (lf 16577880279) (lf 16577880279)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 10939293736) (lf 155653) (lf 155653)) (node (lf 16174817425) (lf 1080949679992406044) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061571270) (lf 7896134317226884448332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 990910678095855704) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887797105876965343236) (lf 112163272884264) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524816023605) (lf 819754091852234792) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766813) (lf 860278797419986952) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 990883183660941324) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1515681) (lf 1008908582051905594) (lf 1515681) (lf 1515681)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 801731999512805414) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8560262118987189125158) (lf 3473693) (lf 3473693))) (node (node (lf 6510092321) (lf 138549404860500) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 113262583201856) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 111057050353724) (lf 16040943791) (lf 16040943791)) (node (lf 3244369) (lf 972885277557686332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (node (lf 8929061901273753084066) (lf 837755298235498524) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136354476007638) (lf 9298140910026889052236) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456473) (lf 882780298318807048) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892706439) (lf 927848737299611694) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232299) (lf 1080966172666970152) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 972882532000006152) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 127550328635404) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 1080971125838446656) (lf 12550643867) (lf 12550643867)) (node (lf 12027664488512300269574) (lf 1008905279020630068) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 6375833642) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 828760191998033970) (lf 3309867) (lf 3309867))) (node (node (lf 160532187643908) (lf 1117015865977405536) (lf 160532187643908) (lf 160532187643908)) (node (lf 7583948817) (lf 963875879145603136) (lf 7583948817) (lf 7583948817)) (node (lf 7986896947) (lf 909834889686761540) (lf 7986896947) (lf 7986896947)) (node (lf 3359067) (lf 1098999263142838332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 107212853018652) (lf 4764917767) (lf 4764917767)) (node (lf 16443154611) (lf 117658213859356) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 9298276019115222040654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854496202495295672) (lf 7969822176946659196936) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1728659) (lf 981891933230809140) (lf 1728659) (lf 1728659)) (node (lf 35738221977629) (lf 16643981352) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 105015306240012) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 1098999263142838284) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832345243) (lf 16644595832) (lf 14832345243) (lf 14832345243)) (node (lf 99740291179273090748661770) (lf 7896134305132256542774) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880548) (lf 1004413779524010034) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522871) (lf 9002983983354093436978) (lf 3522871) (lf 3522871))) (node (node (lf 1035927981061849222) (lf 918813493921382416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 131955086458956) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 909835989198389318) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342691) (lf 9003002007648207601732) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188972292462395396) (lf 981891931620196380) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101717107859607) (lf 963856087936303132) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 9150666042126304673878) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 7969885227341442498568) (lf 2072701) (lf 2072701))) (node (node (lf 3691175943) (lf 1008913531129298998) (lf 3691175943) (lf 3691175943)) (node (lf 1581121) (lf 11677630510) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 115455096930316) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 7969822193439333613606) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 51132458688581) (lf 138550948364346) (lf 51132458688581) (lf 51132458688581)) (node (lf 2072817) (lf 945860937456959544) (lf 2072817) (lf 2072817)) (node (lf 3227973) (lf 7969885253729721565240) (lf 3227973) (lf 3227973))) (node (node (lf 1433647) (lf 136349106503696) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 119861129461846) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748852) (lf 1004421477716131914) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3449251) (lf 9003056061838852423768) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 878287698908119056) (lf 1106053) (lf 1106053)) (node (lf 32439284424723) (lf 7084360458003596869660) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 9298086866831360507980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 1044953867785855064) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 117658683621416) (lf 1171471) (lf 1171471)) (node (lf 106115288719541) (lf 1008905279020367912) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103053652125) (lf 1004403881100640264) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007735) (lf 1098976173398310924) (lf 1007735) (lf 1007735))) (node (node (lf 1777849) (lf 1116994973108994106) (lf 1777849) (lf 1777849)) (node (lf 55531042086981) (lf 117659824472116) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 882810541465698342) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 97860561813546) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 1080981569252753494) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717199) (lf 123158187999296) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 122609640030268) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 990900775847247932) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 107212048072720) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 104575551798932480008470554) (lf 981897974504915022) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283577) (lf 747672308961034248) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140957193) (lf 1008913530592428078) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550600218) (lf 105558753935400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321753) (lf 1004423672310235144) (lf 6510321753) (lf 6510321753)) (node (lf 2023647) (lf 990899676335603724) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 13691805772) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 9298140896832749518900) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 108864469516330) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506479) (lf 972875381952970802) (lf 3506479) (lf 3506479))) (node (node (lf 160535408967684) (lf 1117024662070427760) (lf 160535408967684) (lf 160535408967684)) (node (lf 7584096273) (lf 1116998268757901376) (lf 7584096273) (lf 7584096273)) (node (lf 16443662547) (lf 945863680263340100) (lf 16443662547) (lf 16443662547)) (node (lf 3490139) (lf 9002902928456405270596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 878301993364799516) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796967) (lf 136349911810076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1135024762163740756) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 882780298319200264) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1135014320561684532) (lf 14161240211) (lf 14161240211)) (node (lf 11658630518499585720348) (lf 1135019264605519912) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925349) (lf 6375833612) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 882796790993469478) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 927853686511222860) (lf 270359) (lf 270359)) (node (lf 113813212455051) (lf 1135007169977679926) (lf 113813212455051) (lf 113813212455051)) (node (lf 1958123) (lf 1004423675128807474) (lf 1958123) (lf 1958123)) (node (lf 3440955) (lf 909828284765143096) (lf 3440955) (lf 3440955))) (node (node (lf 7046766631) (lf 810727103401459728) (lf 7046766631) (lf 7046766631)) (node (lf 1089988771729391762) (lf 117661569302606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676543674628493180980) (lf 990900782491205702) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3342697) (lf 8117513257211776352326) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79174032212100) (lf 1080971123422527516) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 1116978477548601372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 12818571276) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619388) (lf 8117513223126915891208) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1499287) (lf 1135007172595253302) (lf 1499287) (lf 1499287)) (node (lf 96718788228421268288241696) (lf 1008901980485746734) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 122610042732556) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 909818389160493094) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 1080977171206242382) (lf 1826971) (lf 1826971)) (node (lf 5167947789) (lf 9150503897146556252218) (lf 5167947789) (lf 5167947789)) (node (lf 2072781) (lf 990893079467360312) (lf 2072781) (lf 2072781)) (node (lf 3162439) (lf 7969939296925250109496) (lf 3162439) (lf 3162439))) (node (node (lf 11142328850567594852366) (lf 963849490866536464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 138552827412566) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 1044957722653294666) (lf 7986896951) (lf 7986896951)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 878300893047848976) (lf 1597573) (lf 1597573)) (node (lf 11289920813158069854226) (lf 8043591149838238384156) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 66526963769431) (lf 1135019264605585484) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 1044956066809110620) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 123158389325864) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 12214255656) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763637916) (lf 882810539452432392) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 909407) (lf 972878680487821324) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 136351522422836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1004413778718703654) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 111055640952874) (lf 3260709) (lf 3260709))) (node (node (lf 12953329809) (lf 1008926176385433690) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998050958) (lf 918839882737614912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974511) (lf 120959097602108) (lf 1974511) (lf 1974511)) (node (lf 3359063) (lf 1044946171204288572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 1008895936393117712) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299827) (lf 8043645193033766928412) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 1135020364117213262) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185305) (lf 828737101985300488) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1204243) (lf 864790095440904244) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1135012667535654952) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564942040) (lf 1098983321566609416) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067577) (lf 972888576092618764) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1597524) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 864791189650931766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860028456) (lf 127558314950698) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277107) (lf 7969876243231931924530) (lf 3277107) (lf 3277107))) (node (node (lf 30239724199943) (lf 7084252365015470014480) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618231379) (lf 9298167925027583557696) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 990899676537126980) (lf 16846315731) (lf 16846315731)) (node (lf 3318163) (lf 8560199085085080240196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 1080987063388209236) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 1044909887320457224) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147990675) (lf 918834390481076278) (lf 12147990675) (lf 12147990675)) (node (lf 532543) (lf 136347495596072) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 122608700391436) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 1098969576328478758) (lf 17249018049) (lf 17249018049))) (node (node (lf 778267) (lf 981896882039767116) (lf 778267) (lf 778267)) (node (lf 8043708269824413548682) (lf 8265006138411358617658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 1044936275599523896) (lf 3408193) (lf 3408193))) (node (node (lf 7046897705) (lf 8265006115321614434320) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369477) (lf 136353267253326) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028069) (lf 1044943972181205062) (lf 139104933028069) (lf 139104933028069)) (node (lf 3482023) (lf 9002956974950468698186) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033271307) (lf 100066497314856) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 9150548916650155622428) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 108864469721158) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025498824769596) (lf 8560280116893024223240) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12282159239) (lf 918836589504331834) (lf 12282159239) (lf 12282159239)) (node (lf 17248559289) (lf 9297978767246163886132) (lf 17248559289) (lf 17248559289)) (node (lf 958565) (lf 127556167467020) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 1098969576328626214) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 117660831105108) (lf 1564815) (lf 1564815)) (node (lf 13758980293) (lf 1135009369000935482) (lf 13758980293) (lf 13758980293)) (node (lf 7584211023) (lf 1098983324787834936) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 8560262128882793775160) (lf 3342663) (lf 3342663))) (node (node (lf 1071961176664227982) (lf 9150548910053085855760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215052822) (lf 138553095848026) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 1004421478253002834) (lf 16712130791) (lf 16712130791)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 878304191582781456) (lf 1597575) (lf 1597575)) (node (lf 133602945179827) (lf 7527091322972686172188) (lf 133602945179827) (lf 133602945179827)) (node (lf 136904298930391) (lf 9150548943038434689100) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955257345633878072) (lf 1099005867393450088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892722831) (lf 138549404860456) (lf 13892722831) (lf 13892722831)) (node (lf 1116998273120780468) (lf 12482723880) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778331) (lf 909832137216704520) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 111055640952844) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 105564055699520) (lf 6107144219) (lf 6107144219)) (node (lf 1026932878448541828) (lf 8265060178308352278580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 1044940128051331110) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 972885277557686314) (lf 3424553) (lf 3424553))) (node (node (lf 1466531) (lf 1135026965952036954) (lf 1466531) (lf 1466531)) (node (lf 7583948877) (lf 927847081992372288) (lf 7583948877) (lf 7583948877)) (node (lf 2105585) (lf 134155384815676) (lf 2105585) (lf 2105585)) (node (lf 3211609) (lf 990910671452045372) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1613957) (lf 1116982327450206224) (lf 1613957) (lf 1613957)) (node (lf 7852236853) (lf 9298023790048298139676) (lf 7852236853) (lf 7852236853)) (node (lf 138003407855819) (lf 8855446074954330406990) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 7231952413996934955016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570453523) (lf 918841538447507508) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 14362001448) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564909216) (lf 122606686879756) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 990907372917112844) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164998020239958042) (lf 15033983072) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 58829174317131) (lf 123157516910646) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465828) (lf 882810542271004722) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 7969903264829696196658) (lf 3359031) (lf 3359031))) (node (node (lf 127005875364007) (lf 810727101253877776) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 13690896460) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1044957722250641476) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 9002956971651933814852) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 89620667334684) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 9298077833243826683932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 1135043453861691476) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 7969876220142187741192) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147990661) (lf 963877534855512118) (lf 12147990661) (lf 12147990661)) (node (lf 1581247) (lf 6862999539014284247086) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 111063492804620) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 8560090982201348735014) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319067) (lf 1080976073842098252) (lf 1319067) (lf 1319067)) (node (lf 1679437) (lf 12482936890) (lf 1679437) (lf 1679437)) (node (lf 1925325) (lf 882806688410271800) (lf 1925325) (lf 1925325)) (node (lf 3522881) (lf 7969876246530466807864) (lf 3522881) (lf 3522881))) (node (node (lf 58827831894059) (lf 117657408552976) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 15033172052) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 1098987168514957382) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3342709) (lf 9002984000946279481426) (lf 3342709) (lf 3342709)))) (node (node (node (lf 111061010333835) (lf 107215269134376) (lf 111061010333835) (lf 111061010333835)) (node (lf 35737953558569) (lf 9298167905236374257692) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218715) (lf 127556167467103) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050869) (lf 828753594659684364) (lf 17249050869) (lf 17249050869))) (node (node (lf 1515671) (lf 107214866645050) (lf 1515671) (lf 1515671)) (node (lf 581699) (lf 8264979113515059462196) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 134148203995148) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 9002893904764476096550) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 123158389325908) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 122608700391484) (lf 16175194347) (lf 16175194347)) (node (lf 3293515) (lf 9003056044246666379320) (lf 3293515) (lf 3293515))) (node (node (lf 16174669969) (lf 10469310492) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415303) (lf 136355548954736) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 1044957723190165586) (lf 16577880247) (lf 16577880247)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 102265520676922) (lf 155655) (lf 155655)) (node (lf 131954281660560) (lf 1134992876326158364) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 8043708269816829296716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 990910671653404760) (lf 2039929) (lf 2039929))) (node (node (lf 9887797112474236461066) (lf 113260637044776) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 66524279119913) (lf 837768490630152232) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218701) (lf 105012487602184) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056891) (lf 1044926379994693644) (lf 1056891) (lf 1056891))) (node (node (lf 1777825) (lf 1008913531397734458) (lf 1777825) (lf 1777825)) (node (lf 1663171) (lf 112162266251316) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 860288695038050342) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 9002983976757023670310) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 138551552344148) (lf 1319069) (lf 1319069)) (node (lf 100949364644899552838074382) (lf 12885590080) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 122609103093820) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 990899676335603772) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597587) (lf 918823943845543952) (lf 1597587) (lf 1597587)) (node (lf 8929043885775664726162) (lf 8264979100320919928860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 9150593979034708475980) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 1044909887320064008) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892968591) (lf 107214061338670) (lf 13892968591) (lf 13892968591)) (node (lf 32439015923739) (lf 1135009369000722472) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1004421473286946824) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 134148203708428) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 1116998271643877440) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106338197510) (lf 1080962874132299828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243881) (lf 107764957872170) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359023) (lf 7969822200036403380274) (lf 3359023) (lf 3359023))) (node (node (lf 160535408967720) (lf 1135030262339436640) (lf 160535408967720) (lf 160535408967720)) (node (lf 7584096333) (lf 981890277923520576) (lf 7584096333) (lf 7584096333)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347)) (node (lf 3391835) (lf 1099005860212703292) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 878297595318222876) (lf 4765048839) (lf 4765048839)) (node (lf 16443187381) (lf 119857237147676) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675162) (lf 981902372551442516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 8117396129536604045320) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 1008905283517022260) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311925) (lf 16912449576) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 105015708942348) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 1099005860212703244) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832378013) (lf 16912769148) (lf 14832378013) (lf 14832378013)) (node (lf 99740291233316286277107722) (lf 981884780365381686) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960491) (lf 945860937054306354) (lf 7449960491) (lf 7449960491)) (node (lf 3277113) (lf 9003001997752602951730) (lf 3277113) (lf 3277113))) (node (node (lf 8486322024707295297670) (lf 79170474672144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953375891) (lf 136353133035596) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329169461) (lf 1004413780866187334) (lf 68727329169461) (lf 68727329169461)) (node (lf 3178857) (lf 9003056050843736145988) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1188972292932182020) (lf 1008895937198424092) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 135802102669463) (lf 981870486714220572) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555767837) (lf 9298239994716249522262) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558077) (lf 7969903241739952013320) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838921751) (lf 1080963977066709046) (lf 5838921751) (lf 5838921751)) (node (lf 70922862567481) (lf 123156980039726) (lf 70922862567481) (lf 70922862567481)) (node (lf 1597603) (lf 122609640030220) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 8117396146029278461990) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 981897981551394894) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 918836584202731578) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974477) (lf 1004418177973239864) (lf 1974477) (lf 1974477)) (node (lf 3260741) (lf 9002902921859335503928) (lf 3260741) (lf 3260741))) (node (node (lf 25841409253391) (lf 138548129792016) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262711230546) (lf 123159664394326) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 1004423676739420234) (lf 2023543) (lf 2023543)) (node (lf 3539321) (lf 9003056064037875679324) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 89619861667856) (lf 1138821) (lf 1138821)) (node (lf 63225878470707) (lf 98966515908636) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777753) (lf 963882476215369804) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 1044957723592818776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 119857706909736) (lf 3154255887) (lf 3154255887)) (node (lf 12416639157) (lf 1080962874132037672) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232520908) (lf 105012487749640) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007727) (lf 101159096745996) (lf 1007727) (lf 1007727))) (node (node (lf 14563942537) (lf 1135009371618508858) (lf 14563942537) (lf 14563942537)) (node (lf 11953940565911115702338) (lf 119858847760436) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 882796792805621798) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 972878680487821354) (lf 3178789) (lf 3178789))) (node (node (lf 1319057) (lf 1080981571400237142) (lf 1319057) (lf 1319057)) (node (lf 131405532684431) (lf 131954281152576) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 118760074313788) (lf 1974385) (lf 1974385)) (node (lf 3375445) (lf 1098987168514752572) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73733) (lf 963877532305375248) (lf 73733) (lf 73733)) (node (lf 33538930286643) (lf 105563585773596) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 1008919572671791182) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238745) (lf 7969741112153366380552) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10035172900632860393480) (lf 1080971124630487086) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260109979) (lf 1008911876090232872) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537184) (lf 1044940126038065160) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 1044942872669356044) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 13825761358) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 9298167918430513791028) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282160193960349040680) (lf 118760074313770) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522863) (lf 990889780730888242) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 1135039058432458864) (lf 1368103) (lf 1368103)) (node (lf 1513271053890732108) (lf 1135012667535818816) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515)) (node (lf 3539291) (lf 7748542345840383574084) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 837759151358033948) (lf 13355786375) (lf 13355786375)) (node (lf 31339772796951) (lf 138548935098396) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555817045) (lf 1008926169741606996) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 909801896486076424) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 837769597188259894) (lf 14161436819) (lf 14161436819)) (node (lf 11658900736126696767540) (lf 1135020364117164072) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990885) (lf 14965768204) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 909818389160345638) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 112163272949836) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 8043744286519220420662) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056427) (lf 1044940128856637490) (lf 2056427) (lf 2056427)) (node (lf 3277117) (lf 945857082320977976) (lf 3277117) (lf 3277117))) (node (node (lf 57728185999399) (lf 100065222246416) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 119860592590926) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028083) (lf 990900776048754758) (lf 139104933028083) (lf 139104933028083)) (node (lf 3285391) (lf 9002956972751445442630) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 1134992876326518812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556749) (lf 105015306608690) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658288700) (lf 9002956938666584981512) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1761431) (lf 864793393975787578) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705601568) (lf 6863008549512073887796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 120959097602060) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 972868784883204134) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 1080977173353726030) (lf 1237135) (lf 1237135)) (node (lf 6241755149) (lf 963872580610719802) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063198040268) (lf 1004423675531460664) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3211591) (lf 8117513249515194957880) (lf 3211591) (lf 3211591))) (node (node (lf 11142328850567594819598) (lf 981863889644453904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426780905495) (lf 123159932829786) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 1099000918181838922) (lf 7986798647) (lf 7986798647)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 819744752043212816) (lf 1138823) (lf 1138823)) (node (lf 11289920815357093109778) (lf 8264952078723155656732) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 66526963769429) (lf 8043744298613848326220) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950812216) (lf 1044957723861254236) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 131952334995496) (lf 9731956875) (lf 9731956875)) (node (lf 12953526453) (lf 100061195714600) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232406172) (lf 882780300131205128) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 115457138689183988937637950) (lf 990893079265738764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 918839888039215168) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115943859833552900) (lf 138550545711156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 972882534013272102) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 120952453562410) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 1080983768276009050) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998018190) (lf 8265060184905422045248) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 122610311200828) (lf 16175194345) (lf 16175194345)) (node (lf 3408215) (lf 1098989367538040892) (lf 3408215) (lf 3408215)))) (node (node (node (lf 565253) (lf 1008913528579162128) (lf 565253) (lf 565253)) (node (lf 7852171315) (lf 8265006121918684200988) (lf 7852171315) (lf 7852171315)) (node (lf 121510733439131) (lf 8265105228598277226574) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185273) (lf 7969795155348894924808) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422740499) (lf 12080930868) (lf 3422740499) (lf 3422740499)) (node (lf 137451705688218) (lf 13690830888) (lf 137451705688218) (lf 137451705688218)) (node (lf 1013431976714764448) (lf 1098953083654496264) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067569) (lf 990902974870536204) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537319477261) (lf 14362894422) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466157489704943750) (lf 9150449851752004452406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 860288695843356722) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309875) (lf 9002893911361545863218) (lf 3309875) (lf 3309875))) (node (node (lf 56628540203047) (lf 85771570872336) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757764691) (lf 9298239982621621616704) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 1004423676336767044) (lf 16846315699) (lf 16846315699)) (node (lf 3375457) (lf 9002920942854914785348) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 918823944650850332) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 8265060165114212745244) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294605) (lf 1117015860944044116) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 1098953083654209544) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286277) (lf 918841538581725238) (lf 1286277) (lf 1286277)) (node (lf 516155) (lf 138546787287080) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 108864469516300) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 801731997163995174) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 1008918477656555596) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 8855301948771138011194) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980517099) (lf 105015708975160) (lf 16980517099) (lf 16980517099)) (node (lf 3440961) (lf 1098979471933276216) (lf 3440961) (lf 3440961))) (node (node (lf 7046766601) (lf 112159850332176) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610195) (lf 138552290541646) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028021) (lf 1044957722384859206) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539313) (lf 9002983996548232970314) (lf 3539313) (lf 3539313)))) (node (node (node (lf 5033517067) (lf 102265520603176) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558581) (lf 8265123215508996046876) (lf 35737953558581) (lf 35737953558581)) (node (lf 105181121531399715726983244) (lf 115461539487826) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599029) (lf 9003001974662858768392) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642887) (lf 918841538850160698) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 7084387492795500675124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827461) (lf 127550328922124) (lf 827461) (lf 827461)) (node (lf 3178765) (lf 7969876236634862157862) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 119857706909780) (lf 1826959) (lf 1826959)) (node (lf 14832738507) (lf 8043744288718243676218) (lf 14832738507) (lf 14832738507)) (node (lf 7584210991) (lf 1099000916973879352) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 9002983986652628320312) (lf 3162443) (lf 3162443))) (node (node (lf 1581231) (lf 9298122862643030704144) (lf 1581231) (lf 1581231)) (node (lf 119311441748167) (lf 131956428636256) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 990907373118521426) (lf 16712130775) (lf 16712130775)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 9297978754052024352796) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101272279) (lf 9298122895628379537484) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554793) (lf 747672307484426248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222795) (lf 11678277678) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 918836583665713192) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1004413776705437704) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 115454224334860) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 981890282822516800) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 927840484922605620) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1044957720237375526) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 990910671452045354) (lf 3162411) (lf 3162411))) (node (node (lf 3557105669) (lf 1080987066810892384) (lf 3557105669) (lf 3557105669)) (node (lf 5302231057) (lf 7896134310629814681664) (lf 5302231057) (lf 5302231057)) (node (lf 1990771) (lf 891820491177246788) (lf 1990771) (lf 1990771)) (node (lf 3227993) (lf 1044953867785797692) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1105927) (lf 1134996725959720976) (lf 1105927) (lf 1105927)) (node (lf 11363716799950966136882) (lf 112160655638556) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410684874907) (lf 9298167932724164952142) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812229816) (lf 7305739390291907379208) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237139) (lf 107214463991860) (lf 1237139) (lf 1237139)) (node (lf 33539064504349) (lf 14630469672) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 12818137100) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 1098993765584617484) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 16107462768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979639883) (lf 131953610063926) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582820) (lf 882803389875388466) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424567) (lf 8117477217419641045042) (lf 3424567) (lf 3424567))) (node (node (lf 819750800901554310) (lf 819734300642836496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438020456222141603906) (lf 117661435084876) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 1098986074036666436) (lf 66528306159701) (lf 66528306159701)) (node (lf 3514795) (lf 8117540277710028996676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061023700435124228) (lf 107212853379100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855638) (lf 927827290783072284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 8265123247394833252438) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 8117450172732132589576) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966516678788) (lf 981884785264377910) (lf 98966516678788) (lf 98966516678788)) (node (lf 1564859) (lf 810743596075876398) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 111057050353676) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 9002812839971183280166) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 1135019267223158860) (lf 1319063) (lf 1319063)) (node (lf 5167996997) (lf 123157785346106) (lf 5167996997) (lf 5167996997)) (node (lf 16980517093) (lf 1004410481391730744) (lf 16980517093) (lf 16980517093)) (node (lf 3547567) (lf 8117450199120411656248) (lf 3547567) (lf 3547567))) (node (node (lf 1342104577880973322) (lf 119856431841296) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 51133264076869) (lf 16107044948) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863540) (lf 1004418179181199434) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3252619) (lf 9003002015344788996178) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143965709) (lf 1335336) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023607) (lf 9298239962830412316700) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 105012487356424) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 91263491948556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1777815) (lf 963877535123947578) (lf 1777815) (lf 1777815)) (node (lf 614467) (lf 9297996781644673400884) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 134155384815628) (lf 2007269) (lf 2007269)) (node (lf 3408145) (lf 8117477210822571278374) (lf 3408145) (lf 3408145))) (node (node (lf 6509830173) (lf 131952334995540) (lf 6509830173) (lf 6509830173)) (node (lf 5302214727) (lf 9298239979323086733370) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 108864469516348) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 891820483057057852) (lf 3490127) (lf 3490127))) (node (node (lf 1581201) (lf 918820090991149084) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 138554572243056) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1098993765584617535) (lf 16577781975) (lf 16577781975)) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 112161125400643) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 8265069198701746569292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 1004423677678944344) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9887797112474035109892) (lf 113262784528424) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524816023593) (lf 864790088797028392) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890863261) (lf 860285394489851912) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056887) (lf 1098969576328445964) (lf 1056887) (lf 1056887))) (node (node (lf 1515657) (lf 1080966176089964602) (lf 1515657) (lf 1515657)) (node (lf 1728707) (lf 113261777895476) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 105014501015590) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8560280133385698639910) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 117660629778496) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 115461539381308) (lf 16040911023) (lf 16040911023)) (node (lf 3227987) (lf 1044942872669356092) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7158066364012550996100) (lf 918841536031588368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061900174174208146) (lf 8855274910680699322396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 9298167931624653324364) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 6567788562548890320904) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7600842263877932630150) (lf 963877534318641198) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 12885426216) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 990896930509520904) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 909834881834975244) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1135012670153392192) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504384708614) (lf 1135006070466052148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454227497) (lf 107758515421226) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440943) (lf 9002839868166017318962) (lf 3440943) (lf 3440943))) (node (node (lf 160535408869380) (lf 1135030264486920288) (lf 160535408869380) (lf 160535408869380)) (node (lf 6510190609) (lf 1008911876090396736) (lf 6510190609) (lf 6510190609)) (node (lf 16577896691) (lf 1004413780731969604) (lf 16577896691) (lf 16577896691)) (node (lf 3440987) (lf 7969885260326791331908) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597689991) (lf 810737553593761820) (lf 9597689991) (lf 9597689991)) (node (lf 134152768102578) (lf 123155772080156) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029609626) (lf 1008923970718318676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 8560117987306438590472) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161207443) (lf 1080962877555081268) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 112155823800360) (lf 68723839311901) (lf 68723839311901)) (node (lf 13060808272824844976194) (lf 122607894986764) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050873) (lf 801731996492840998) (lf 17249050873) (lf 17249050873))) (node (node (lf 120957017759898) (lf 16913031292) (lf 120957017759898) (lf 120957017759898)) (node (lf 99740291233317385788735498) (lf 1008906378532257846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266859) (lf 972882534818578482) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 9003056040948131495986) (lf 3359035) (lf 3359035))) (node (node (lf 3825541159) (lf 1116971880478474256) (lf 3825541159) (lf 3825541159)) (node (lf 1089990970954113218) (lf 138552156323916) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389300) (lf 972886383981690950) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3211625) (lf 7748542346939895201862) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9731907719) (lf 1008913529384468508) (lf 9731907719) (lf 9731907719)) (node (lf 135801968418983) (lf 1008892084881096732) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 9298167939321234718810) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329235005) (lf 9002920909869565952008) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237139) (lf 1080971125167358006) (lf 1237139) (lf 1237139)) (node (lf 11806208975238779568160) (lf 136351119769646) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 118760074313740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 8560118003799113007142) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 51132458688525) (lf 8265060181606887161914) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072805) (lf 972882535221231672) (lf 2072805) (lf 2072805)) (node (lf 3293509) (lf 7969903268128231079992) (lf 3293509) (lf 3293509))) (node (node (lf 61026049810471) (lf 8265060158517142978576) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308438262711230532) (lf 131955757547606) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8121147479) (lf 1044946177043005514) (lf 8121147479) (lf 8121147479)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 107212047712272) (lf 1204357) (lf 1204357)) (node (lf 11289668611578937106450) (lf 7527082315773431414812) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 53332287348821) (lf 981896874993287244) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 1098997069152944216) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 119859854393384) (lf 5301739535) (lf 5301739535)) (node (lf 12953526455) (lf 837769590141796392) (lf 12953526455) (lf 12953526455)) (node (lf 1008927827197264028) (lf 74773166522376) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1007711) (lf 882806686598234124) (lf 1007711) (lf 1007711))) (node (node (lf 14564139145) (lf 1135014320964337722) (lf 14564139145) (lf 14564139145)) (node (lf 11953868503918561476612) (lf 123157382692916) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 1004410480183771174) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 1044936275599491114) (lf 3195173) (lf 3195173))) (node (node (lf 1581217) (lf 1135024764781297750) (lf 1581217) (lf 1581217)) (node (lf 1071978770998051014) (lf 136352327729216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723048) (lf 118753631862844) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424597) (lf 972888576092618812) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 981874338628845584) (lf 4630585349) (lf 4630585349)) (node (lf 3825639475) (lf 7527136358968959959068) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825608357357895706) (lf 1080977167783460942) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 8117315064743311228936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956873) (lf 819754099167117364) (lf 9731956873) (lf 9731956873)) (node (lf 104466155454618) (lf 1080969471201902632) (lf 104466155454618) (lf 104466155454618)) (node (lf 141302345474265) (lf 1044909887320743944) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958079) (lf 1098986069003108364) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 13826023502) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 837769591886659638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196222757368004648) (lf 122610311200810) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162419) (lf 1044932977064640562) (lf 3162419) (lf 3162419))) (node (node (lf 30239724216359) (lf 1135043456478969976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513262256589733904) (lf 8043744292016778559552) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16577880275) (lf 972885278027612228) (lf 16577880275) (lf 16577880275)) (node (lf 3244381) (lf 7969903274725300846660) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208351879) (lf 864780749122306076) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 918820091528314908) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817037) (lf 1117012562409111636) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599027) (lf 972852292208787464) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286291) (lf 864791194952532022) (lf 1286291) (lf 1286291)) (node (lf 11658900734477227950108) (lf 123151745450024) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876163) (lf 107764957872140) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 990883183660974118) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 963882483530252364) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 105565599039546) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925323) (lf 1044957721042681906) (lf 1925323) (lf 1925323)) (node (lf 3350935) (lf 972878680487854136) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 102264245534736) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 123159127523406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 1004423676470984774) (lf 136905641320629) (lf 136905641320629)) (node (lf 3408241) (lf 9003002008747719229510) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1812045835) (lf 1135014318951071772) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651826838) (lf 8043744272225569259548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995575837) (lf 12818571324) (lf 51132995575837) (lf 51132995575837)) (node (lf 14020102025499227422780) (lf 8117540244724680163336) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159251) (lf 12483584058) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 7084369478396991160372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 860261) (lf 120952655151116) (lf 860261) (lf 860261)) (node (lf 3227913) (lf 990883183661121574) (lf 3227913) (lf 3227913))) (node (node (lf 1564823) (lf 1117005970372755534) (lf 1564823) (lf 1564823)) (node (lf 51132458639373) (lf 1008908577555513402) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1044940129259290680) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 9002956965054864048184) (lf 3260743) (lf 3260743))) (node (node (lf 11745419407) (lf 1008885487811330064) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151174) (lf 131956025983066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 972892981051457618) (lf 7986667575) (lf 7986667575)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 878301992559493136) (lf 1204359) (lf 1204359)) (node (lf 102816619602099) (lf 9297969746852769595420) (lf 102816619602099) (lf 102816619602099)) (node (lf 12691900407449987498068) (lf 8265105227498765598796) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643491687329514818043960) (lf 1099000919389798492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956871) (lf 131954482479144) (lf 9731956871) (lf 9731956871)) (node (lf 16711622837) (lf 1116992771199516712) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 1044936275599491084) (lf 2105595) (lf 2105595))) (node (node (lf 1946378251) (lf 927847087293972544) (lf 1946378251) (lf 1946378251)) (node (lf 125358017388738) (lf 918833285667848244) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040911047) (lf 990896932522786854) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 127550328635434) (lf 3326245) (lf 3326245))) (node (node (lf 15101075617) (lf 1080983770423492698) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092016033906830) (lf 8855355995265201438784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 127556167467068) (lf 17248952553) (lf 17248952553)) (node (lf 3424599) (lf 972892974139195452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122437) (lf 1080953530431176720) (lf 1122437) (lf 1122437)) (node (lf 4094107701) (lf 8855301932278463594524) (lf 4094107701) (lf 4094107701)) (node (lf 138003542139083) (lf 9150548944137946316878) (lf 138003542139083) (lf 138003542139083)) (node (lf 136904835801273) (lf 9002812823478508863496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422773267) (lf 13087703092) (lf 3422773267) (lf 3422773267)) (node (lf 35738222026805) (lf 13825065000) (lf 35738222026805) (lf 35738222026805)) (node (lf 9445746397716005191840) (lf 1099000913752653832) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067553) (lf 1098989367538040844) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 14631329882) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 12214501430) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1004403883919212594) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 7969885250431186681906) (lf 3326259) (lf 3326259))) (node (node (lf 10847144912192706764806) (lf 702640712344371216) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 47834460741651) (lf 9298276011418640646208) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 1044942878508122180) (lf 16309182643) (lf 16309182643)) (node (lf 3408225) (lf 7969939303522319876164) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258007) (lf 8855355975473992138780) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605909) (lf 1135030259721961556) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 7453367386077380771848) (lf 16846315739) (lf 16846315739))) (node (node (lf 1482909) (lf 927848737836482614) (lf 1482909) (lf 1482909)) (node (lf 516151) (lf 1008923970718318632) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 108858027065356) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 7453286337776762372134) (lf 17248952513) (lf 17248952513))) (node (node (lf 778255) (lf 1008918479804039244) (lf 778255) (lf 778255)) (node (lf 8634058123378647646346) (lf 9150449853951027707962) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974507) (lf 122607895019576) (lf 1974507) (lf 1974507)) (node (lf 3473729) (lf 7453367412465659838520) (lf 3473729) (lf 3473729))) (node (node (lf 10920940896786378440712) (lf 113259361976336) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132995625029) (lf 14362001492) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205941) (lf 1098987168514752575) (lf 136905641205941) (lf 136905641205941)) (node (lf 3277173) (lf 9003002010946742485066) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13624270987) (lf 107214866432040) (lf 13624270987) (lf 13624270987)) (node (lf 31339772813353) (lf 9298140883638609985564) (lf 31339772813353) (lf 31339772813353)) (node (lf 105180088500219139439820828) (lf 118760074371160) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139105067245789) (lf 91262283989004) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 927843788759089210) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 1908965) (lf 127558314950668) (lf 1908965) (lf 1908965)) (node (lf 3244301) (lf 8117450189224807006246) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627507527822) (lf 119859854393428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832738501) (lf 9150548933142830039098) (lf 14832738501) (lf 14832738501)) (node (lf 7449960495) (lf 107764957872188) (lf 7449960495) (lf 7449960495)) (node (lf 3195211) (lf 8560280143281303289912) (lf 3195211) (lf 3195211))) (node (node (lf 1433745) (lf 837755296490520604) (lf 1433745) (lf 1433745)) (node (lf 135804250415315) (lf 136354475212896) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 1004423677276291154) (lf 16712130743) (lf 16712130743)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 878307490117713936) (lf 1335435) (lf 1335435)) (node (lf 133603213631667) (lf 7084387479601361141788) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885015) (lf 8265123241897275113548) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 828737101985054728) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706443) (lf 13087653934) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 102260219002920) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 945860934235734024) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 118753161871372) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 1008911880586788928) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 9150512901047276126260) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 1098999263142838314) (lf 3244331) (lf 3244331))) (node (node (lf 6778429481) (lf 1080987068958376032) (lf 6778429481) (lf 6778429481)) (node (lf 7584096335) (lf 9150512907644345892928) (lf 7584096335) (lf 7584096335)) (node (lf 7852679251) (lf 891820484734795844) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 1098997064119550012) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 2617319431) (lf 2617319431)) (node (lf 12416622771) (lf 113260167282716) (lf 12416622771) (lf 12416622771)) (node (lf 138003407855771) (lf 9150666037728258162766) (lf 138003407855771) (lf 138003407855771)) (node (lf 9187586568371679461560) (lf 7453313342881852227592) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269907) (lf 963877534721294388) (lf 1269907) (lf 1269907)) (node (lf 68723570860085) (lf 15033172008) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 6375686156) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 990910671452045324) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164998020038606860) (lf 16107724912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 50033081278475) (lf 136351656640566) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355080093924) (lf 1004410480989077554) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473719) (lf 8117540267814424346674) (lf 3473719) (lf 3473719))) (node (node (lf 1035927981531652258) (lf 864770297587630096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020455122562727954) (lf 119860458373196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 1098986069003329604) (lf 68727597867093) (lf 68727597867093)) (node (lf 3162467) (lf 8560262135479863541828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188959098322862084) (lf 963877533110681628) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93696104730989123407757334) (lf 7896134290838605381660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 8560172030501967134728) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 981891933365026870) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 9297969756748374245422) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 122609103093772) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 828753594928267302) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 1135019269370642508) (lf 1319055) (lf 1319055)) (node (lf 6241755211) (lf 131953878499386) (lf 6241755211) (lf 6241755211)) (node (lf 1974501) (lf 891817741928415288) (lf 1974501) (lf 1974501)) (node (lf 3178821) (lf 8560172056890246201400) (lf 3178821) (lf 3178821))) (node (node (lf 1342130966160039946) (lf 123154966773776) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 64327672078421) (lf 16643981396) (lf 64327672078421) (lf 64327672078421)) (node (lf 1117027414004498612) (lf 972888583004946506) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3375481) (lf 9003056058540317540434) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9887580933094851559428) (lf 1597480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524279136297) (lf 9298275991627431346204) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766861) (lf 74773166129160) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050845) (lf 882796790993436684) (lf 17249050845) (lf 17249050845))) (node (node (lf 14563860617) (lf 981886984287633466) (lf 14563860617) (lf 14563860617)) (node (lf 680003) (lf 105565196386356) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 105014500868134) (lf 1876165) (lf 1876165)) (node (lf 3457297) (lf 9002956955159259398182) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 131954482479188) (lf 4362346513) (lf 4362346513)) (node (lf 7449731147) (lf 9298276008120105762874) (lf 7449731147) (lf 7449731147)) (node (lf 16175194319) (lf 108858027065404) (lf 16175194319) (lf 16175194319)) (node (lf 3178833) (lf 909834881834975292) (lf 3178833) (lf 3178833))) (node (node (lf 1974465) (lf 85767544438812) (lf 1974465) (lf 1974465)) (node (lf 135804250415255) (lf 138555109113976) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 1098993770618060882) (lf 16577781943) (lf 16577781943)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p26590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4a862c4d700360702861c2df0bee03ac13650c189321b1425650bf857242f21e5c307079542f623290a8a17705ec15c8119027542e6096809502ed42de35e849d21660ecc3d187a50ff21fbc3da879520f6052c1f850b589ee14fa383c75d0e0d42a60c190a8a167047432683b3085942c632a82b095af10542088ad6863300e418c50af894a1284211457d8a2a14fa2bdc57d0af6139a856c2df01d609a2855c7b90fc31f8c3f04877893205f423284ac9087210c43d889310ee0ae48544c258a2a14ea1e5c5b7019a0f2a52ccc2514f2118452c4c2588ca11bc61250a989321b14256904905d9429e26b801b03850ace16e82b2a14b030c1e650a38096070a850c4a3094a0f1a84fc51d0a321ac25b8ca6b16e20ae45d5509d860e030c1e54b998caa0aca5b5cb9914b20ae45b550378d9240da17ac6cd05e9426e18383ca8de31ecc3784fab81d609ba3e1cfab06fa3ed2375c1990a2a06fa2d1c2db031e0bd2285c08d03d906de28585a304aa131c0db86eb0f850ad616e82b4a1330b7432a82b4a12f048c0a350958d661704336509389da14ba848c07103b9423e2c3858309cd0c3e17c830ea11b01c40f044bb8daa12ea845c4ed062542261b6836b06c23ec2843d0150de9421635086970c81420e0768406a1030b742d485ad056141fe03a81e08ecf1ecc3b34e7582b605940884e6b9cd639d41ed8e5ca0fb134c26a8660966b147c59a507b882a12b21c9c4a101360e4a83cc2db0db2065c17a50778db212e23e7c7ed0fde1f3a83ac6b905d5279e1b580ab13cd41ce80a870ca0e30c0c25384a5066941a636c9068a0df189431a86b0a0db07cc03b80a506a941ae03a81de8e5f1f9c39750698942065c25d5067831a419604d80b0a0c7139c2e6856ca0c303341e7425d85ae097282fc02f0622017c376c6ed0ec141161699044a0bb00bc188505b8ea21c963fc8724a0b305840b980b08e031fbc3805057831e41560768110a08717a482150538ca2193c27341c18332070259ac1991669414616d82f4a09f13e4317853aa09b046c217504b8aea06bc0f65019894e029480c50498eb21eee3de87baa08f0b5c13d904583060bba821c2d7035e15d40f6815504bd4106075818f051e044281dc64d023a0aa281bc57b0d6140d62db80cd044940c62d384e70be6177a3e2c4ef03510c9e2868045064d1dae030871d8e1e1bb63f486ec8dbf1b7c27b8f728dbf13fc36f46e98082018a36fc6df1c86075401684e9034e1b7c7218f5b005a1c747b382fd09d21c54374876706220d9474946438e1a1d7c3e281a90626170c297463f8c861a6431f471d8e3a0be481b471da06e1c7427e8f750ed61d9c37487150dbe390c27e8f7509d207540d4823b1e9d1dae27484cf09960c44189835b07c60f6c81a83568e3b1b7c72184fd1eea13a400e8e93005613fc7ad82f9206240ec189876b0e3a3dc2818c6df1c863a4c01584e90ece1ba438a902d83aa069a792c0ab01051dae1b78e928dbf3a4c36f84ff06d63d6a38ec4cf099a0f6c81846df9d2613a43b584ff1eb640ec8208f671e1a1d9c37487150ebe1b7c38e84ff1eb601b400a84d1099240b42a481cb03be3c9477150419ace35a481fc07900ee40aa81dc2f9062200cc7494f2583c607023b5c4fd1eea1dac792903b206d40f601881aa9e4b134426782351e4a00dc0608026a07700dc81d80350ed6134426780270e2a1ba43b382f909fa3dd427480c31ed60f6c189503b806a13a40d55039847606aa3b5c76b00623a4a3b5c76b00963b8c27481cb034d1dae00b803d009a3d8c3b5903789fe3d6a3b5c7150dd21d9c38686df0ed6141c17d84fd1eea13a426784cd064e0c4c1f483db07963daa81acf7108663daa819c60101ee09b2818cf6b08660f32817c015001a01aa816c03309ea069a815c10101f205da2cbc5970b221ac2814c5b50cbe089a813c60101ee101a30ec61d0c4e1ac2812c6630ab2171c2ce84e6a047194c2225021894212ea80fc623203b18cc358501b820603ec0bb40bd817e02f40bb50198b120e4a80bc4a70b120e5a802c19b0486401238cc4a707251bae37587188ee31ecc3b847758fce1dd218dc3010635403e36f876a8467000c119900ea0130c0480450158fce1c72809c76d0eed1e2607681768dcb1b943c450118a0e0c923e3c37706351b8637087c6a01f0a7c2d082148e671b94399476d8dc21db2806c3010631402e3988722a013140418d477b81820372398c6e90ef51c7e39887dd0e3d1bfe284852e81e71f4c37f40f181e203d401340ef81e603bc01340e781d2039c01350078ca604942224b3580ae070a558c4a306920e4a54bc7470ff21faa176c2d305d9178e11f80c1044917762f184cd0bb92a46548828304ea0a0454b4a9195222cd413b8ab0952309e41428a90a00b03042d68224a00705740b281469ed3400c7ae83651ed1400e1b3836f1ead40060c280eb02213ffe090812506ad3ff60cc801b09ae07127fdc15f02ce051a7f8c23b1ef13cc61f183d71edd3c8e7f88f311e453a2674482351d493cc611c822f1e613fe634f869705693fc611b8ff09fef254c1d9894e9feb1a7c34b812305653fce21389529e473c8c7f8c23b04623c9a791cf23046a3d527f7cbc1075627527f6cbf5074e27827f5c3a507362f3a7f4c04f00a605da7f3c18305d5) (q (ReplayFast.packedGroup 6 0x45bc791517d85561d263a48752a1ab060c86a517b8c9a43ea8bcc399074e275a5ccc123173145de2d685de8a87046c22c813a8a83150426485428e8303942f781590e82097281ad035025208828b9c4fd0bb540d681a9173044545d6324866ea2e716d422251718d4240a4136503b841240ea8b7c0c1044145b607b8408a2d703b42045169895a41b43365167860e0c1422151658bde09728b1c34922b9458607285ef2085457e0948176a2bb1a5c34d844722b7059c38c5159a1fa04f28abc11b085945560b38446a2a7020c8a8c6fb0ed1453e3708760a29b062c88c514b806e012401351499ca2072477751478b323a8a871c65321c5451621c8176a287049423e8146a283132c26d85dea27f13e42ef513d890a12e289dc74f085d44e60c58487223144de0c28146a26b0a3c83c513385da44c609e912f8e0a1d62870c6cb21c144b62c68204a257441c18950cf8d96433a894c0ed0815446e08c911a823f047c0908026a2370b0488d51278b564272892c1232131448e2fc86b0a24316c4358511f8a5e1cc6370870e8e131cc4384511d8066021a878c2c721e1446e32582aaa2331b5425c51178a0240323c4c4a50f11445635c911385da4446337910f8fae1d4a87cc0d521f1443620e9054a217049487151098d96121486851078e2e1da2882c64d067210ba881c65f089144062af84e6a1ff03ac13650fd8e0e1fd287dc11d085d43e60678026a1ef145487ac04b038143ce27f8316a1e31ae417650ef824a111a876c51f066543ae0b380b0a1d3064425a50e78c9210ba872c74f0fe5438e1a48446a1c3121486fc191097143763548408a1b705ec86cc6c305d9435e23e84b8a19f122486750d58d8a0bb2869c4f90a7d1f563ad87d4a1a3065425c50cf831612e285cc04900d542de08d864921670ecc216508b8af207b283dc51521451b963728764a0ef1924216507582da0442836c7d70f6d41ae0c89020a0c7062c810505f8e161ed2024c047009205da82ec0090e114136289904789ee14ea821c1590f7d40e62bf83948fb313c43ec4c2589ee30923dec6490f7940de06685b7044d4096005801701b940462b390248c8713c43214fe789fa418a7d5c5e7216d200616f8faa8fff0be482f47fd860a41b23fdc27f20851fe635e907a8fdf128c85c47ed893642ca3f4c02f2115194632890368a170b6428542b185c20ac23f3c4a120ed1f8e16990748fbb0be482e47d38a9241aa3dec49b20990bee17d90108f6713cc81c47ab8d8a411a177c2d305dd07ae16c81ea868f0bf41a3432185f60c8212fc2d704bd07b616c81ec86870bf41a1425b85ae096a12cc2d704b107a616c81e88ebb0b4c7f342eb85a60baa174c2d305d10b9e16982e686230be4188430d85f20c3218ac2f906290c8e17d8322864b0bec19243bd85fe0ef21e0c2ff078110ae24d842a885f126c217475b8eba1d6a3a1c75d0e851cb63ae872c82b31ef40ac47058f7a1c123bec7bd0ef91d3e3de87aa8e2f1d3c38b46fb8e9e1bea379c74f0de51cde3a7873680131ecc00447a18f661e8237cc7b30df11f463e987d08e531f4c394478f8fc61e3a39cc7e30e711e5e3f187968faf1fbc3f647a58fde1e923a4c7ef0e911c2e3fc870a8dcf1fe437347a38ff21e8a3c9c7f90f251d1e3fc87468e771fe439d47cd8f9a1f5a3d8c7cd0f611e7e3e6879e8e9b1f343a647458f9a1d123d7c7dd0f5d1e0e3ee87828def1f7437b479b8fd21e6a3c0c7e90f01131e3f384c68dbb1f9c36e47858fce1e1234ac7fd0d291fde40086948f831fec34a47bf8ffe1a52385c7f70d29131e3df84c68e131f0426341598e160562373c70902b1002637380088dc71b8c00446dd8dba0022154c2d505510aae16a82aa8863126c218442d893610b21f7c49d07dd0fc624e83f087e712741f94385893e0e121a0c2fd06810d1617e8344877f0bfc1df44ad893212b23e3c3010f8d43060c190c0a1630b74858431986020c62811c4a3204512ee25084ba85eb0b6c17a50a38332428a841c4a521052e6616e8b98a14b0c1c85250cd852a168a822c6c5208941fe2a4907ea0c316dc8305029833640a281dc2d520750c9e17d8326a00f120c80341f385c207ca1cbc4a7072d11062518440862f0c0418b4359860a0d621a9c30506a50d4618283508bc7066c2f14391894e0e421c7c4a7071d0e56253839484d70b7c135426f85be09ba138c2df04e10f1e18383c6a1970b7415842af85ba0aba0e1c199038506fe0cc81be838b06640e2422183360882112c19b04490f3e18383ce87930c1c1e441bd833206f2199c3030665102e252840a881312942044407894a101a134c2df04d109b616f826c8453066c11442238336088a113c19b044d0cd6181833486630c0c198432d86060cb2197c303065d0d56182835486af0c141ab43cd860e0f32201c4a5080510162528404896f128425b50c78afe2ac2224c4a30891111625184448887128c22144478946111a7ffc3051ffd12d625084b48967128425944b9894212e2861c303218d429e14990c2a1430c1c85044e589ca429a813c4a5204d40d60cd9034a0670b7c81950098076402238dc7e30e351e663de87988e7b1f8c39e47d98b920c4c3b387d8a193147428a863a8f8f13fc3e3455d8aaa157427350c780ae147c19a40a181420274013431385f2) (ReplayFast.packedGroup 6 0x329e0328d171aa200d40d487150ece0c4437886e9239e329a6e3c2dd05be364e0608228994f32cc6a48369194d2d2613d8b489a9313f416f82e10d02488c2ec4d4589fa1a042ec433b9aa2342c34f86ad067635146e88dd923ae342c589860b0c1a371c0858d5e9a8b0b7c17082db1b26351470c8d49037a473c14d803d195a46d46b74d498d3e1ab48ec863a9a8b1a7c3568d4523aa35226e1c035245206a26a4c2df05b60a6a651c60b0216328a6a2c0350d3e1ab431d8b13239e326c0208dc2993732cc3068c88867716ec6a892151a8a0cec6a491b31a62326c6cb51b3808200d46e1c1d5236535262dd8d451aa2342c6958d0b1afa326e16e8c9a99ab33541b28dc28677342c6a4833b242d35268e78cac867716ec90a8d4505ba0cec6a491cf190a326e14f8af68677486401a82f909fa1a9c0b482df05c206a438687150e1e403c3b386e1062233fc30285dd0bbe1a0426a859d09b616ac0e284c7088a00f400a804b064a0d5c19d8c9aa42b342c6ce8d939b6e486c0ea802d008246ca6c3c4db0bb5354611592211aa234ec1188d769aab1b7437a807e9aa308ac9158d45046208bc6a48d5109fa364c01a8d55021636348e78c8d242a0c4c1e985e10b56361a6c9c0350d0235546c9810b1b1a0f741899215239e32326a8d1d91ae535268e78d9703aa32326a2d2211a16354490f8d4d1a8a07548e78c869a8b00d40d384fd0e2a1c3c3b386e1062633fc30285df0bba16ac3408d4507ae3522915c22b244216ec11a82391a6a476616f82db23b148a638786e119fd489e89581a8a44b0b7416f82e1037a005c114922389aa06fa910c2dd05be0b84111822109aa005c0e24d1585ba0b7c6de8d151a75487e16e82df1a8234546ec521d80e2020a90dd1cf19250bee68582df05c206f40df91cf007a00542698c9919360d541bd82faa433342c16f82e10a06141c0e2804b1931485e8e78c98a20f441c1885215805a441a908c02d034e010438a86f100c5345e03282df05c2345c26481bea41f00b411a87c4a3a3002c18d51798a920d0a68bcd1700c93826277911f0f891c7638e81a69a37127c04981589a2f0b7c170831b001606f2688d179179e0e744ef4d0b85be0b8428f80570389341e6838d0b1c1e18347044d0b8c22183c70c4d079ace35bc3058d7299730b7c17086ea80cb483c685806500760c6c90784ff1a1501968e8835b241e342c9088d1706e632e4688807300ca1c5437c8087026e341a032d20f1a1613fc032822b05c20b6c0d584ef1a361664102831920b1483e9088d1706d2483a909c31523db47b43b4521180ca08ac9088d0b09ea00d40d587150ece0c449088d0b06d632e2908d0f324223404685521186b6483e032920d8456482e27a8035241306ac903c7150ece0c42902d12f0275480e38a86f9010d0c862838320a4030fd48ffc04d06650d1603a8549068947f615c82c716e547ee31791f98b3215028fbc5ab0bb147d627d8316a3e70b7416f91eb819a16dc11451e58a9e15b28efc039063547460188cb8a25b068c38880828e3f000400181e10e3e085268fc72d0fed34562d6822295fb0ae457e47118dee1c42505c6810bb928265058a090576285a682c0ab1391340627f8377062d33fe283909299070fd484e406585ba0b7c032916f1a010196896869f05be1ab416d80651a3e08d45778a8319fe34140e8828719062c4c084863c99ff0b7c89682db00ca347c11a8a830b42477c14d8cff0c6e041c68a8605190600b48f54cff8d3e1ab468d863903aa043c6414065a3be0b7c16d8cff045e341414d81070c0a18bc6418d1b005a47440d382e105b6019267fd12d1a0e0b7c16e8aed053e33fa8ecd1d90535477e27484f523ce342a8edc4d5216944b68ef81072259474e2808318a25b479468a82df23be476c30291d305ba320c016916f1a0244b468d862f1a3e13cc2d091eba3d647c62e491ef8fb647b638b81aaa3d70f8468591e989f6479e01d900ca25b00b416d91db0c0a474c17084ef03aa1f14032c7150e1e1bc437080650a6602a489651e58216477a8f1c4fb0631477e68291d305b6477c13d8afea3c316ac85251dfa3a62a228eec1d31511476e8e982df05b62c4c14d8d0504fa09fc54351d98d3e1ab48ebd1d50c75474e8e98d010462341a8eac10b0c71474e16e82df22dd47460ea82351a3618bc68f51cf85be0b848e6c04b0379472e16287e2a3930b54325870aa38f471c57f82bb15ed471e15f82c5169d471615d80e50bde082413a825d0fc61cec3a851c1a382470e8e18bcf0746277a8e1c3ab073e275a8e0c9e117a20e845fa5107a20e069a890c5b5224146fe325866ea37b064407684b70d3210228ddc195097546e60b28448a36f061c0a351b5805a074427982392367018c8d8c71d035146be097865f088945a635b9168a35b1b4431e51ab812a025c01351a980d2019c013513d8d9644f28d3c1190c960aa23f3c1970fcd46960c584b6a347065481051a18bde039412f519f88d62b528cec4f50625466e22f845918ad46665fd839f17a5465e1cf8a48a32b03dc20551938bce1852063c0cb018e05da8c8c46708d21184536518f8d72192422d9112a31b0b740918176a317048c15a518993c62fec1d18bd2a30f30c41d089f0a30b16248c1c0a5072945960729164a3030eac5fb517f8456))) (q (q (ReplayFast.packedGroup 6 0x41846f5844b1c361a9434e84a102c605ac2518d99056a051c34181370cce2de453b829f084e353c6728dfaa0c3129425190611bf6129c8508359003a0f22850d0611bf6136c8505061a0c233da3cdc4a5094e3834196879aa15712842518a6d18a2114c62b50618946129c7fe854f06e60d6c1ba83591b763854036803307ae0c3c3b486fb010e04dc6cc5013a3322fda1a9c4a3094e0d4c1a8800d09960c6a672c4a509464182663c36f06291e6e1f58dd48ddf1e6c3b040818102128425384a513b62f941d08bca81030804663405f80be020437b86ee998f331c2528be6998f331c6724cfd81061bdc3714cc7894a129c6634ce5894212945f24cc7873e2f2a640c03f0ffd1f2e36182e88f93443c33646ff894a129c67b84ed0f9633ac3e48a0b0dfe1844663803506261da437981071902404c3b486f30dd11bfe3e58ceb14161f2467b84ed0dfd282e1e9913319c91f265058cf68dff1bfc3e48767006a0c4a505c1d3198e07540838c808f97444c67b8cfd006a44cc67290eb09da42ac37987690f960c4c37f83d70c0a282c6784cfda266339467b90eb09da33f401a83db06261da437990aaa267129425190eca227444c01781091901444e67b90eb19ee13b4889511f8b564282889c22b03521c5437890aaa1db030c1e45061860e4182875c1d3198e07540878c80997732ec66c50ab894a129c0848c810dd2404e0318cd9007e32ee8618cba9ffb128c2538e238a9e0d4267fc04d065d1bfe27684a5094e33fc66c90c30dfe32ea6f3c6cb091246926ecca6d1ba311445324dc38cbe04bc15a4da38d7219248894d9d80ae43b26bec49908c616fc3fc90ab0c29357e8cb8a3e9aa31b3c3204d49a29e14b26a0c15b21d534ae36890d0996714546594d178a260cc268ac261044133861d8844b19c1342e305841699db194c2204ce18882109c1b38c0e99b7109c60740b98a9e0d52037c2ff017201bc36e4cd5891a049424a4cc3824a112265ec6bf208532e60998492996709840e1452f8a0e14ba653c2610449328e0768404993f18048ca4b2f802a0d5257cc031005a388a38fc0bb0462085457c81aa89831c7c26081a50e1a40543978b2e8e3f084438f87330e26068a64dc24322ed0836661820d0462332264cd12b09ea00d40d3420d999200d427a81ab0e1a4054397820d197a019414f907f19b62cbc1258cc50216339c1ee83d319da33842d58c8988664292597c211041e131400381e0841b00d427a81ab0e1a0be403282dd05be32f414f820d165e09141258cc4990f13d401a81aa98e70bac3f2861495f31cbc3864af187ea0e52576c17b22652b763408adb89fa1782106c06505ba0b7c1708af115f22b741068c728fcb1d6c3f24a8595b62a145764b7996f22dec2298a2a950b06bc54245c985822d4205ac207016a13d42798d15048636f205ac0b50b92333a642c2bb0b8d31ce0da81db098d1fa6100853c8b930b7c16e916f045600d48f782df05ba45bc1158dc7099a167426a900523e633cc6708cf907b61724302853e816b47cc03282dd05be072c6678035200a371c8b7859d045608fc3e287150e261c3c37887cd0dc21fa405a803f00c51fa603285090a46424c0848d06816b327c6598c9b07b61722032c0b500ca473c82c82e105b618262b282048c0f404c1a1457185c214ae16d905904090cee2d5909a85f7481c0d440b580ca32e405a425f80e2349205acd17016a071627784f51b6d02d668b80651aa202d48e78d0b1ba236dc6568041006a0b7c17081bd037e489400a84d30a06353469881ab1b2e1c3414f9015201e41fc1928de706f60d5205ac0651a2e0cec6a8869f0d5a02d430282fb0c7613f42ea85cf0ae2368c2b88d0b05be0b847fe8199006a06a46e187150e1e1d9c37081c50fba097c28184e70a9e33520e2cd0b05be0b8490c8c990a56012c2c681c50b7b134c2b6457183a607548e78c8885f7019468b82fb0c0a0b7c17091cf037e140c2b8825f03aa376212fc03504bd15c6170806505be06fc26491cf1a2e36f464985d503aa368a17dc60505be0b848e781bf244a140c17d8c931a76075488f920e85f700d417d825f83521c3c3709092816b019468b833b1aa2329c6a482f9006a0bec0d4870d0e2a1c3c807872f0de21d9c3708c850fba1fa46438ca3212614b430386090b7a131c2b886e904e6019468582d118e634ac11f85471a8235f43fb829f0e86085410880b504bd328e16f82e10a0606fa643cd0b05be0b8464385030a0e07146af803d2369321e849852d0c1a357c020839b064932166a882fb239e16ec6858c991b86328c64d42fb806a0be40ea91cf244a486464385a1190a06ac386900f098e152417d4d499a2e01948d980651a2e36746a481a89b3b345c6ce51d99b8e091a6cec7150de201946858d9d239e324c01686e8a367075490d4da380ca342c68b8d9d0a0e0b7c17081a50e1a1c3c80786e10a5a16342b684d30a9e07146d1803d06fa0c92653c0651a2e0cec8d98ca6a3ab1c5c0d251b383a607548e78c891bb309146594ca79a2e329c8d98c93005a37628d9d1cf00c937660328d171aa2069438a86f11a161ba46ce4dcb89fa176426d856c9a9300b490d4ca780ca345c19d8d511a1600d40d487150e261d9c3a683130622329c6ec8d2b048635246a08d7d1b960a7c237846d059d) (ReplayFast.packedGroup 6 0x1d7281cc09b2071433636690cca00f128c803515f806a0c428a8d15122be243415c886ca2bf0aec163884ca2a323b449382c1109d453e2788312a27710cc1ab5113817a0372875c60122d9430e28785110d61424e2d682410bbd35f620a8d7c84bb17a412e507188fa4532830c125088940f60c584b4a05b135c26785389fd3152c27b84e69c37145c1984e1580a205da706c3a707562f0a6fdcdf300ca35bc6988d4d053e092c2604df380ca072c0e38d6e841b08346674deda13e3fa40e14deba242089a6f1c4a7013605da6eec4530959375671a82311c9d373e15b82b9142937262c084e69b8b11e41a491631b7712e40ad815f088e1a8c38c4d998b5a17626cac07908720d5a6c2c035242535ee36386388fdf06343f791a90946457a6b8c45b0c9245d48c787f3029244ea6b0c18920a1353e0be813a9a8716b42ed4d398f261f7a1c0c3810f7d0d4e1b98352980b00b46024d1d84c20a6a0d4c1d50351345628485071977148c18f84a5094e32ea38ec02d007e1c740314d13806a489a682c31f1a0a33c237fc31f077e1bfa66dccdb045e08dc69c4cdb9aae08c469b436387ae0d8c66d46ff8dfe334a682c6ff1a02334a043c137010d339622f846b18993276849914f06210c7e18f8ffd06b600c404084ef19ca1da41888c9c99cb128c18f84a70a9e0d6400e806d001a3ff41ad803101021bec38b808719ee04cc11580dc993b128c18f84a70a9e0d640368ffd06e62c7c018808109de36d464e86f90e2a069c60281d3192e041c6ae4c9d86b600c404381371af5313e11d8cf698570df41924c23a2a2021a610c72f04213016277902c96f313bc0d3479b81ae124218fc79b063d27be1258d0e8f3727bc68091330102128425184ef00621e6c340848d09220d6c0998b790ed20c446d38d3f1af601cc11880870e2233da5bcc03109de1bec38b8087034e33dc03981d303962de23cdc031010213bc6808c051b821e6c3b48717034e074c0ea8d75020e32da602c031010213bc4f78c050f361da438b8cf7183308ec11a8d38980b020427789ef1a02369c6d68c051a7e0bf42d2823519ee1c3426385491a5127be68080810d4a05ac67280c113da0ad4277803113de1c3438a87670f36369c6e08dad180a34a417e859f0a92131a3cdcc190f3637741ed8dec93df00c427781a719ee27bc0e981cb045635d468a8d2098330dac18a49ef806213bc0d38cf703a6072c115823b0442355c1308d0893db16b41218adc8f370d9418843b983061b14177904921810d0e8a88310863f0d0c18f89ef0f360ee434e86ab1a390ee6899869d0d56128c31c83b913da109c1e88c4e93db128470083df095631521dcc4a31c2237cc1ec83b88f370c7c1a189ef2266306425084a509461e6c7088e0107a227b23cdc0810c1637cc1ec879a9833181485749ef810237b460c89ef0c1a182c6b0810b1bc5306634e86ab23ad27be6f691331bba0f640ba84a102c6129c4f78de318aa0424058918693df44cc20689ee980b129425385090a0e343c8618da0980744cc6d649ed884e31342098c448773109c627433d8182089a18fc3430062385c8998df70b3e02042758de500e60ee48798db507b60d9425284a3094e30346078c01062a0eec19e831f0ebd0ee61dc90a11b69140e27f900c87730c241bc43b59a32430c6e7434381020efc61589ed1b6a0de41da431f8eea0bf418f8342876b0d94019808109da447c6fb807305fa129425184a7076a30346078c01062a0ee41dd833d0ebe0c7e36e84c7007a0c7c28143b586ca00cc04084ed223e37dc1e983b494a31dd43af8310876b447c6fb85bb18060ed425084a502c605ac21483b3182e307435b86690fe61eec43b814714a10ed625284a3182a308c1da816302d6128c0a38d9514a60b04164871f1632090c6a54c03a23e37dc25084a3094e158c60183b3183e30141cf8c209807128425284a7182e300c1cf8c1893db30ac039836706f23274276803313da0c443b486fb010e338625084a308b2119460f49ed86ce27b264ec367223e1a94250816302d6128c6d6842719c2307c232814714a530ae88f8ddd1bca369c1b783d706f227b6250816302d6128c6078c1108a6051c527479b884e05d425081630946129c6158c4d09560df41d08dc90f3627b24f7c175094212940b18ddd1bc637941e884ab188e0fac6e283b7016227bc64e4cf789de40f2281c50320e2373a658c5ad0182090c1134b799b0a08c46898d611a8609848024b1f86ea3ff24f7c0ab13dd0c96022850d06491e6e05883b7894a129c67f408199ee41846f584a3076e020470a8367077e36ec88f8dfb084e0f5c1bc8c0e877f13f48f340818d0202040ba84a102c6128c89984911bf6035c56e8d9909aa16b43cd8d4f021604246b88cb1016208b468243b7a0c237ac039869d0d56386c5bc8e15226637ec1db8d011b760f6c58f803309e234cc11582390ebe35c40858e0d0c720efa58fd1331bf634046dd83db20c237ac2798031163e34ce1b28314963f00c427991ec876f44cc6fd80810d3a1aac1db83bb163e3476085863b215d2c7e25084a3189a1a743558e0d0c72104c62743bf894e129404083eb1baa430c68e87850b3e41846f582fd077e1b7401e803f20e232c42818107098e35c419e860f04722c7a5bccb791a65428627f91e696f3)) (q (ReplayFast.packedGroup 6 0x2fdc2078be8a5734ae496e827f050e2cc296acf5b1d260dac96a52df9ee6072c77152dd967e09ec5c7450f8b22143a96dc1d3038e3c0a96cc1c71de94b5e28b84e6a5ab3b8c7498f731e1a00c40e5912c9dcb3b940e58f76a53f4b4c20a929ea5a72f6c5ef841317ad4b461d2839b12cd2e5e0eb8b698e361d5254eca9d13f9295e5cb8b690572295a54eca9d05722aa2967c98d132e0ecc4bf49318ba224c46e452cd95822afc1d28ab4a597041c9234e1b809a386a964c5291dd94b1e1b58d84a58b13fc18c52c380964aba960c45d08d2313217dc4f5006a0bea95fc12b05694af677481cb1f0d3bee7e281cb1df53b1674381cb1d893f9673f81cb1d593c267f281cb1e11491e1009246952b09f454a52bb832a4192923c1f7031a490483380b10b16491a5b3c2b916cd44ae89581d503923c1a958c519037d3bb6958928e9c9f3bb40e48e4ea5732a9c561827d1525441e10b90b0955f0d948834a0394062aba95bc9ff05722a7a95ad0a9157d4ace73881cb1c594ac63ea9286a5174a2c5e1517980ea45e2956c3e307ae39b2895ce2f039639ca742c1c91d09064e0c982f49c3b38740e58e2490f7321c27a80352255210e4218893030621ea773c3db0fb138c677392ad03a6071c71852ada55a391a773c1d103aa072477352af8a320702956c1cb1c514aae02087fea553167c2e552a7a54e394c0e58e2aa54f07240ea8ef0a54b2f745e4839f17b54a8e2948bf6a54314a430b450f8a1e2a8e27b853c94072a8c15c8a02a53f10445f2529d956a2b041cd8ab6a52b390c0e48ee2a52744a42114aad85724a52550d293178128065568a0105722a8294dc3a512792b5e5618ad7157125061cc8bd09263250449c841512614a665618ab9082a2afa02ec02d00b9039e07381108b6f0f4c1f08e6c819b16dc066512d80e244b2847c3070786423a94bcb8d17020e945c54c0f88a6303a94ac11915d9185e35f861705dd4a4e7f58bf4a5132e2c9448b8ca5230df4497414989de0522947c6c305dd4a3627a9106a5170e7c5dc5289873e2e0a943c6c30b1d4a1634d86a92507175431d50d98d86163c3ea90d8a50305740b680b096ff2dfc15d82c714492dfe5bd82b914f510b6324811b08be10b2514cb7f05760b1c5144b7f94fe0ae45bf527f83221a6c154c41d2041097612e814f055149f62df841508c645a2872c6b90576441487291be8c2f1f9430b51a58fca469293dd037193d49e615e82bf14751cfe394873ea12b0b2484a527788aa1f0293ac5c10d6605fc14191cb24e71f948c952718a9615b2519c451146549be2b384e6819b03341e6526d9a222752935c6a30d52417e10b905f0565488e35186a9244549a62e8821b048d162e26c84df0b15499e35f82eaa4830c0c9205265946a2d4c1608bb2a4c70aec5105241860a4904930c09b072146ce35f91b2a4b7114c2328bd8976b145c1964b558992496a51bcbb5146e0b045aa4a2b856e0b0c1628a2aa4bf1afc3618bfaa4bb2e1c5c784111709496e265858aa32f0b148cb524582f60b0c8989244a483135c92052598aa20d5292bc20922c949562348ac6a4a7034401352398bce48e282fc16504d9377624c905f1bb94256324845f02364252928c307235e266a927c15d04d949361618542a49706bc8d052498a1e14f2923c0d101b246aa922c17b05860baa343c28d0d0d48566e1848ea1fb0a0c90a47e382f60b1c3f187e524651f0624f91050c9a1f0284ac13b21fa4252921c15d080d487e238921e8f731acc0be87b8a48313742c5523f82320af409d523d842e0aca91dc199033609aa3dcc2c908d617043dc84aca473472432582c10fd619b291bc49d216e19243e0c7a50f8148d628785388ed700b43b58c049b9316146e452338d6616fc30a5195a33646548865231860e0c0c201522f83360c1c2db84e6a45b086c1364687843643fa30dc64d023a10b230bc61b0d0e185a915c2bb0c9648a62df866c936705f44d952278b86170456a47b98f721edc3f087d70c2a1a2c84a522597fe2f842e18b14a44711240b2840aa443192408d921f8cda43f409d521b8b8a2c4a877c48321dd486610b9032a42f03dc13840e581ca0fc2824c46b058e41228d8c16504e101768d8805ca42b0b0c8245213825e049c1e6520f805a3014020876a84df03dc1375107806a441a903c17b058e1f8a8f6c7a50ea5052601881492439475e018808502931c440d341418c6e150209fc13f029205028e7c053038546f681b8270a36b015c0e0426380a6098a8d9c2eb0fca18628d3c5e91af90ff602a83fd0665469635985c10c29098e13181c2a33710748b5519981820892824d0c120921d7282fc64d20bd02262f48618810b022400080849a2f013468b51978b820a0c7aa5195809a0cc2321cd4906210be617c86429ae31ae46b84c9d89da327238fc5a50e3d1d0624e8740841b02d4106408780e2021a6bec6b31af93eae2098faa8ffb0b843fe514f87c2453a7f4c50f1fd137760be8ddc9b0b13d46c241a989de06a2699c0331a65331e0198cc69a370b6468d518788a6466a882c11d220942de22c90b68ff312643fc504b85b2412a8afc4f522bd33862378ce095f300d457c5177883a46f28b6c2c1234d435e0c590d6a1e305ec87851438316450a871c47f21c544360c8910ca2171204885475d8d8a) (ReplayFast.packedGroup 6 0x126420c43bd893a126468542f987be11da01ec4ff0079055e24d84990902121c5f6403d996a00f40ab83bd06b6133427b8db919a20d846d28d79189e1c3438a900f0f420c8417c8d9f1b5e33ec6d5841709d302ac261c1091929105e24e859f09ee36e46bc8c4f0e1a1e1424d83c1017634f438a80b3000e4c6c38987cd0df2405411d8031099a13a420b86630b7e01fc09982c10926349c6e1908d044e130c11f8e0903a6356a20bc59f0b8e18340858d5a877b055c01e8cb519a235e427b8db918e21334264849f0936125c24c8c4f0e1a1c5480787750f420c841918d9f1b4a0dd417c8daf17722f045df83fd071212c48a242f9893a1264305841707aa32246d54157807a055c27b8db882af00f465a8157007a36cc1b68cd082af36cc24d849d0932055c6d7860b07be105c17c879c82af36cc24d849d0932055c6d5859f07b20ef43c382f98f5e11d43338d7882af13346418d9f06421dcc38b8cd1189e35e201eccb5007a055c17c4507869230a217cc4e91ba60da401a82f90dde141c70246ef893a12641f0860b0dde0c4a283c4e9006a1b9484d8df485f300d46e685070642403c3af82f9062607540e983e1195235ac0878e049ba7457c3af900f0642126c24c8dd31b9a457c1f187650f6211d43338d7e9ba713a437e8dd319d2426c81fc0350dca338a6e9c4e90dfa00cc37283110ed21c5c6c7909b1b7f313c6c44d8f989e363a67dc43307ea0f1a37ec49d09320f84305830d0ddf1bbc20b4157807a32d426684e9006a1b946df815706ba374a0abc44b19f615a4274803506221da438b868f029a055c3448567180a321c056823b0dfa1f5c3378bc69b7f13a401a86e506d60c443af87690eea1c5c62783231b060dd424d8d8908662efa191c49f093636fa01eccb5007a13dc1914dd399c6322466e4caf99c6335c6418ce8864713a465783231c260da41f18763015633d2191c4e9005e1b946fc84cd214a127c24d84331bd20d743ee875f0eea0d040398cf4807b00f465a406d89362f6201ed31d09ee457c3af900f093e1274036803d009a0c8c6e9406d89d200d43728df9018600dc63d915f0ebe1dd426884cf093e126c24b802700da0d0481f8de88dcb0f6c372531d86d64c72372c3130dca4c6a98ec4f719e94c6e24d849d0b3e0ef23b1c49f09320ebc3b1830ca137133426483f50666005c84d531986b60c5a190c49f093a0c826dfc073068132d698c8cb523ce36fa98cccb509fe36fa98bc0c3004d376e24c849f179d33ee24f8499263132d667d8ddb196a127c24c915f0ec21e0498b83ae9bb7376c67dc36b19f5376e01b849f0932457c3af8761201e1e041d780a900d6127c24e803d009a0c8c6ed5319a2be1d8c1d75317815633ea38ec1c90e39084e2d28212a5fb10d41e683c90bf245aa936c41f25f930860e3824b0346130438684c5184134469368d1117820e845dc53158b9a174c6e4522585be17dc35851018aae440229bc057244914d629b853509cd489628f8330a43717f420451f1a242088a4d8d22524362c242e08bde930313cc8f848cb930226144d885c31195260690d89810b8222f290dc5bf24353b0e2d985af0d612a5e2fc86b10b66102a1b1ceb71d863abc1b18ebc8f071acc325911b152e19b23b1c7830ec54c4e2d485a70d6149ce0bf86bf24e60bba988c64908ae19a2845c0d301b602826b4c0932115359e6b48d6702ed4c3e380875305cd4c362f985f109cd49be2ac926e8abb1b3c2ae85f10b9a18ea985cf6b1eea0f6c7ad53098bee429c1498cb123594c1e14b8540a60b0a4c40053039a0e2c4a980c01f06ad4bfe662836b1ab14bf62fa8408a5f7170c2df8b1486b3153c1ac52f9865a2ed4979c51b0d61489e861853895b3489c56c52e9a38e4ba2975c50306f14b5e3688421096d44e606a80cf05c202840bb812121f12b665898ad30b8a2b623f3d2eb03ee1f9a806c19903e51f9e24387e720190066008801900d54036975913925e61034210841d219e150406b810b021240348c28d9d1c624b5a806d2f3031644e42438421219e042c06a80cf01ae177484b92f725f2403426682271e454be6243818b06f2156c8a1814702420d6297bcb1113924bd61d18b06a5af4b5c56252f3890e40f2975c18b090e4bac25a52f180a20cba977c2bf058a2d42975c48703164bac0848d41028d4bb60bf82eca5d744e49738204a5d32e4415b8b62a5cf042c83c52e588ae0ecc7ee4d1f893e0b642bc8d1f03d94b8e26a8538a5c32f244ec83a317b94b5e96b8a88a5bb01ac023804d07294b5e55d8ac3138249d455352d5809a01aa950c28725414b4e06980db23550d462a983509ac30a546b051bd81ee43ac81391b523794b2e0c782f4a50b03ac138526583221084923c6d120414906289853c93ef0aec4fb4e1b86064b5a559ca9b13f60ae45534a9993f22acc1608a9894fb0aec53e4b7f96fe4992498cbf917160b1c52341938ace491c034856b0636158c965850f250a019c0c9869b0d5202a496991a303ee4b0c920880112624ae4354916b0a1e4a14115929f25a924c635488010ab2143c94285670a2e386c1999083245e091c95c9285045624c496a4fab889a3eaa916c5fb2459453e017914e835300b40d446878bf61a1a877c65321dd09be300826ea36b147c8da52d38212491a94fd2d3253e)))) (q (q (ReplayFast.packedGroup 6 0x13c465a85bf098513c624e8be8898712745f544b1983630742df8c0c8873107424d849d17c6001421c915d1b7510e620e843888eb0e3c38c83f50652059c1e28448887b488c1c743c58cae196c273401f8afe1c62002c475083a007c01e8317003e12642588005196a130c278849f0932007c603849b183e0d3c4aa8475000a0c1401e8cb5092e0fd41e2843d078630446e483e3072a31e4677815f0136279c8a58ca889e330441ed83e31be9130e65a8005003e11d42588db30932127c603849b183e35e43338c270ca61a0c34d8cd1026e29548308ffb15e112c600f84b106d20db426144e989e60f64333823b2551130e8798cd08963007c01e8317000a36cc1b58cee88eb0d0424e8bd7000a32d424e847508ef12749328be888eb16fc0c884b90d962faa21cc49f093a2f2a00fc005000200f465a849f093a10e41a4847708ea007c6144475893e127423b8439069212c461b8499186a00f465a849708ea30e42df8c288963127424c849f24ca30d223bc4390692127c23b84b108362f4a258c49f093210e41a48bce88ef10e41a48005000200f465a8477083a127c24c801f185911de21c8499093e0d2420e8605196a11dc61e85610a8111de24c8349093e16fc6164475a27a1b2c32981610ac2489a21cc0f10645106624d8bec87f3026c1ca401f9c260f8c8f38db8800b32d424d849d0932001400f83f918ba12146228c610b7e499462f43f9893e127424c8479069230d21decc29186e16fc61c401f800a126c24e8341003e2f8a1a0c49d09322f9200fc005093e12745e58005003e10cc01e8317068232d421b84af08f60ef42bf926524690ef624b849d072a05cc358862317ae2fac2df8be8875f27d42df89f28683000465a849d1bf236e41ed8bd6803f001424e849906822f9421c843708660014000803d196a125c25884af062e0ebc1c48387077a0ff48ff817718e2007c0178c68877b125c289851b18f61ac21d7c497065a4be42898c7a86830014191c49b093a2f8a190c49b09322fb217cc6a9070e102a002c00501e3126c24c841d17d900a65ec8bf30b7e2fc2002c41d0009007e27886e518e900160028cb5007a00042a7802906ea10dc219806d07b637e463a8305092e1264671836b12aa0be42cb856d0cfe1ac41c39128800b32d401e80010a9e00a41ba843708660c1424f849709320d54002801f06d633d46358ce305f20f6c2cb856d08f630b2014c375083a32d4190802906460012014c321007a0004219831718e236e421b854f060a125c24c834f127200a418282f901e2102c2898387203a14e2014cc71000236e401e8cb5092e004401484f30ada19fc6bc9227218608ec30291ef20210c8e24f84991fd630ea190c439086e10cc2a78001007a0c5c6dc832118e20c1424c841f020a1e241c4929312720be2190cc71060a127c24b849912ce165c17cc5110bf2139a036c49917b5001624f8499180e11ec20d8c01181616fc604400185f20fe4002835b00da0c8465a80010ee632d2190ccd11b4a0c8c3bb87810682130a036c2f907f200141ad8cb509d6126c24c8375075e01b4186875f0eca403c3d88321077a373466b8477026e35fa1deccb509d60d6c186875f0f0a4c6c3b0878106ea106437783bd1be910661ad8499196a13ac18687650f62126c23a866719960d6c275830d0ebe1e1498d87630156323c1de8d8880db32d400283f905f20ebc1ba835b093e12746688db30832367c0848c9506821dfc3c2931b1b560fd4283806c8833126c24c83210ede1ec43c38476877b126c24e83f519fe0d2462243af86b60dd41de8db307b236ac0618cd1093e127424c84e9075e1dfc80783211b3e0fd464183c909aa0d2490089e9186a0654058805106690ef627583e319de00cc18887610f02042437742f987f200141ad8cb5077a0dd417c84191b5e0f8c702441989d61bf41ef8db2877b0d6c275849d09321db430586fd19a2369419184190ef10be61fc800506b632d427582f91b5e33a418687690e2e363a17cc00506ea0fe41ad8cb509d61bf41de8cd11b661e743d782f90f0f04dc6bc476d9b5e33a43c38de08ddf33bc1a08ca887f300f48f34341893e12641a043ad8da212ca1a3c54f09cd0d0605583ae800b001401e8316800b001465a834106d60da400087730a9e13ac677903f086644ec00e807700f20d1c67483e100d90d1e635849707920fe40828176868300d465a84eb0dfa00043b9854f007a127c24c86e506221d7c3b48761201e1c5c3c08321075a16342b6834719d2338c1a08cd6868f0d1c6c78dbf06830fd41a04347989e35fa1a0c49b093a126460a8c170ca610cc3658682800313ac1ae87870dfa127c24d834706221f74186800107b60d0467187770dde1db419043478ebe1dd41a38cbe8f0f00cc52883228ee73374275836b00660c443b48717189e360a378c5930d611bbe6578cd718fe13549008ce8882f00c43d94347893e126c03a8549068d018636591a2800b1bbc64a8c0503aa00b465a84eb093a1c3438a870f201e1bc437083211b3e105c6d780051b560fd45de8d9d1a1a142401f852d07520182002c7150de21c343c2849b093a167c1e0800500c202ac66844178e2a1e8420b8cb48ddf32d40848daf0c16148c0838d5b0c7e074c56144198f3e106217cc49b09320be220bc60b093a) (q (ReplayFast.packedGroup 6 0xd0201ec3210646001434d8697007a0d241c78c83025100f600080050c520c8c20c86c90079106600080050c520c8c20c867d02ae176220cc321000a00048ae84fd0cf64792200c3211b8a001436586d50da2372c0004321893612645f6800109fa001436583210c0a0c8c2ec80008643126c190926517e10c8e00280010b7616b419184010da21b2c36c8419081a107434c869109360534344849d18c22ebc62f844318e6127424d8477175d106600284010db21b2c3688323000216b434c85bb0d1e126c0a68689093a10646308baf18be43a42258443087211de139827d21fe2d32221c49b093a0b1c15d8a6f1fea2dd221cc66d221e499a20cc005000216ac34c90828803126420c8323800a1a5c34d80010b5604a41a484db0cf6166c0784129871e1d9438c40f189fa15b2002c12921be04a407880050936127423d8be281e31274078800517d503c60948005093a0c8c86b80f114850fee3f883c18fc248ca078c00101e218140ab85d90b4e16ac2d4859d1b321774115849b092e12741fd86b118ea31b405d83c10f161cdc10a82c118dd0fee09483231b8a10e21fbc27d0fc50c8e0028322878b0a2c83c43bd825e0e3632f82b287170a642d143878fea0aa63ad82ec81e303c4094c005068103c600284768053144c8ff40058052126c24c8bed000a057c1544029800a057c154800502e6125c0008029262612640788129071e0c141c383f71272055c3bb43878052001407885f50d4205cc24b80012626059c6a2844485f32f044ef83a917e904a635084010ec903c60b9816d092e1ac407883030652126449c8157078903c6205843b071d00f627e85d8805300140b686a9071a102420f86a9000a05b41c6840b000216ac1c58d450cb5001601484c301e21264002803d0e31001600280f1098600a417c832b07ea000424c83bd17821a8c1c38449025204b4221830308fe177427880d9004d0ef620f800485f312641c8803d86922f02014c3bd000203b401483fb07220e5417c85ab00790fee00080f1096200141fa83fb0ca20e1c34084428ca3194c00084970d621a040b484448053130c01444f189a2138c2ec44b1800a107c1ad8001096215fc6e544b181e20d6c258834f060a130c0028001092e0e541fa832b09fa176427185a9262605a422290f90929130e20e800489631c6421cc1570afe49c2078c0f100090f0e27c85d8877b16141948394875f16ac8414005800a126c24c906b17d90d1e1ba8474807b0c1427e8346800b000424b8499000a1c641ca8305069a0ca40ab803d09ce24e425984330dca351201ed3130b56169c0b78406800b000427e8001007a16ac35492310b02161400284e682af13f4000403d8d521dbc3b140058afe00141ad8029096611ec9384029893224e2002c4991252371449c400182ae00148358157000a43a4002802902ae00f436586d520d20004349849f029a11f41de8b9b186630bc1d78a5c877b127c65a81570da21b2c01e86d5078600148348001077a2e846218acd0d2605341438eec877b127c65a81570da21b2c01e80290daa0f0c23e800520d200041de43c3988216fc61f43bd8d26127c0a685bf173e29841d7c2c721b10e4e26a84d906521dda01ec03d02ae1b540148dc50d96479465a803d0002001401483930d36055c36886d51b8a0ebc1c78329062e14e42788bba875f10e41c78329062e14e41e1439382ae00a401e849f093a0ebc1de869b0da21b543658c3718c6371460d83a913e647941c943bd800a41ac0ab43af82ae00a4002803d196a127c24e83bd096216fc1d784b3204211ec0af8c3908721c621d7ccb5096216fc1de81570052001401e849f093a1b543658c391b8a30741d783930873194421c44b1893a2f5a1dec60502ae00a40028cb5093a1a6c25991a308f211ec25883bd0afe130c1d7c6050b7e0ebc1d48c648ca30d2418b44478252009a21cc43907c20f7c1ea8db3086636aa21ccdaf07b60f8c6f884331c090f0e21c8e0a82af127c24c8bcf00520014000803d196a1a4c24b814d09321db41838341078624e45ed8dc90eee100419483c509ce0d3438c816702e6026c22386b113be19445fa83a91782055c8718bf90b7e2fdc3698b8b12624362328c497093219443678bf90b7e2fda3bbcdc9071e0e541a6816d2436139a3b9c57f24911db624e849917ca00a400287630eda1aa43b7c6a3070e46e4203476d81da00143b18329060600a401e8499080e1a842fc87650e320d3449c84e68ecb059c1c484488ec71014201816d0d520e5237ec19109751b9692385f52485188e88882ea8a0f44bc1754475a602139a21ec6cb20d500a624d8cb5000a0c8483586d10d9600a221cc3e11b71001621c849b093200145f6406d871e0e44354816d081500163118005087201b421e8307007a12641a089390a0d10f624e8499071e0fd45f2406d80da188c21c8005007a12641a0843d06061b9438c847502ce2694377c65308911b963118005087201b42218001007a12642bf8bf908fe0c5c5e0924909e101b621c849d09322f9465a806d0b7e10e424c841f17ed196e1c783910d464552221c44108861a8c8ad4657825e440a311c4391bb501b621c806c8a0f0f0c6e44439a4ca10e21dec49f093a0ef2278cde906ba36e2261c9eb0752312221cc41d093a10e4191847b17ae) (ReplayFast.packedGroup 6 0x339c0a38ddf026e109c509416f8166000c09a856b201104d605b80b3000600ec0b0816902de37bc06180dd026a051a0b7ce0f05ba02dc16f916f1a8e08c4059800300ca1a9c34f82e102de06966808e0282df13cc225866709d21a0c5798adf0fb606bc8ea40b780ca05bc0b9816102d208ac05b8d4723e637bc09a8e031b1a08fc1218d671c1e071c27484f323aa1f6a05bc0b7026b02cc6808002816f02dc0188ce6816f380c0b0869f096e3634696829f045601940b786a705ba05cc0b48c211ace091470786830b421ecc27986670e262dec3e6874d0b96119416740b3816e1b8c6a3803509ea363467381351a5a08c40d5870d0e5e4054038829f03c21c7c83f84c51bde377c10a85ab086602cc1e641359c061b8c6a38231006a13d41b781ab0e2a1be40438d2c816f1b8c6a3803509ea31dc03282d11c1e08d42d08ce71b1a1ecc3868713202a1cbc3e6874d034a198c2e38d2d0b420a7c278908d2122085416782cd04a609542a2854703ca02dc09a8cbc834b1b8c6a38235258e34b427a80350f661c543b386e51c061c4c3a686f90e1a1cbc80a86e31a8e168411a8c7700ca0b44038829f09e24234848907f042a094c12a85450a8e07946ef80b7034a0dd436c8cb88dcb0f8c66346e385ba0b7c371822b22dd1b8e8f98def0dc6383c1ed8309258e02d2371c2dd19611b661ed83e31bde10cc7014693894a448a348c4cd0ad91a3e48c8887050e25ba344c037262d19f60b282b28ccb1ae408d845f15d914be15c90db023245f20f4c575035e14bc0f44651899213542f0425d857e09722d1c1250906051a297c73f04b513c62d0829f04210a4614884c18bee190223bc52903ad0d661ad81a2842702ec10942e59cfe0d7474042cb86c23e4a144c54f06ad097e12f8e8f06ba3a4212fc36b06c23d5a128c35906f1093e2788246847b03348f08246810b0dac042420f87a60f8475e407f806206ac388807e83bb13dc0ee856c810b0d0c04241dd89a6132c29d41b589b2134429d41b389be13442b641a389ba133c2b6406fa1d646d4137400785060b142e0823c800735dc69282dd00060a7c69d8007196236f2003c003053e34ec05a803105be0b748f58da90b4608ac03284f30f66167c38987cd0e8a08fc6e38d5909aa071c003806f0c0a183485a8db680df3214144400780060a7c69d80b505be0b748f58da900621ecc2d1822b047e356403281c70e261f3438690150b3e13cc17f825f0a5e001c26381b503bd001e17082db03b62a02001c5a3000634ec11f82df05ba000c69d91eb1b520bfc05a803104be168c115806518e20b446ac81c703461c3438a8713202a1be43a681dd03c2079c0f28547000e06cc128824f001201bc05982290b5a36f40d2813502b21efc172866505990696167807f059619940bf9042800f01946ac81c705ba0b7c54740038b4608ac0328003000e35640e3824b034a12fc26040078006001c0188cce800f168c11581ab0f6607148fd8dbc8007168c11580650e1a1cbc00180071ab1000e1258c210006083a003c70d000e12fc32840078e5e40542d1822b03c2001c12284770429194632881071925194638e80648b47019416e82df05c2168c3288d7704622a12328cd770b460a7c69245a385ba0b7c8b78d3a8a5f0aec13e85c68987142429644b185ba0b7c11f822088ef16846de44438c5a434a200c0372226050c8154393949e304c2358c10800b1294253800486a7145429e4315862a0e4c2cc8aa3062a0e4c1a98cab0a2a34640e381071ad90ed62cc91c0862b33c418a8db523d20c7a18ac353195633c401884f5034e1c543b383b51a660c546f243b589421aac25383b51c2e447c6fb83d3063e381c68b862d25250ed61ed8400862b11dc18a435399e20ed470b84431bca12c41a98db4896334bc03884f3006202ac23b91530fb9110e1da8e1709e633c4018807308860e4c0e48d190a2a12c46da8365083112c627d84978b3214f2221c0730062069c24b87151b6a1be418f84fb01564c6404143b5876a110a24bc4f5155d0ed625284a7007e01041da444399e2110c23b83611bc911de1ad8ffc888733c4352816b1a5e01c488f8df705fe110c05d8d4b088f0ad4658444380621b8c37b8f2488331f743b486fb1e4910068998df6872702040e981d51ada041c65543418dbe3dd47b583db06470c5c7ad432189fe479213cc4ef03aa3014398852e84bb09e4104864b0d66170412e87eb0cd5097639d874704b90be6235817d22d1055e22b87ec82a711648ab414d8f4a1e5201ec2e10b0e1ac2002c5130659000601e8001083a127424f800517950006002849f09362f340ab803d06820c84834800500021a3c24f814d0d12127417c8153173a0c8c52f434188fa40f2191cc39185216ec23882c724ca177461b8687087209f45a1415382a6000217cc03d0002064417c43218d9611ec25942f9a04212d4923867d0bb104b6096844682a716ac2d3908282534564336403d9bb6001600084fd007a001434c81292462100419083230d3612641c98153068224e4273834d0e32026c17c4341800a0c8c1a0800082a70014200832106461a6c34b80010932458c1a4910b0cfa1c642ec85e102ce1b4c5ed8bf9093210040028a470d2e00042dd868f02a605343448243243e0acc5bf43418d9e1b242ec41298802))) (q (q (ReplayFast.packedGroup 6 0x27d445543bb8776103c499408f811e023456c46f5877624cc208926512850eee20683bb12691bce1d488348dd30a5483c467d92fe0eac41545cba40a4bb22d2c98d040620b2286c57512d904ee0bd811b0275139632486b90cd9131e039854903c10eee181830719450c963a4916c862705ac35842f782460aba135ca85150212147fb41a183420c0418285cb1f5e0d84754424183fe244a0d5c967126106860d0830103563e0c8af87690e2e090413584e1099e15ac2f0426b86023e0c64380451f3e08e40838f4e84830c047c183071f2e09047cf83db1299090627084cf0bc20c1c7cb83051f1e1a047cd8a511fe506ae0d581a1004a004c06e41ab808a0c04182824103563ebc8af87690e2e321c11b81071ecd09060228301060e3edc8af87690e2e321c11b81071ed506ae0d081ab116e08dc11d892b008a1384267848b0bc2041c7ba41ab86020c1447d81ab03bf109c1bc8952835701141808fbd22be1da438b8c87046e041c7b841a1834208ac1828c870e2a1d9c2e5915e83430c04115887f03be1c340d081ab00623aa20d0c1df0dea0c041828faf06063e9c26b84ef034213cc7df8fc10b323aa4827902d00e63d6c2ea92d903464994862835b06fa27d40418a6112d1077e18083051f5e09ac26b9015048213bc2798fbf1f8216647548f1b209e01cc0ef8f5b03c6431496c424186020c147d7826b060e3edc1818fa705ee0c4c8628ef525b214347ad84c70b3e16947e082411e650c4e80a81e30fa63c6a135c5491e3508be10b826b04d21a8433e4045808a0c94272822f0776133c26b853f045e0a5c18943bb877621fc36ec1c91e050eee0ea887e845f21fc11792b2864b21fc19283bb045e074c738422f860a39941818e63099e135c11743bb808a0a347214325808a0a34189c31310fe0c0c1828f671ec64a5486289f525210c4e0e8887e845f14f45159290808b0c040228e5b045e21fc18081d507763efa117c301116e138401288d1044a3ccc11a82091f8208bc4784045808a00d445b83130dba0c94118887f03aa0eec7ce46dd806a0114189887f03aa07440e483bb1ee6098478143bb899e135c29e853f067f07e486282ce864b133c26b832503aa07247a08ed90a7a07e4862432586060cfc79b431389c20094181822506263cdc192833f8dd20c1479d86f30ed20d748af43258392139476c4313916e08c411a8f9f11a222dc10488f109c20094112822f89c2009426780130bc22e6406e4045916e13840128045044a3752022c22f1c8613d401a88b71baa0c0c1838c9f126a0c147328e691cc6138401282f704c2089c716829d008a24dc1dd83b306261d7c80786dd067e0c92117c3071cd222dc2708025060608bc71a8225044e327c14e8935126e0ecc499454784720f6c2a34adf8aea15cc56cc8a113ea252a566c6a10d2e18f2128c47f00420c04245825088ff11fc5284aaf86060c1493046ef860a0c1c3774a8f890e0de2540c0ed150128ae181830513d1207e0fb881e934f28ac4d3886e950b11ec5284a8186060c1c20e8404926f0c1418388f10cae24da53ec1d51d0929be4718c9f1311299664f88d4902f205c64f882c9357056c82849a394ca268c36089aa94cb1aec35e899e94bb062417a481f83ea207a4d3ca5d134d29861d083ab12d9297e4258c9f10bd2976229899a94a30c141838cec946f0e9c1ce8968945728ac22f846b132528ae433845110c5289e513847108d625ea513c85d08c6219a50fc07d0279207e0fc881e9427171490f4a0988fa23ea491c19125ad24662fa841b2461207e4fa891912460e8c40f49f58b120c0c18280a5072d27ce1808307137f3f647de83db1fc123ee0929166917b217445e897b229a22f44bd90cf06020c141bc81a2917b44dc0928977024623ec4f98985137e0afc06b88bc93e715ac2b1894d074a25fa4f4c57f071d279e0529016937f0c0418284511d423e147c8836506f225324dec8d9193e25ca1e3c5b3078d25be0c2918c92cf0b1c05b4931816e28ac57e47e388e229523eec2bb24f91f6e33f86790d611f3e1ba87188f9b175c31f47b18a3618048ff47af851e42b23d2ca9b04ba2b123d0c39f156d1e7e20e90688f3b0aec8df4795889e11a42308a648f1700c401a8ea68f0f0654923454b8a961534358478586d20db4754473789ea1cda3c0c4fd0b5617823bfc5690ab6139a3bcc6c70c811dde51b8777144e0b1c5be4777857229f23b7c4cb1b0d1db636890628ecb16ac1e647638d521a6c32047458b9a174c2734737806a3262148c6d305210276170809d00f205da398cf5907aa3d82107c20f1d720f6c76044c38dc2130a188c36b00660c4238ec5f5080d1c4614f8eda8def01cc04146e586d63a5a371c03309da142432145cb86ba172a36cc2cb1d45199e4df827d1379172e1b58eb28b8f0dd48f2454789ea344a2a2c0ed0bea107c203453984fe2bba280c66909e31f3c2c744e99b3a461225bc0eb239d1116300921688673b0c1e6438b89aa133429c42d184562b62167c5f72609094e2088618842b4c2410b90a6834b0ae486d413d82320b0409e416f8da60e2a0b0d27b206504d60ea920e816702cc6c640b7941228ac93c8a1e816702cc00181a50166000c09a90090a020b7405b82df22de351c11886a702c205a4225816f0bc216ac6f7844506e6) (ReplayFast.packedGroup 6 0x2e7c28688a2848309041f9c64b03061f72154c3830702250c1dd82a907e62624537899311c60536072814d02ad0fce1c183ff05532bc44a183810d66192c16a83bb101e25ec4bb897311b2110408e896107e61d643df8579114a207c15d82a88707250c1c086b30c960b541dd8303060e327c5788383101e25ec4bb8973023a11044b083f30f7e15e4452881f057642a21f9c7bb0f321d3c25690e702960df41f94441955e28ac33e438386060c1c64f8af112860e04359864b09c2133c01085d905aa0c142df8441131229bc4c9815707661d3c7e98fcd0f7e0e0c38b89691456267a220c303060e327c1ffc3ff0702192c4a1844124fa06040c18ad91059110615f80d7117d0ffe578838112863eac1ff82bf01ae230a1ffcfab0bce16fc359864b24fa19b40c081830fd620c440f91c9155e22a42bc896487cf0c041828a8e870300844a342e586f2257a154c27d0eb909465408990811f00844a38133060a0c1c047844b144e117c238897722ce11040ad86970971023e4998119011e192c4a186b3058216fc3c1866d0fe61c143f8878f077604cc012801301ba487c1f3813f217608ac0bc881f12260a541dd825102120682128c03306b644b4862853f1c61054e0368970811f0084047864b04a2257a047c02102a6023a128c02102a6023c342835904820aa4556415382a611cc237898482a7257c238894c811f00844a18303060e09444af894d0d660b042df866d0fd61fd4392875b21e2207c48988a103fa07fc413895b1106023c56f904b14ca054a128c94300420d6412086bf155a0944154c07d040220fa128c02105822bb4489819782f644520a9c0211286257c4a6894f0d6616fc24e92388043250c1dd8021150a29442258153032e094410081fd122605ec15c8287215229bc4cf82658a5246ca128c153004229442258307200e2a1414e83bb03fa210a0cbc0210dde059c183900708fe2a14433885706060c141cc839110b1054e0108307200e11fc542815310ce215c1d3880a82a7008423f8a5108962a144a183bb02a6065c4ab86bd02fa21dc3db8701247e22ec8668b9c832f00843778167150a0c0c1828391146e20d41cc882882a7008423f8a8512f625341d3882a8043094436590df04a2433c2b585611286112c0a986f30042256c42b824102f60ae413280a79502253a010c153089609442b0864d09360b544a18303060a0c1c01089f5103e1afc053896d15020ce4882898d259e1d3c2f383811f8d029e0fc802182a600842b188ac8043054c2258021053a009412890cf0262158416a8943032e21ac52f8a2b10b215e43e0839d0d7e202c48980a72375065e37981530896008414e802504a2433c09885611286065c489817b05722a0449a82658d7e1fb415487ac832f0c04182906920f2029c0fe8839112e431403e82e5035e0a3c47340a7a0f2065c16d84a109c2006c01084d71456080c2c980a70fb605dc13283ff0c051bce0a9844b0ad61584326849b05aa250c4bf894d101e28ac4b091050e9e07e445285790f7e0e7435f8afd1055054e225856b0ac2250c18183050d76054c40786f30ade15cc1c78960901f250c181830713791bce4a682d506060c143e086d992c249841d4882a82a7250c35d844b04a215ac86785610c9a126c16a8303060a0c1c0a9885714be09ac3df87c10e9e21643f6806d10bd09ae18183050ade15cc1c7885882a7163412885611286204c489815303fa40b413582bd07521bca135c3050752203c29486d882a715ac326849b05aa054c35d8303060e2b7c3df85e70bd229944a741538e9e09ac0a948138572112c86d87590e0a42ea2b0c563132e15ac4a98303060a1584930839b12c915864a983a91061094612885610402264c4188a2b074225922b0c81304a215841208931077643043da87a31346441451588aa934724c44a183bb06060c1c4a68fab129e327c4d188d492631134227894c9157250c1dd89611f562dd2409c56104a2255c40989430d7e28ac4b48b7d0af207e4455481392ae244c57989308ac3158412846f3a19a204a128c93f0de609444c9839f12ca2abc1d5883084a3094449d40e587660392128c94307760eac5a68aaf04a215cc2ba896111463eac226881f16eb235c4d1c27d077109464d183ab169a0e7c12849bd8bce17a44de4251955e0b544a183bb12c23eac46b85e91bba094442c4b4d92860c0c182830710563eac416839f00da20a2379cb9b0de6255c4ad83ab104d1bce4a18303060a0c1c5ba8b4d0de625fc4cf89971f5601b44c646f3874a1bca5d0c3a513252dd61cd8b74973b42fc4894b9b955e2d345cd81f7173a2e7e2b9857911592e764d18b7d0732264a4b3c303060e179c2f489669737255c1cf895a96fb0e6416a894314de49dc4bd4b758732267a5a6c96912da0e944a54449860a0c1c2248cd508812d0e41183a1075624bc515893e8a7f133c26b853e95fb080c4894af3945628da537c303060e179c2f48a6e95e3127424d898695df07fc2b64aed83fe0d6246bc303060e235c64f8962902f0c0c183881695b307f44894a618cae243a52fc303060e179c2f48a5e92cf261c64f88de9263080c41a474984ee492a398c303060a0e7c930892e8ccb0b1c33246f58e620f841e98f6e87771bd41dd893a85a70b4c16c881f11551c5e2b9857512d2)) (q (ReplayFast.packedGroup 6 0xecc4a3800107760c0c18386b326221fcc3f587bb0e1617a453783a1073e430440b89130406169464f88e68553009449541df804a008418283070551054e0128021060a0c1c0a981df0552054c13581df02a6138426785d9004a0c041818305060e1f0c7dd835907660d8c4a5806d129d0d8e27084cf0bb20c041838fbb02a6077c18283030f860d641d9848706170c2c515892e861724bc1818305060e2abc036882d061626221acc02506060c14183895312ca121c5578a2b00da264c418830b87564b3a0efc153029a138426785d9004a0c04182830711f60b547e181df1f750b56012894306020c140d1c5bf05c9054e0a684e1099e17644a1830106060c1418381a305aa0c2c1ac85bf10de494422c8fb91f520ecc1be815313210d6618083071f863eec213886308e24942185c4e1099e176401089430602243c48085bf08ae3f0a16ac4e1099e1764010894306020c0c18283070cae196c48788f90b7e1f0a0d1c4e1099e17644a18301060e068c0ab8fba8347138426785d900420c041818305060e068c3e182510922195c47c8905155e28ac12ec81b07562422128c02104b9068e0108943060a0c1c2df890f0cae266c24883b304a1053627084cf0bb200844a18301060a0c1c0a68fad1f6a16fc1ec88cb121e068c32b899b0766264406b8a8109210aa6240865711e9053627084cf0bb20c140a68eb706063f241dd8fd5004a042473380ab008213d43ff414d829a09ae06b88ca829b250c0ab814d09c2133c2ec8021060a0c1c7e983d70346124412eca81126a0ecc49b414d8042023a012c021004a023e2128936804b023c27084cf029a17644a18305004a09741b58eb7060a0c1c1ed8eb084bb0c041828fb502af16fc4a34025829a023c01284e1099e1764515894306020d741b081570b7e3aba124d0891d6a0d7475541a386020c141838fb11fa20f6c7eb415793360ce44b8414d8ac60092053c5e904fa1852012c93f06b20094010894306060c140a6839b0752029c93081fd03ee216448983ff0d1e221c0bd92c8814f0c0c18280a72132059c1c88828829b122489283a51209029e1d4881a804b0d6c0d1808f004a055c22a80a70299055e32a8a5102ae1a0c3658ba082af023c8928a5110c611bc2678655216242640ad81571226250c2708301060a177c849910711be09f47b48e94814f009484c815b02ce059404783b3014e090636584b882af1b3417a90930d05029e1818305060e0e944c4840b0d520e5c1cd8968804b29440108901011e115401084e1004a0c0c183814d0766029c47e8c9f045105361808305060e3f447dc83651d75029e047845500420c0418283b311fa029c79e8fb11f221e2c185871e814f0c0c1828307067201b447c408f814e28ac4b08201011d029e4bf8303060a0e6c36c408f873a20aa010c0a707020534047824100422174504897708b60d6c26784dd0ada055c515891321ca2582120c0210702250c35980a7029a25ec233835b12f60eec1208157122509063ce906d218105364a18381014e11b4120814d0492244c0108aec84930fcc53786b307760fcc91588e30fe209f41e04157899e1374577414d928600840478381014e09041248a0909c2133c2ec814d02ae2bb4489414d88da16fc359864b06020c0c18283070bce17a44b388db023a05343e1806d11ad055e23685bf0d660eec91587f10fc248cc13e88df1502055c46d424988da1acc1dd8a5f10962bb4489827d07f648aa120c08f0482092447d885284930aa41208303060e327c053838108da250c359864b011e0b541248a0910be127412e870b0ade0c0c182838f04d62164435857903f22112124c24106060c1c64f80a7070211b44a185bf06b61acc01083bb004a1254224824912260fcc91589890fe21f848c9828711250aa612083070702250c0478025060a297c5048cc314de0fcc48982498d2e0aa2120c249014e0e0423689430b7e0d6c359864b09c2133c01085d906020c1412085e712ce04740a68fb50672235c51581a2829b0d740a690e684830c1c053838108da250c2df835b09c2133c01085d906020c141208fd71f860d941b1424186060c1c64f83811286029c1ad8021091a0d64578846d0d66192c16a8a2b048225944c3825d0e1615e4454881f03f60aec418817f07060a1c447425d8b7e1acc1dd87df0fd6464c915827320f2244a120c46d0b7e1acc16a815712c644143e085790f46229c3f5922b103d055e236864b02ad029e4a183810d66192c18183070482097450483e7129a254c2df8457014e327c4a7815782ae05363d18440814f0f9c4a68381048209744a183bb1412254c46a85e9029a029a1f3c24107ce09721c1c5bf0d660eec17584390eaa115c3f089672465097604788528483090404789430702219c42e83f3122607fc0fe886b0756202a120c93b0482023c45e88fb12860e0427084cf0042176414e80250b7e118c1c182291e8a3c7c14f8fa284830c14183802104821234661869712860e044a6895707e6244c012825d055303ac6b0828f22e109761828307004209042468cc30d2e250c1c0894d12ae0fcc48988d504ba358445d42419266112c24082a912860e041818307127609042f291288483112c12084990b7e1acc32582d50e1611063f5866884830fcc40f8303060a0c1c120806d07ff) (ReplayFast.packedGroup 6 0x6bc865864503be0a74163891d08be131c1a382c90332140432e90150e1a321c6808e7e8a030b1c16483fb006219b42b2808312421be42ba86b50e2a33dc3d985008cdb134426f89150ada01f4100881c8cbb066473b907f1d01020e1fd81e303320d6c2b282050152487404180731d990d1e00984e309a2137c26c8346898f004c16381df123a117c16483fb03360abc09183970ac215e40d7829d09c6134426f819909b23b3c7418071006219743868715202a1be4263908d0f7a3bf42bb87a908ea1ca41ad850b010519760cc8e8302ce056c1fd81e3190e33dc77b8f070b32478c05882048af3233c1638848872f21e4163884084ef093c1fd839704ee06bc336439783360abc09190cb0c8a15840ef88cf11ba197442442778332066c76a8561049e19b42bc822b04ee08d476f8ef3053618bc1cb466d83360abc09190cb0c8a077c43c888d108219760bd845f222915e612781df0336432c32282af024615e442788610d7209ec17487530fae19bc2f7c45710b515e600981991d92066c157816721961a8c32281df053a093c27184d109be13642bc8eef032e24742f7891508ea3bac19c8719122d17be1ba83771dd63ba483f9073190d15e60ef847108be25d2127c1fd049d15be1048ed48ac3066c0cc90cb055e1a848d8415d82ba4142127c5ef0ade07fc127883d075626b2127c65d049e07fc2bc84d109b215840cd84e10b06231c15f82c9120e0bdc43445798cba093c2f7856f075619b427085830af119b60ff866989a213642b044f189e245d232ec1ff0bde15bc40683ab1129176e2258451111a04940a3424f83fe17bc2b7816f049e134427185db0cba196e32d88108cbb066c0838f228cb70eac4634637833606643d745ef928a21f40ff85ef20f2134426c801909c214ec31b90688c2b0ea444045ef82de093c45a82c903fe214426884df0b4b1f9c2b645798336204415f82c910320bdc404456f934a15bc2bc88c50b0705bc127457983360afc164890305ee21922b7c891033207fc4ce853f02de26840da85291de115860b7853a8a7f22441fd819b033206bc3d788e08a6b09ec85688e08a1b4b6c96f44e183324a9a127c19b052a433412744dd851a066c0cc90ac89af21c413d88ae899f03b4936449b852e2492213c79d1b46109a1ccc3991339122643282b9120511fe94387d50f950fee44e81f707f5112620d8de6888305fc94743fb913a0fec0fc892d10420e8c49e4429833229f470e4427905e077c40c43ff85764bb21fdc0a50b1240321fac1cb1d450fce23c90de87cf3e8c11a8f2c87a3194c34143c18336134426c8f2f0b3214ea1ddc1b5072f041c9534203883e080a0efc12f03bd0e362c181f28707004c0c680d5235602c2101c5f522d6080c14c9057006e4b521c0c6730d0a19c21bfc6a10d3226ac15940898d7a02221b1cd4100b6075a1acc58924b10cfe1fa8d9c8617187c31486b0860f2fe4523845f17d90c163d8880086072c8c1d589ca86031aa434d863885eb17cc29042e58d721f2417442d580264402169c0130cb2197429a42a987c20f547dc426b87be0f741e88fba84bb1164238846518cd09461608b02842b3bac1b08e7c83f705f40bd817913a5077e0cd838c834705ec0bc881c834311ac337415392ba0e9c41e4045802605b404f80a30d120442010c021058a0b0c5364021964e0b1c508401b89ee15b2009c3bb03420084210893b00261cc45a14013927e004c43f81a30036054c010830311a2208c81c81fb125e227c0498579035e07b439387250e7a1d448d087ab126a246449d401b9226080c41140138776004c00d80a900d601140108421168624ea0d1c93f067e00820abc421042903962f780e482a70084932802110fe24ec0a9816f1225054e01083bb12660a0413d88b711a2429c10b80d711e242fc429414f8d8e4a0a09cc0ab027105363ba9178811f1adc256406d8b860a0c939405f831e0a3c17a4021804215ac154402587660fc40a79076804324cc0368251004a017c010808f092101b60ab802500be053427084cf0bb200841818305060e3f341be806d0922195c48288f91456498412e406d9286251c359830302ae138426785d9060e3f340a6837d1bfa017c0108305150224dc4978853126a0e3c2f3856f246d0096012894306020c140d1805f09c2133c2ec826b02a60c1c0368fdc82a700841828307134e289c530406d82a6053427084cf0bb2077c1be826b07760f5c4f98303060a0c1c036842284d7138426785d900420c1c5408157128e24dc972893482af055c4a141df86060c1c0ef83e307b63f2a0efc303060e0b5202fc153029a138426785d906060c14183805f03be09ac0c584b90d360e3c169837d05ab3f341eb8fce85a7008484b88f884d7009402f826b03be23ec0a684e1099e17644a18303060a0c1c16a82d31326115c9728fdd13120d8c036c06d125d0b56012805f04d6077c47d814d09c2133c2ec802106060c1418384631f9e3f741be892f145649841c8806d259e057c1d59097103509ae180830505c9077e16a805f84d6054c18184e1099e176418381df1f9a0eec7ed8133029a009475e80730066042473680ab0082017a0efc1df0552121c0a684e1099e17644a1837f06b20ecc185437f890e112c181837d1bae0d8c4c9839f0aca265a1b1c37f0852))))) (q (q (q (ReplayFast.packedGroup 6 0x136410280190aca41c423a8eeb03923932079c24f07f6078c0cc889b10da0794079820483cb134426f82010b49021604281a389a2137c10085a510a1065e10080ad89a2136429e4085849e0fec0f1820510a2004c00c864b0d72138c26884df033213642b2907108ea3bac72681c9111a203444092ed08b61d643a790fa808701cc04281970086269415d89028087065c127915107f6078c021844b034608148db812503c20aec05641e1921a114447f41a3849e45442b2808308ce243415b80d71191020e4ae82bb11e5010e0cb81a30402159404182bb0085068e0cb81b7049e0fec0f18205049e454426884df0ada045447782bb056e26640d188c8836f226c15d887483470aec32690fb0f5a1d6c3d584dd11d5065e1278910822b049424091b6810b0024039824f010a249c42788ed123e065c1fd81e308961144233891d122a04942b28114832f093c49386b70c9621e41fd81e3033246fc3f9874f21f62474092819703463bbc8db81cb040a16647d041a3849e13440cc8011090224540d9831b0b320dac95e419789a206647508e7d1d36171c0e59146810b0024042886d134a065c86a87570fa2060c44d83fb0346020c4d6857509a206644d685c721b2072c77541a391360fec0cc8eef1e2a068c0f381cb04024a1c4d641979136112c0d191b7024a02b64cc844d1305021600486b9032e1d4c3eb80ad010a2194231885a810b093c00486b9032e1d4c3eb80ad0342112c3aa871b0336134426f81992006068c10091b70ada021413482710bee0eea042c12501520fec0cc81b703c206bc7758e7d00620dcc1b18ee909de02120f0c8e108a223720dbc28101ae135a0d1c24f07f6078c271819b09a2137c0cc82050aca1664953818501ae041c0a385e1215a3ffc79184d71e9506861fd81e31082224423385db1102061c30441978336066417490d504e614d444840ad8d72002403980ad0cdd05464348117874a2152056c24f07f6078c324864b11fe240c4268125015a15942408115a36e0812056c1830d7223cc0d983a70402109a021c8f3074e2062004c073049e0fec0999151128a010c05681510232045c08a88ed10ea201448190f108d61d4439281970d1a191c0f681eb035e06c40f088cd0e461374004819d116102b61278073026645444a28043015a1d643f990f111da247c32586b7034102b6382824f00e604cc8a88945008602b40d1891e815b1c140568903034711ac6a740ad82a611ac2388978808725141278073026645441fd80ad0346010c0d981e508be06dc47f88ed120e37140bd857521b223dc1d18529103234ac48541e587f6078c268819909b23bbc0e58fa1040a34ac29d41b788e2246c22f84710232192c1fd86b902f643c43ac87510ea61d5c3a387d70fa245b488d866b04ee06bc0f381e5046606dc6e2899484ef0d6c0cc8eeb046a0dcc6c28ee884671df435c83fb033606640d781e703ca06dc472896b088a127c68d838513160fb48e441b787f61ae416c81e3033606642c780010a52472437382050bca037c695827111d1010e1fd880310f221d444a86b902f643c432581190aea14bc0a987590ea21d4c0ed847308be1df439287470fae2204446916d1b8a221424f80931a360e146b490d90cd6472402184eb036d068e056824f0266454422581a30c9608cc0a988788467112c12783fb09a206640d984790b8e065c7758f13124224740f381cb0d6a13c20d1c44b049e04cc8a888ed120e436c3ac874f0f7a23fc23c81b2815b093c0999151015a21d4100813d833203ce00c8599254d02b6127823301e604f40568471123502b60568878827b093c2b2866c81e7093c10081a2815b04f438180f307f60664100881d011a02b40e48e7c84671b540a9844b21bd077e0cc85990aca4a9c4404153a1e21d4c3eb86b90f39020e100856502a501ce12783fb0336077c86582af0ac2191434b811302b6048c0398927113623ac4cc886d04f605ec0d7808304ee08cc21742778f4e1eb439e875b23424114177928f131e269435f89ad0976106c4d742338896114c25c89a481070a74039889b0ac223ac0cd82af024621b419b83fb035e093c0cc82331d9239f483f9087010508ce039889b0ac223ac0cd82af024621b419b83fb035e093c4938199058608cc73b813701063b3c37c85010e2a321c765423380e6093c493819b055e048c43682c311920a7444d856111d60cdc1fd81af04f6066483f87230df208cc0418e7b048a3a1a041c4d109be00c4041856d12ba080403e883c84670a7483f90150e1a1c8439980731136158447583fb035e066c0cc87b3046600c473c4073849e066c157812304ee0e5c2b08579098e213c13d83fb03be21840d7815b0226432c34b8645053a01cc19b83470972219422887ab23da439a039c84f058a211c0cd819900e639e473b865d1cf61c8480a87330e1a091474382330f6501ce42782c507f621840cd81990ce200c40398ecd1dae01c484684bf0aee1c7c03f84310a161cb43d640738062066483f80730bde3b3c2808ecb190e0d9490145ef8bde2182338c8610e46405437c870d0ce2140426884df033200c467b80830ada21542cc845b1e0d19c680a870d0e461be426884df033200c46438cf701063be42cc856c8a0300443e344c787f6093c0cd82af024609dc1cb85610af2) (q (ReplayFast.packedGroup 6 0x297404883fb0336066426c8001101a18dc40a8209035e08ec76e904f022e3b6a000c019001204f40c485a3012215ac00086370752234a000c01307f6023427184d909a2137c23a80090032297413982d90412000407980e111322234440811d074a1d0444884491115038610483fb05b2066c0cc81af2096340c7638ed70e4e1cac0ed81d90542067c0ce82fd0e7a056412d80e301c217b42f5905c81e70fec046800900322974139814b01e606bc825873f04b103ce0b78898800317a408a800101e504561fd864d054607a444640f38bd21aec1fd857505b21fdc3a1872d0ff61852048c811118e00242b58085875222e200cc8510122066c00490b107f6066407980851032054441b81150232006440684e1057a20441e2816f102a20ec0d785290e223b4208cc3fb010a04640a8c08503fe068a08ac3fb010a078c3348204810b021410081fd0122066c00490b110ea21e444a81a50eb21d3c36590d12346112c23d8889111a1fb420e888a810b08040fe8091001244240cd90b1022a112c23d8085122a25644798951034a0ae43ac8705027504560ca8241001102160098091032e07f400491090d96066c85884e309a2137c26c8475010a0454868809100121b2c0cd8681048e042c8d140858332021410a81cb059503ce05480f3034504f61fd811983c6081208ac11511da0b0c458411585720af445940f38b06008c00880dc8123066c00490b1012204540798903036e2192079c11503fa02440cd8009216203cc1d5881910120af4866881081e70454039809103360024858890710d20af407941178a5205bc41d411580e604544908119123d045603980910336002485884890ad6045c08a8868822f0ae448383a511e504562b58116812300240a981e10122158c00488e5074a15ac469409183c2066c00490b10122045409e88ed03fa07fc0d0413d8336002485883fb027a06bc43a413d83360024858813d120e0e9404188f2827b066c00490b107f6080440c808d03d504560cd800921620fec2ba8563120d024600483fb012215d42b1893c81e743344634091833606640798ed50412045415382a507f607840f3849905b2024409e81ed0e5605440ac86bd03ca09340ff8edf093622ca0a8c72b0e52056412b8694827b078400483fb011a15ac2b18151027a0e9441b413d83fa04f20a8c91503fa2092048c19b033203cc76a82090416045415383fb03b2078424c82d90d8a43540f58751011a024438585e5033200242b5856302a239f40188233100e33f2119c1991a1201940048469074a3bbc41b88c703261f6a0f5d0d520b607b2079c1e107f606bc004856b0ac603ca0f3c183030205f442781fd1011079636286bd0d8224840b789a883c3054c47081e107f6066473e81af1121078600483fb09a20664008856b12aa22440d7836b03bf0c6c774415387f613440cc80110c6e054c48f886502f6020c4aa81df106608044ce85750d86078444890d906d6148c18d92bc83c3020c4aa819b001242c44818aad08de25e20efc1530106255400485630752267208cc0830231054e31b800907f6078c0a98009040215ac94d8928834700241fd81e302a7158c1024115822a07fc08a8153112222540fe83ab1019054e08a819b001242c40a9890310ca068c0dbc2bd219a23120d1c1990a7e3b220a9c1150336002485881fd02a6068648383ab1031054e00483fb033606640b790cd0c6e06d432d8153035e0824763415391d2054c47285291e2d054e42482bd115d045608a8910827b248408cc3a51229045602181150572214208ac04303323b2408a8865112204640bd81c703960b9c3a8874700e60aac4ce868d21b104560cc8ec907f6078c26884d900e6081404180f303961fa478b40f3912a0e9444040838ad60022039c5630011010e0cd8009216223ba004c00900e6093c1fd804306b6020c0798879113621d40db86b90402192c44a857502a643c40bd813d0ea21d4c86c80010e8e47243eb85050cd613ac08a41539136093c43c81a3112206840c19114827b117c0a940f38106010c0048073049e03cc0999151128a0804488835b027a241c0a9847112f904f687887530fae1d443a3817b0d720fec2ba90d90a4e1494477815308be045617e864b22da446c33585a10a921c241a240f3928a01cc12780f322a2045447682bf01ae22ca08ac2bb11dd03ce021808300120cdc039824f10a204540f280f311da23fc48186490306078488a40f38c96004448880f3222a112c97540f3830624e2041c24f07f6078c1028565008701cc127804301e621e444d888d036e2204041880d02fe463a079c00900e6020c4a2824f01e623bc15d891081e70fec0f1820512520cdc1b085990109010e0398043049e245443c83fb03c6020c40e8205074e247c83891510279020e26884df040215b2021c4d109be15b403980090402010c268819900221664041836106ba0c6c7f2408583320fd410a4083810600640ef4043913621d4440880d0d720ffc3a987d706be1e72004c073049e0fec0f180090086021443c884f03ca081400c856501e62452042c085049e45440f281b707f6078c10280190aca020c079c0130aca138c26884df09b200448a1859908ea10a41b5831b1cae07547d9408581e6021443a884d0346004c12783fb03c6138c26884df0332) (ReplayFast.packedGroup 6 0x1aac253816b1b620c7c68b84f91b4205d464d8107042609b439a907b0ee20d8c687417580ba36c400284a1094a095c15583150942128c2ea879a82d70c4c18f405da3a601060b584a1094a108c30280412266328402e862d23d232dc64b83990b3e0e0a02ec05d04e61a7435586ff0c7505ae02e8273072d017602e810b02d5058e002920880bb0eec6528041808202040ba81630162128425383b48083001425084a71a2a01040ea81a909de017438780a90dc2470c2964383806a0e0a1e0c3c11b820f4c8998e0087830f841ea8c02877705ac00284a1094a4a7c14b8256870b001425084a516120a5c94f416b991605d40b884a1094a058c0b583851ace108c8998d65005a001430283bb0c5a47a46ba8d5d0b3e3b9a1ddc02d000a020468a81d51c110e6665b8ca107b6325a1cbc17102c604421c2c17102c610340884383800a325c3ec8cb686ff07240d34063805a46743768062800b0dfc37f800486ff00141c28382800b0e0c1558315072e00141cc8e11020e32dc1bf83bb1a0237021ddc3d30e6d0dfe002837f1aa60e0c11586a502d607241dd8d208733042c1c14005870608ec002810b1b2100161c18107072e0f5411d839902ea12940b18c91000a360466680b107d602ac4f54063805a00fc0e480628777098415a916e872f44cc700823b1b150e0e1c183971aea08ec6ab439787060dfc69b86a502d6111a1bfc231040e0dfc1cb8399863e33321cbc3831aae0e16115862f23b644fa1c1c38504e61a940b8816b0d560e0c223826c81bb00dc06e4385847208dc6cd438384e6401466d42139aba05c4355826d1a7e41ec4f7821286ff30646cd82311aa50d8e1f58326868f00c44c0432188262faa145c28b14990bf61438b4885570bf42b582aa8637298c2098a6a85fb0bf4190831b21550c8625084a304ba0c84226845714f50c8625184a104ba29dc2318a7486370bf425084a306363744533431b8942128c67243138c5a42ba0f2c1830826179c0f242ff8826316a155c2ab05fb112c0b1816b028d0b2e0d682ce85570b2c25182ab05b30b642328c0e85b3294c2268a4e85973ff41af836d19bd010601f804119750aae25084a30556299c52a845514e90aae25084a319c2006460842a98d521a6c2c28581054618f2153c2870a5211fa145d263145900963f9874f0fe21e5c012415d85160dfc82f826d0d2e0572152c59b0de10a8e2eb85cf02310a868da90ea8467117c119427782f211cc50f425b80fa199212cc4f90bc1095e5858b0f081e2c2202ac0551c29095635a85c1050619ac88787ca849f04bc32f923c849b3d447a683d71e91090605180268467046c83b91ed240d08560af804720a9082e26c85150a26016401341eb819e0e0a0f4c533097a14c20f3c51725e5079614191a52395004e009874483c3004c3bf41df802649ba0edc0130d1104b6009812c823f004c08f41d980264b4a0dbc0130ab906d6009930c8363004c84541ab802644e20d2c0132629039e00980e68347004c92941a1802637220cbc0130fdd06560098fe88313004c8d44159802646aa0a9c01321f10546009857a8297004c7f3413d802640c208ec01320a503be00980ee804f004c01341198026139a08ac2c7240e443c1c040f386ea388a071c1690625038635c83fe81770f7c15440a185c606aa04dc09b0f9d02461b98320810b10849844083818212c203fc01303c60fec050407388be4882021c1d50ed5008e35c922a803311bc9604011856e49e2004c17b249900060048563010601cc00081990032004403f81b5254e3bc40e981071dbd004604280e30002066400c808300220854469401987f606c400c80850012038c8778011012202a402180010266138c0cd80230332071c0e580e1088a01fc1e781b507823e6478b8ea305fe02ec0ec80311aa903861fd88cf11ca15d423f407f83320b3a008c04307f603840ec80850152000400c8133033613440cc8011010603cc0d78ed51cfa082403f84f503bd03ce0418073912a01cc44040e1812202140218001003200241fd82d9033606647648f0b1a4606bc12a824b10f222543e580e30aea1b0c3a890ef0e161934446409183fa02160428009003204f452e804300020fec0cd8199112a0a54463809101c22392048c6370279021609e86370012006409e808314ba021443988d3074a23846f38299000206640da810f254d021600c8009027a1b3404180f3022a3584004801914ba021413980430002006400483fb03360664104903b1daa1d2c0d7873d24ae0eac44580911121045600c8009027a06242d18a5d008600041fd819b0332223414a81af0ade2302079c0430032002409e8a5d00020fec0cd8199101a0a5431b8811102a03860d7856e800300040718009003215ac10081fd033642c486780e1022a0adc0798193022e04644b5839912b104669688955073e252208bc09b0e31045648388f3074a240a079c8c7118a0e9445c40e38026002400c856b09c6134426f84d91ffe11d424191b681c3248448a83a5123d01ce00c8009074a01ca048c41d1bcd01ce8678890800301cc000819b001242c440c89070ad60ea447940018012006409e86cd1ac2002400c813d14ba0244000889501c218dc47240e187f6066c0cc84d9041206bc11d8edd209e3b6c0ea81071c4d000609e80090032))) (q (q (ReplayFast.packedGroup 6 0x1b2012c457004901160af8044835706140d5464388d2190a053c6bf014d10ce3668432845316d41144315835a0c5224ec49d22c1172e0bc85ca8cfb0b2450940cb81964bf2339c601237911b62368a7a8ce312a43218a668cdf3a4c1b08f668cdb1b947af466ba06606ec91742fd85fa2ccc13f8baa8cd319a433582c5058e28521b6c00102a50d7e1b683691d3109261af82488cd72c041648a348cd329ec5d982c31659196e0108bad059228c221cc6b3087115762ae865b06da3a3a330cad3152a2aaa32fc0c902c5197600081588c9b27ec56282c7154d191e32686468cb715747ae42bd8cb6197458082bd16a519766e782c315f5196e51a8dcf1449193654c82c705722a92323ca0513ee27e2321c46f08e6315a311c17b0d72188a31dca4717ee2e2c5ae810f8d7e043a31bd12f027d18763c28ebf06d63ef20b5c16b157d09461288af484f309e472846098c12420a30cc2b916c506be5538ae1035e2cc2280cae7035e2cfa254c4a92322140230acab9082a2b0a307c4a9253d18365068aff058e2c5213ccfa104f23e2a305c0c7084d14061c9846308ca296a25bc5f50ef107062808176813312dc0c6805301320702304c6a10a01181e0da85310cea05da2fdc053038117be6c28f8281c7049407142ef82f60bba2f6c18d090602bc0f5452785020a1c58940d381a6036c0134169a566075436e40e382d2038c091852685d3061c05842538bce1afc17487e504a517ae0e881c71c5517862f081d303a2394a2f0cf5303aa38e22cfc59f03a6071c77845db8d7e0ba22ecc0c70799175e03281c91919049e09381888b4b120c03c81888b473dcc0ea8e42836f06dc2f9814e862b019418a444580764baa150c2a1088916865628abf08d627ea2cfcedf03963d4a2cbc001028e00dc08f45959ca207547d042ada33e27fa077c16500f603ba114c2ad019208a22b6c4fd0ad9163e09684988127024c68f458388d629022bdce4503aa3dda2bcd187209231422bbd12b06da0da47f243359a824164832833486bf0db41af83691d4d141e10b850685b31e5416c456f8ade27f423089fe8adf119492a456d878217621f6c3ed243604622b0cee103963d7a2aec36906d63a5224dc2dd02c501565488054860f0c1c24d925b1499154e2268a768a93132426a85d886fb13d464040758a9201d41be8607185502f605e80268a974114044c7e5011109d65448aa704ea2a4a29ccabb1572103c55f405580aa2c4c143853883cb2ef45e38b0517022f140f28bc08a7f139c87f453b8d7618620d1c0d9034514d6354869b0c7914ce289921a8a6306d431c452f88d628ca293c4290cc10cd6002833486970d2c38c4525800a0cca28bc05303790fde2f483f68a1700141974507851a43fa282c54d0cb20462280c6930bfa0462278cc5518b611ac53544eb94fe118c53c44e78bfe17ec08c44e38aa605da1aec35d09c63e943078f9c89c718343088f9e89c306d431d44df81fa04140b1435d9eaa3d4c3058f4e84cf06b4032835d04ce10a408c430386062c9226bc1850f1107a68a7860b03d21d82268c67b0781131e2768642821b13b46a4831081ff03fc0868162897f354431f84fd036912f608f81628977030401341298236192409444b980621bda258c6ad0d3e18f2253cb8307462e32252c595249110fe21f80e2894706bc35c827b172e0bba1d0c9c107422ada0ebc27b035e075a250c9230a81127e5888b07073e2c3a24dc46b08a229120f4c6e103d1126603c835689130564058448385be03ac0b1447f9b86033223ac0d101b201fa04cc18d0132058a0ebc1d716d241121fcc3f925b9116e56089c1157e0fe43d0415d842e05720a6c4710299114e03f81f280a7014c0278162883300bc1b58418889309bc1e5416b85c20b7c0b58064888f17d420f863c8867195434142f98c960b0417c427da5c6176202aca9115062c4c13e8a86800b001402a41e7800a079a152c00505490c2e002830a886300148f8409d800a0272214c0050a95109e0028432880300144b743ff800a1f6a1fdc005203d00f6002803c87eb001420043ed800a2a5a1f5c0051bd50f3e0029226835700140d543c5800a3b0a1e0c00526250eee00290b8876f001491243b5800a444a1ccc00520550e5e0028dec870b00148614383800a165a1aec00522410c7e002918c818f00140634049800a012218ac005213d0c4e002906e8557001430e41a9800a406a05ec005017905de00286b082c700140bb414d8d6648a2087c17b0572141c85d40f382f60b0c987800881030a1c20a83b880bb06d431e4041800a01541984005800a13d4020836b0066058a020c00500820174505810919d50176002804105560c5425184a709ea03cc6828cdf1a2e0d7466c830d06fa1d7c3ba91791981001602082ab062a001401c87c6800b0c7c669805d01020d6c02083b71b4206a46d3837d000a33dc694814d0e190176189804100ba36c41db8da10352369c1be84a7021e13dc6ae8ab70a7a071c28a8d0e863f01041db8da10352369c1be8cd3094e0d845dc4313855616646824213840234420d4c2ab163e0c520bacb0f160e0e7c1d08b11040227220b8c4d5099a14f20b5cb3b035e2b9202ec16b00ba103434e84a1094a1aac31e929e82d701741e0838480bb0174669911f00ba36b4020800502e2) (ReplayFast.packedGroup 6 0x1de429990b487db06b459a806508121a641f640cd9b86033421840bb937e02ec7e183d31fb910fe7cd8fa307c23e12219c43308c211942318a0f0ad6285a219ca1508e211bc596856b163510c686582af0b66484a12ecb7f1b86097453d845714e900666e18018872719c41c9440b8af23762168cba70586299a12acba704aa315a010c6a30d4e19542184011802219a40108dc30a5e2eb20cec29503390afe35086a9038105968da81bf0a2e4ac428e816502ce10fc205419d83fa06743df41dd88c21154594419d82de0b440fa82f303fa0bc416d810700020a3c085819d0ace156434184330d46193c11187d30c124a7a0cec10b051e0b6c34681dd01c6178c07d819d0fa61de494c419d80021c243f192a7057e06740a38ffb0242054c02c832b23810676895819d0c861c4215fd2a722560bfc3ec82bf08ce170484b8b6e8e17425c19e42d183ea0bcc0fe82f105b6041c2b5828f02de0b44181810b01c61c2c2a087798ef205a2168c16f051e15ac0fa82f305e20b6c083810b0fd6038c2a0856b06b61fb416892990fc91fb63bc87e281c706fc28b81bd2562147426a80e320491de63bc912a8fd707f40b787090a821faa2e0c71109e20b242e08e551de6018c7c447eb820e0b6c17882f303ea0a3c0b7810b0fc61fac8da81bf0a3a45ac94f47eb86b61f623f1c7d30fc605a23f4c2d10fcb4a347e047d9833a4a9a1f3c7d907cd1f8e0df851704520c523eecdc320691ac694686b10156392a186c0cd1b8640da0cec23b1e1206740cf8efb061a1da437d8ec5010e3b4c0e58f208fb7482c7e047d9847608c47a247d38fa61f5611d82311e851f4e7cf82351e55153e35086a90d5a070224cc54f0931032606482248fa346143e7cb350b111f268c28d9d0b111f1e2c48b3513cd1f0e5888b05074a2c3a3dfcb11161e0eac4e446e38b124702330cbdd13b20eac5ed447f87b23eda1acc47f23d502762a787fd013a0d6217fcc4b05fe315a0d5c1b9035509d610b85070d42432a0dbcb9516ce29520d5c0eb035500be2cc81ff036e00bc3e182cf1c6209d20dbc7c3000216642ab84bf08421efc0db840d03fe00bc167827501ae1b8a017c5990aca00ba17ec2fd0cc11f0e2b28599000207fc2ab855f0f7a4ae401747c195522b2456589fd158e0b1c85e47bf8b3238c2020c4a90fc6309a002c00502c6010404f80268f7b139c40043f7954e2b0c5498ac513f60fdc55c46e3954e19342d092b48dc32e045e2810f947a043c5ac466d97022eec4ea8bc5177a01b4582452588ca0ee2098c3330a4a0054098432d865a0cbc2698b2e8c1b28c45d2845f175914b61de848c811f060404744c78ed61832017ce310b1a00bc33684ef0a5a2be40d3402f8402163401789c281df05b4077402f8dc200bc0558e3b0dc638a2017ce1f1d1e00bc2638e7a8dc3391c0558e968a5b1c5438787670dc214b42848ee1062239ea3dbc07702c5131e2848e97098e3a3a1a8d18b1b860d423d9caab07722b3a10ed2bf2196087415a802702ca059c02c47b19ebe075471d47af83f246d237ac6f526151eae2e48b7f082a1ca23d4cd93048d1e965c5828717ed149e2938aa715120a0c561472994521ca23d0c9c1156e0e8c560422f9b3a08ba304c1c10c12193c32990a4875f03b40e083ed0d520ebc70d46d7831e1b5c82843a187422afa3cec15f20e9199e33389c68a4f149c5c7828515fd1e6e70f81d51d2d1e669058f5e8f2b482c7ad478b870a04622c4c5890f15168e55a89c1074e2afa113c5a303a6089a3c5c0a503e51e2600a813100a51e0e0e881c71c5d089e0e88e70818b031411347778c8e1ddc3a085290e511dfe5338ba705722dba2a9c25d08c6154a15dcafb05762cb2394c72916ae0b045db476b8ed62e441648a2c8ec31d845ed477d858a315a3bcc3dd07be3bea39fcbc717020b1c51e4695971e14a45c645c98e7e1a542e48bac8ee32f245ef8ab917ba2e142b982a68edf2b1455382bb15351dae16282c31499079e0f383328ec30ee45c2475da5120b0c355475796a60afc5d9474b9b8612423a2d1c725d22c52119c3b304651d0e5c28be1058e29023a0c6470eee14a45144011802202845a8473fa3fa1a5239ad20b1efa3dfc77480751e211cce11d873184623cd2378c5590de11cb67c483e107aa3e02395cf7f06c23a62394ca2914711c9e34d81f283cf41f40f3472398961144622465f8d5a1a7c31c40c5818a197a390c6ad0d3e190238bca930f4a2b0a260c6d10981182e32a8384893706ec17a443f887e182a064c0c9018a126c111435786ae138e2a884e28e2329a44db83ab14cd1c2e4dd8a8d07562a2a384cacf15a20eac4e247038ede03c2380cb1d16460e7c59246ff99fe47fc2c281168def368c5ec45bd899216f21f6d0dd07d9006e265801a89c31b1c27046f38d8e1a0a378c5670c0d1bbe2ac84e703260ffa2ffc5ff21e91bb65628a9b157e0be44fd44cb89a6132c29e46e788ca118c52646e5a51242f435546dd8d421a5c31c46d9a5162f02366c3d71fb51b0654f8aab05762b5235ecaab15aa0b1c4ff46b189de475a355cd5f148d1a961638b4e8d3b482c7c146078d8e181a34aca2314da0aec5184693956a2f142948bc28d2313fc1b991de8d1f48b40f0468d89b61a42344cb6b14ae14a454e43458fa6402c1a2406d8822)) (q (ReplayFast.packedGroup 6 0x1d845f0874302f611e437b41bf97ba2eec1d489d883630b7c2b386ee822b0a5c08a4187830e07640584115822a042c0038107000209cc11f80d701b2034407d8103037e122410282e108ea114c0b186a90d361a8c2c3906b036212440f084350b7106fe06b844b0ad619fc858906b01031b8431d92cd252e0e940408bfa822b042c003828d04a206fc2b4855b06ea035c1ad828d166a06b4032822b08960004139823f01a203ec08183ed03ba41ac23c86970d36432c1c78789037a07dc08e91890b7e1f6c92e8411022a290a0eec44b09224a7c6e187db0d3a082c31d41bf84e6001c085828d184a2cd412881ad00ca112c2de8263038606fc00a804f230a02e406b81030926058c6e180cb0dc2083c395877703b9083e1b5820e84a32cd433c867f062a41ac0df81f7046346148e0420b87721ca42df8b908363125466a81450362058a104c3e107a637fa0d8c1d9036208120eecfb306c23ab20dbcf29046a3e220ced16f0826178a0adc4f509e613bc7e2411d93ca2ff41d18bd4818b27941d48bfc817701c420c40b7a51a3e22050c231047638dc0ea8f4681132f84520845f17b1020e0ee80ba800f001c0c8810b0969018e95387a080b318645c8402b83860ccc895864704f100869058f8480334ab472c83d91cc100463e38204800f041c0ce810b0042022401580a1061a00448018ffb0182006400380590416105c21f84010d1a45bc15b835b052609841c592a715ae1fa202cd02920c1001e1038273174e314c5918c5705761f2c3aa87390e7a001c62a871d188e45941354019810603047fd9003061a000489280b722de0cf468e902709aa16d40c280d50d06051c34d811f03e6016419a820480230224050830d040e00ac010810b033a041c13982510032018c00880c5082e04743ee860d0e4641143aa873d22ca2d142288b4a823b0a4c13082ad1c9d0316008820880330224050830d00560084085819d020e15ac00c856f05b2370c329903520461bcc16f8261204e056c0b380c50716183c0b4401994ce06dc00c8c10814300ac04480210216067412e82f7030a051c092811d0142082c25587d284172c9c2288b20814309cc5d38c531646028462b8b6f189a1f2c325875104aa1d1c62a903b04d50476000825d01aa06140a3811f024a04840678ffb200600ac04480210216067408385670ad615647ff82bd057e1f4c13881b50de635ec105811c84e30a6c273827103720a8494f42bf9642113c58b42bd96460b446088e8906ce0dbc7bf42b7a5de2eb415b8b7284bb00ac04480210216067412887d304ba0044255820984e62e9c6298c5714ce1f2c22f8751189a1d1c6e18b6f0c9645b412a820918aa09ae1498b4684bb0084044802b04a2042c3e9819d0ad642c425581b684a32c8c508846908d62c5c2b58b2680570224010810b033a00ac18681dd84d607741f1847e83bb09ac3668fc0805700ac128843305ee06140a3812503ba15ac050844d08c62caa0eec1dd1632113458d42518faa0f741ef8730816f1b1c37991250d460faa050c0b70eae0b1415b8b7a811308fc04480d7052e0a34115802102160674083800104e603ec12e839300c61b6c27885690ab6094405082ad054e172416e80cd05990ab617f846b06350a9e2eb8001057e10241f6904d254d09460318393174e314c1288a67054e461c2b98575189a30b457583490f8d09762b590b1036e12ac3c28a4f17262d9415c85ee836f1dfc1af8c108113035c14b828d0042042c0ce810704e600ac11f80fb036e097423284630aa628ec2758a1d1b861d048228415011106de01580010ace15ac2ac90b114b206dc2308465082a28bc344854b143506de52c8a01036e10c42378a7108221e12050c39306b617bc2e48dc308161832031c2ad159d00ae01583dd07be3e22015cf9f07c63e0a010c10b033a041c050802b06060f9c01082bd1ca23e1439b80630b2a03047778cb304c2329c812916f082716d48c542bd8cb6400c7fd843f080245bc360829304c20e2c895402184e60c0c1f3830d082e008468e82bd15ae44ac1c5843f2292104c168443f830a1c2a010c2930d8e0084379441384e6347415e831b0586104a20bc545204e0a6a168cba705a20adc8928b6e86070c0c8338700805708fc01542cd81da101c061c699057d00ae083810b014208ac06180d7052e067416685c904a20a7406690cb055e1a84841802b05fe105c209cbab08262e8a20bc2c71a821c42015ce6f1d7e3ef47ec8f3f005613d438f42cd820e042c050822b0186035c14b819d000209cc33185670ab242c45b8877f059a104c20b8a6317460ae45b6441781f60a341f68297260e44ac30a42bd9cde1ecc0e48f0085771df45d34251974e299c1638c56818721ec7c240a18216000405d80a10186061406b80d5028e0c34092811f07ce42941e485af22d60cac24f40b785762c02050c10b0176033421f819d057a105c18680b701420f9c1284417819a2dfc139822b051a0a5c1ac87ab0e523f842df82cc857b042c05d819d020e198c2b3856b0ab20af420b830d07ce1f0a20bc0bb019a10fc000827304560a3414b835901f60b34207841516d6105c2188b7714e60ae45d84417874a280a166cebf1e3a3f841dc8f3f082e0a7c389874d05990af608580bb019a10fc0ce8273057a0a5c31d443187da) (ReplayFast.packedGroup 6 0x8042a081fd06b6042c206818d0152419c6a080b12502025404b814b083a4424107803b0002068c2ee8527136239247bd8f611eca13b4955403b8402150401d91e70336132404c90ad1c620fda0a5c097012a08040fe840d0002068c29392a525121aac809849f02f60b0c2e183350c2d03c6314861f0852052c07885850cea0c2a1a2c1d303a2397a19ec6ab25122ae485e8abe80c301845824301831a0c0219ac23f217a0bfa11fc23f15710c6e0c681970bb109ae000826a862b2d5492442e585ca15ea189d1ff0dfe134c26c858e8603080418042ff85fe2afa186c1c71df10c0e6ce81f30b122ed2107cd4120b2083a180d06502d104ae77281c71e0d049e095812685ff4a8c5fa41b78e6606da179c5bf24e500f600981b500790bc63088c9c80571a6401542e984ce14fa150c31106d60a82172c1d103a639ca138c599097d08e6138823704710b6661889f107463162078cdcb01e218a430f842885af161c24d419b833612ea168c18d0b4904a622f812884cf066c13342bf85ae127215ec66b04dd0aee2fc90a484db030413642b79e623d82136d19908260882077c0ef04d90ab6365847b07a10a2624c87b705110a6e14d857a847308e47d142a78d32153a150c03318450a6e3d8836f0f350a2e43d8f4884f306044d942719fe23d42135c5050569006600c8e6a84c70e8c5c14261800e05cc1bb8373088905ce8798006824305cc357871880f7048403d425d8e320e442c2833284ab059c2c78390828b40648da814480eb0d8403a425181360e52120c02701360d2a11fcbdd0a522f7a107cde30a1507ae33a867b079d02de05b8fed07520e944ef41dd83ba28f45dd8459177d07760ee8bd908ba29020eec45508de29120d2c4c70e8a062c2439096833b08fc1de419386b6482a0b4caa10db20e944a041659b8601620a2c391071e028c9574135a1061ab416640b980ee02e202cc28b00b21a9414e82c10515038e5c68bfd058e2922066cbff0592292a050c9c115820eac55f409b813e0902031c395013e0a22030cb81058628f2015c69b0a41001e030816f020e001c030809b01420d6c318862f0c4218ac2dd802b00c619443c08adb0b5242042d692650e8a15c4066813302860514071829321060e5c953853881c71a746ea8f9d1d3e075435840cda04a0a4c84181c3254e14e43764063852e0182015c107000e018404d82970f022b6c84087450ca218c41d686210c5618bc2b883c100563fec174820503e2018a015c7450c0a40941499083038600ac95385a08143188431580f10ae210a204dc00700c218c4083862f0002026c34083ad0ad62f0436c8e0d034a275482c86f08137001c33a80610c5600042ac8013062a1a042b5862f020e15dc31883ad2599018600380a10216001c27e80010ad6156434086750cf6018416d81fd0966026c30e80b79fde2f0a04dc3af253d018600384fd2126041c05b85a70ba213542b884d10136018205bc00709fa09142ef40a1848a1772030c20503e2018204dc1fd1a820264030d2850535001e05b816f021602dc83481f505e607f417882db00c2026c00381070a821efc09a80e3019a028494c87d2826b018404d80b7021641a40fe81f50f7e03ec2a082f305e20b6c00381070ad604d418687d3259a4a7c0b280a181424a9a05bc061013602dc0fb829b24ca056e3e891c0819b06743a5916e816f042c030809b016e08143c3829a8177292c2088a42816f042c030809b000e112c083800104e602dc27b854102e2129429e86eb0c6a189429582050a260e141ff818d20ca133c32285e3213a07ac263849f0fa606dc29c92890d5602ec3118be0816f001c04d80610216041c0008103019a197c36e8301040a1bc40588d41012a025c28b82b506da45bc3a28495254e0d6c5448ab9016e1f4c1f081b6826b00042b3856b0ab219fc09a929f0fa6067490a916e826b153c20340cd80c2026c14d40bb8b6e0f4c1f081c91dfd020627b924080c30a4c03081f502160b7c04d8007020e15040758081019a0644810867f1362131c7c48ea51e3239540ad80ba8103018404d80eb02160b7c00382730102033606a80cf00fe082a040c1f503c6020424a89b1098e12441ad83751f2a3c642128344810307dc0fa844b0002159c2b585590cf219fc0ee848f1b860202030c28f021605a403085410f0e0812030c1690216026c0038107040a033405492bb0526064c812832f00c204d20c9c143032505a60b482930a8105a6083820502d235040c941698136042c0668205000e112c08382730526419c94f849f0ec21f4c68e8169157e1d7437240638b12018a105c1450286058a09ac9b1098e3e947c681351ca9076658889c907522c12066c673019a409a0c9c0010bda081208ac2c505c9026e14a8007022a064c1ba809b040a4064970418797920e8c4ec409ba60e001c0c981070002061c2ad85690ad6042c08a81d904160c043c3809b2549082e0838d412502083c8d192bb0d2e0ad4105420f8db6124494f9299051a370c2e482a68327064c08a81be83bb0814170844b091e1d8494f82cd211e07020c9c10b022a001c083800104e6061c82c820f0ace19e433f819303ba0c4c1e7420f892a124c3c392bb1b86082e2e4877083bb112c2b385590cf219fc0c98061038214c494f876083b309cc2258a41170a)))) (q (q (ReplayFast.packedGroup 6 0x1b2c0b98b8121be112c23d813b177d0ae62b190cf02b109ee2b3831683fb09ec867806082e707fc0fe817320f202da15bc407080a146c198415f971604861d58b8c808301041c941178b0a1c640af8167022e048401b83ba839f012c0354043807201aa01fc4ef005a073c01f804316f21c3c1d484c2856736742c492f1060509f613e82b71ef109f613e8f6d07b63d7213ecf3107b23d6212ec6cf0c7904f634c86a10d5204f212ac2e105b607aa129c10922fe4c0a0f5c0210409043e27e810f03d5026612a809904a603ec06a80cf0246100403f80d704ba2e64159865915b61b7213dcbc717020b14582425d85260a6401085e3200a16c431c86cf0409095612980fb08020354067807f05320b7401080010c4a0814169838284a7035c129812304da0aba129c0d5019e02640918185059e4004241807f21ee42148c5409982460b740008421083e094c06780d509be026c12a809906a20f2c32b91250919094e12a848b01aa048c16e84df019e01fc06b810b030a462c17b869704da0b3c12985fa84ab061484b42538ca2432211fc1d30ac104b609683cc846b1d8c30341f7947a2d6415c8b8083ab158c0b9406380c6388a061c0c30805072637e929e83630dac94641af8a8215f4017419b83623b740d78f47033638dc01f8e8b0156010a0cdc19b00623a2a0cdce8b020e3c8c0d88edd035e3d1c0e584ef0f8a1c543b383110335071e1b580ab06f906be0d88edd035e38dc0e491e903aa3cd20d7c1af03623b740ea81c7020e3c9a0eac1d52519075e01092d483ab0dac74541b1836207547a3851503f22a8a0eac1d5036207e413041d59e4e091c79191dc836306c47a38199236a3ce40ea8e3721ea473426484d3020e14fa0eac4ef03aa48420d8c5150b322a8a035c02100d506be8f18f3483374b1479a419786ae0074213413d82ee0c2c8a0813c82c309bc8da8160831b00bc10241898ad643ca0b5c0210ac6433c2b580b682b3008405b414b89f60d4a095c09b09bd049e77281d302550446340856c821f1b2427c86750aaa1644268878a81ff046c85940bd894e2742058d20b1eb902be0198343223902b619290f0812f13e413e409588920d62034cbc313aa019e1d18bb8802f003c00b806a80770ca4204402994962e3c5f8866517fd008610080210052035c0678067012a016c083810923a602cc00180690a4613e401d8171248209642678de7067602f2034c0b30e4237cc2ee8de72531019e01482dd05be008406b916f05b6080404a8107021212c42a080551a0e34d46b982351625006e2a084cb015a13dc287801b036a0ffa014c09500d2019c010818d01f2033c0148596812b00840c680b1012a025c1b64099973214b2014c65d041500860c682010052008434f80b3204202bc291825500b6478c0b885410006026425884f92482133c84e80bd8a72019416f82e105b605ac0d7810f081e0f4c59c827b1ac502be0c6802900421a7c81080b30402095402d80bd0e4202ba05ec2550052008410080bd0cbe474c00340bd804200a4059818d0d3e408412a820100b602be94c806505be0b8416d816b0a021054180402183ee00848f480210052080405e806700d243dc0b884cb015a15041678111015e03440c4815901fe03e41cc8197024e01e412e83150f520a8c2ea907d055502be05780bc8223041c05e410f97b62b8c59b81d7170902f6014818d02960442037c68b0c2500860fb8099062607f4115825500d2019c014818d04a601bc3c390850f9a18fc2ea8319000202f495f805901f20e640cb8079060e1244124802080df09540348503005209540348099062607f4129822b00ce06340378001017a03e41cc8243032e049c03c823d0636473495c84fd04be043c2b5855b0a92016416683330e6901be014825500d20264189820103fa094c11580f907320344165806f0d0e1374168909d032e049c11f81b103362ae20d8c22b010606c4249805906b61a74905872c847f097c37a823f0f310c6e13485ff21fd0b2e189825500ce02640148069040207f4129839901f2016c0c692b9000202f40cb812700f2097c087856b047a1bd4165410f97022f140ee810e815f06340574313831a0954057c069076a02bc12a409984aa02640a5430195722e14571823f17b6075c59b42cb95722e145718a41047e2f8459b817b09450956014818d04aa0446940811084ab42840a5425381a219720a5c201000d03fe076831b0e39032e12c86770555022e8bb80cb194500ee1c5913e8033074400c4029821600ec07f90f320b201a435782010116107c21092cd02d20fe40148df2811715040458d6f25fe1a4a07fc03b04a601a4033814b0842107c10080af01fe0c4c000816904aa16041fc42538296108401d8300841f0804966414b8212080401d810b031a02c483281fd0296000404a809721e610740d1852701722f145c08bbb177a01843498252817302e412f414b831a02c4832814a807707dc01d810920b1022e16f82db257100ee084803b0842107c0fe840d031a080483380b10116025404b92890d56083c00081a3093e1d740bd828105ce1d4439287550e7a4a9485e8bf517ca2b943a4857503da0b2c59d420f831a02c404b80952502083c10080a908b6162c0d1833d0eba2a2201dc1090075066e5ef82871709026603485028077) (q (ReplayFast.packedGroup 6 0x27e373858317c102663a282f7098d02362cc806780ce0234000819480cf06cc2de8066811b043c33a817680cf065427c904700ce0462016c02d06fd021601b806a80cf15340bb405581e2019c5e14005800a042c02a9079004204940a187e721e603f406b841d08420614023866c80ab001408580cf01aa008400081cb01361f9c8798421083a035c83c80b8808f08241244005800a015402380d500d5015600290e900aa03a410140558002035407c808c80a30004023809f02a5001681e847d000a499404281a900a20b8c23e844b219e1f9c010800101ae26c402a80eb0a4e080c04c80cf01aa026c2088bcb13b60e745de405585c626c402a809908222fac4ed8b0b17c605fc16280e081332c4c5f889e317fe0b140bf86b905d6443c272408580a211f422590cf17c22f5c5ec8649010a2f8417180d70a4e26c408a8b08810b014401089d902fe433c5f08099010a2d6c59b91c501ae2c220d4c05105c6433c3f380210002035c06780d521e606a407d8203013649944d885dd0cda3f047608f9f06ca1d141a88fd48353014417190cf200249944d885dd00aa3dd2028c05120d211f486787e701ae079c0d4900121da1db42ee8b8500aa0d020f3c0cf01aa008400080fb0406026c3f390690dfa27440788b8080a341a40284005800a08d2028c47d00a208d410a405188fa433c11d925d0da202640f380e900a2080a11dc47d000b03b400081850406033c06a814300a2026c00282b709aa429211bc69920d508d607684050576102210ad26524b906a623e8001030a03b482a80d7019e03540d4821501360adc85284d50bf24652094c1790251084e3ad92ec842305c42f8825c841b17cc551420b81da0614046803720a9043e000810e822f045c8ff89e8827b158411f830c8007000c09e410f8006043a061c0030185065e00181968037000c00d40cb8006032a104c0030511080e001820a8263000c0984005800600120f3c00303cd079600184e28383000c0e041cb8006137a0e2c0030a2d014e0018052836f000c1ff41b580060fea0d4c00307e9069e00183c4831b000c1e0418780060eea063c003018d0126001804882ef000c1554169800606a20b1c00302ed055e0018162828f07c4961412b8daa0fca088c0030d92194c1c240efa3b60f0a059c0210141028e01b877a810b429c14985f70da2055c21080850c7a130410f82588113000c100855f0aca07fc0c280b30112028c048831724ca107406b81430216137c05cc527017219b2051c0010006033c06a8143025502260018185016604442cd859303f2158c2af85570aca00040ff906b1a02123466a80911b86035c06780d501de0fac0518745013602240db8e8909ae0dac0f241118b36164c1008565021241ac048810d806e4b72077c0030286166c2c9800113da0f04246811115ba06d406d8245054a00bc21b80ef0a2d02ce0598146816b157c2b28316816715942ab81671ffe007c8a6809081531a545534091842605a2046c003030a12f2044c55f0aae1b3c2cc80010a6100e601c81d680cb01f44fd403f8312024201ac565007e07d401a403f8fce29048708be1007e43c45c2403f806a01945ee803f1b8a2f62032c7530fae1d643a792650042046c22f90e7066e406416c86b3007e2ea41639174807f00840c34035806a43843f3802117c22b8c5208bdd011a15d40bc81871b8a02245ec811b0c9200fc5c287431b4500fe9328bdf0d661e7c5eb82bf226a2cda01ac02113b1000e8508203006a000c03280a9041a33cc67c8cc9047600fc90540a98006071c03240358406000c03280a9006a001c2c680b3195a31f428481cb021902ce00182030152041c01acdf31ade331401a8b790e2a1d9c10e40a9840609cc6f981c5000602a46cb8cad006a069c386872f031a02d41018d97046e09cc00191f305be042405990051b8e082470c8d070b3a0d1a0c6c2371a6209cc0328d4d1bf6092c14f84c5042102a610182731be6000c11a80a9031a090412a82dd05be02d4106824704a50956032850900660424059836b05e1090611a82730152063410181090e4108d610182731be600840c6810904e61a7c16f86ad05b61904333418d80ca06b417082db0319087627683108407166412a41fd8d860bba0f6c52915890756392873b0ff5067e59e815d16bd060e2ba81ec80df1a14037417580422c4c93287be82e700e40e7407780ee026c1aa40ff88b203fa045c41d011500f62b5803c807717f401d416b8306008413c414f80020872077d23b01dd03c61d4839d17a10386324843881472c3c01089c9074e2c142458b1509022c340ba87bf0afe061422588b501462bdc06780d501360904074831e81472c3c35b8b09004227240c087bf02ea028c00f833722f61eb43d1875b0f6a038425687f915fe095c1018b128147027c051836c815f1c5c54440618d761ad45ff403d83aa0ae455a827b02e62e042b180f1007a2f142a082871e1e1e6474b8f5f00e20b0c0cf80ae807b075415c81731252158c2b385590d8e00f4270816b0a7a05c40fb806123b2182a01ec6c702e624a42b185670ab219d401e81ea81e3158c0b981d505722ad449485670ab2148c3498df3036a138411a814f03fa03c436c42cb8d8e00f427042b9804205cc5c0856317861b0c15c8a3d02f60bb43ac8705016e) (ReplayFast.packedGroup 6 0x1ae07c8101006e0424010806b25aa012c04290cd040a15ac04e843d031d005e00b80dc8197449c1e5824680cf13e40338513092d019e27c80670b320d4a04bc0210219019e04b8021002e13e42528001006e09448fc80210b32019a04bc02123f6003c27c879d077e00bc04b819f2381025e0079265087a025a03ccb8d07462742007c00f021218b427c8047035d00fe01f83bf06b638ec70f80cb06f200cc722856500f218b401683dd02ee0c3a007d11702a2003c07741778ebe403c27c83531c5206bc252853d0c5a05dc289802d1c7a0d8c1938e4107d210ec1e340cb86b638ec27c920b045606bc2528627031a032a009c01321a503c60788068808f011c13041558e7e01640cb8dc30329045610785a282230444551850f099617cc28a81b7259608142b581890ffa092401e4111a596000410285590ace138433a82ca808f158c003804702161bf42b28494809f06f4027811081d346d459a8d9d057a409a02ec6d300b900fe2cc803e81bf49942a040dd800e037205dc6990bee03a2053cb8f058e292a049c12d03324994212809317222fac5b18bff149a179c20880a7098e02ec5fe80df03fa03fe1438ac481bf0ecc3aa87590ea21e5c3a7872501ca0fc407f8b4102aa037c322828d042e07a415881ad03062ba205dc1910175029e5c8926517fe00844f28191084a029c5fe80bba232159424940a78822179c0bf81c91589024e0cc92650042115c049925d01760b1c05389db17d216fc0cd40a783b642da049c649004204544da8a2d1496290c51086b90b7e49d42f38a0d012628640728d39014d024e00080eb051a141c10b81e924d61a8415881ad01b20344503809304a228fa08ac021022a42dc0c287ad171e278c3ad86b9058e4bb20ccc41d046e466a0c2d0b70f4e1e3c1d985bf07c904565c38be902f60b1c08a412da5ce41a2042c0070109031e0ab80c7025905a631f8ac282c31ea4111415b8a2642d2091c1d303a23892070c63f1625035e36385d5088d010625481cd0081035673a879d01c1033e0028b8a819311cc90382c72261001e002802101ae035406480cf02de07fc281800714ba07d405785dd084605848bf87be819f033c01080050112079a067c021000a0224102819902b5032606780210192084a067c0210002033c06a8123030a05a404d800503fe47020c2c0c90246061410a8ff920a1032609180cf01aa035c0c2807f23160abc241865901910856010821381120812104c9e517f20eac5fe420384261fd20efc4cd03bd0146028879c83930a1c13241a38002068a0d5c40d0391032e065913e833306640d541e9842e09a20f3c6e30409077e26d85ad0a7d04562df811483b747b487841cd8c8611b41c941c7831a2b6a0d9d26903bd06a690c822e80f313dc0d740278136009c03c8718833f1dcc1ca419da4ca03ea0cdc17f022901e603c8156831f02dc4f48d10822b1ae41c384e4822346d4958839481f700848e040cd8ec60bd2057c0af0dae41e40b780cd01f600b42a08f9d03a602ca07dc18f20a21a6483c816f022103360c790510d3203ec0b786d7019a41e4965929f005a008408a81338266278a08ac021022a066c1d589c113ca26d413f82c1139a141c4e7419b97fa2b0452482c104fe067a08acabf148e2fe413f82c11676141c5ae40cd82de4b2c066818f20a21a6436b9079259600843df802101f604541648a4702a726d41d58a48822b2b145fc8285064200b2066c0cd162502be0c790510d3241e40b792cb01ae26c42ee80af1f3e044694f80fb81da045420440af831e414434c80d501f6035c136816f0dae15040c790510d32035407d80d7259617744d8907900423fd40cd80af0222415c94f87bf045a00b2088c0d5004201ac96a804b22d64a7c782802d039a3f8a077c62d088603bc3b281110a81054631691f50886144c288854921c24a4a0a4c67502a1040e13985eb0bc214542cc8aa30bc103ee82081cf1001011e13081492142035c14a8245021643a408180fb020e16342cc809f02a601640ce8565008e1cfa0a4c021021643a408382610b3205242b281ff098e168c04f859482a73e147cd8e511f463e842ca81e8829302241304133a3022fea03ac0210ad6158c03a843d016d01d601e856b0ac6340412f80b70ad61a04156819101fa0822038c16b03f628d2018c56b0ac60562016ce931e1a00c40168e4300e23dcc099806b009a012c7b18ee325be01d45bc8f670e2a1a443b3821d1eb504ce01680371c8501c60168e4300e2478c7ad4085a04a0212038c3090b3213d47498f0d1e9e15041b5807102de00f43ca82a102661daa033d265238100fe033838b0b9a1a32016c1491ee6166474986df06a63b8c01681c7007e3d6a016ce93038e3d6c0558f670cde12e437c8715005a13cc1df8f7482933a4c291805b0dbe02ac1138f0d0292054c1ad8322832f2e0c1ce89d0832b06544eb89dd13ca26d419c82c71ae106561ce8a3f179a096c5ea41638d961a04259415380e213d420c41518cf6058a00dc02102a2166405b801b094105460108565010215040b7926504620812087c10f0929050e239863721e1049628a84f704cd046621d8196822b008400090552106013481781da821f431c24840e9a1be108a070c191090502e6000815080a7014c0e1409f813e2fe4523847117b5))) (q (q (ReplayFast.packedGroup 6 0x2163e880fa8107033406d404b817a01dc2b4855b0212007c02380af03d6038c04281a3048e11d418c80f90096013404a81f301d61014041853505fa0402098c01f022d02f60848047015e01dc1ba801f03d6406407d40418082024203bc01f02b101ce0af80ac803b2cd400e40699b2a01dc0e5406582fe01ca02ac05500d20e6c04b4021804202f2031c02100c900060008062808b0084022403b804200ea095c02102a50436000810c824f008497b4123804204ca02ec00100b904460108110824300040ef411d80420822063c001018d009e000802680e3008403841198042198203bc00100ed01a601080688007000400140c38002030a08bc0210f7d043e00082508207008408e409b8002026a062c021018903ce00082a681e3008433640eb80021ef2073c0210f41038e010902e81c3000429f40dd8002139a06dc0010545035e01081fa81a700040f040cf80424b82064c00101cd02ee00081a0816f00848c440b580422722056c02113a1029e01089e4814b00844e640a18042277204bc02113ad023e01089de80ff00844ed407b8042278a039c021137101b601089b480cb00d40df406389fa45cc0d0814880af008402b4051808e38e408190a11c964a341b58e20808b2f1c5e289d5177a2eec20882f28077176c173817f13c5004e0c080cf00c5004600892650022011c5ee800117ea01b40108073171a47040228bfd0d8e001c5248525081a103c5f380ed096e00ec22384cb002501160368bf500e62e3482287530fae1d643a787bb004200448e080b713c22f741d380470002118c047840d081e2f9c267832b00a229240328045162217141c0406d800e00440b7806c80e705bc008406d97ea2f745248465004227840c08b8d0d8a02dc8e083a700ca42a4176840d081e1d645f3874f008a2c441408ac0808b000402380110a8a01141d880d705522ff4558842d17dd019601e80e280232f745fd8007149201ec5c6801117ea10542328525217e43f495c8b5f04ea2c42008c07b004201b4588801100520812008c007149201ec5c68011178605ec5fd86bf17ba0194242847917fa038c5f785bf00e5019603d80071492011c5ee806517fa038c2388f5080cb001c524807b171a0044032406d800e292403d8b8d00222f0c01089e103222fec5ee828300da03cc5f38bef083a11e425a407b825a2f745fd800714922fd420a807f012e2c448668bfd0b7e0be45af815d00f5025e5fd807f050a2b0203fc04700fe4b2c5fe407f825a2fec5ee85bf000e29245fa841502fa35f43dc82f9234e17945888b5f0a0e2cf203dcb3d04fe2b02032d0e1178501060108041003e011c10290790141015e00f8047040a04240574041804207d40f781f1008200840f781f1003e025c94e4041a30a025c023800100ae147c59a8d9d035203dc0d990330c02086405284ff09fa01ec19f876f00fe270455a8065008101fe00f80db00fe062c050407b8002101c03e864701a601ec1a7823c814b007c8f28144812f011c00085690ab6025c1ca851f166a03a41fe868e812f007c3d040918042011c718801f008e028483c82050b121e8200bc091258a3e1c751836b0042482c1158016812342847c380470bc206c47514089848e0d74070407d86ba05a2008c02106b602dc01089e106b603c4560819124be2fec171828703d602940088113230a120c3e740118042278403e835b02f60b8c0648bfd17ba11bc9228aad16222d7c6e1909904ea1264008407982de1502035c1e9026100a6014806b04e64434010801f0a82008c55380791c6213a45c14029804240bc95c80290372068a035c06b0042007c011812113a101ae3d28abe80534ae400f827310020c143548029230603ea014c005003e4ae413990ad040e03ac0f4854100d601642cf89fb15362b140568aa68047008c010801f02660a1c0504023800a008404892b904e6149c0448029050e2b144fd864d21e21d643828023156a11cc03e813e804700144fd90f10ea61f5c01a8471029a008c3248a9b157a141c90c821708f202ec06e402982fe00145ff80a714961ae417687590e0a00a45e2803508e2025c09d8bf0812f00840958dc5231100a65ff86b902fe001405382ed0eb21c14525807d04ee00a41278b6081230084870808901222f141d4801f17f502461438ab50752007c560408993820a1c4f1401f816a166c83581ff0b26011c2b285990122045400f8089012e178205ac599016902262b1808902c902d62b28563040207fc05a808902aa01646e1801e816b07fc2b285630402011c08480890bc22ad45538ac5138227ec03e814280c705e40bf8a2c80833a3474c8e9d0a8e3a9200fc01f0afe018c4f4401f803e04243d78047016a00ba00fc5570abe011c0748565021e010408c81170f3a007a08cccff065e474401740418dfa1664044859b0b26155c2af804701d2080400085650ac604d40d38041092a0b5409383290741043e2cd85930aae15942af8001021e04d415381190381043e2ab855f008e03a400086fd0b32022413881ff0aca158c196838921e6043c02081ab0c3a049c3e0405180a2082a08fc02103b1013e0108186803b4614027400d803a0034229410d83760ba2080d29f084600b2077cab32132193200cc01904f901fe03f811f02ad037625984b50d32493a04ec1230f35) (ReplayFast.packedGroup 6 0x44562807b00fe09cc147829916822ffc03085e90a5226c430981f50fbe0754574407f80f22fe403d8b15158a2f8403f926517fd01fe0088605050a14a497d91f90bba3dea03dc0790dd22fe203cc023014d01de03b8a4680470eac008401f803e008a039c01f00e5008600f802080ef007c0954011803e004203ac01f02e901b600f814a80d7007c17f4069803e02a2031c01f0189017e00f817080bb007c0674055803e0502028c01f016d013e00f810280970a5c31f403b81260a7430d80590f5a1d6c01d4045815a01b405380a1046601fa015c031005600fe00f80de805b042402e402b800200ac00f802d006700dc0e7402d827a039c038802280574b14000c001214238ea000c00106d6387a000c00100ea48340074001802a08ac0008e491c8a0f8c184855d1b0900560078031000743840064001800208ac27e8e1f0006005472280791c7e0d9490540158002005427e803107ba0f5c0168e410196106c8fb40039c3e00c418490cf00ea39142ae8051026e15ac51e4001802a13f40158003001e01d40408e4500020f5c2d58e40802b00fc72384ed002a391427e807500f238fc70f8d330ebe1dd41b28e3322f236141bd822b0109005601f8e4709da387c66387690df600cc184844b0aba38cc0438050801b011c00f800b0056002c00690df0d96003a006c00b081a499400a910d000a112c031800f08f600340228011023e0ea42e1807a808b004408f83a900da01fc05083b307ca1e343c887930e0e039400480a500be02b2006d07901e1002e00a910d0322001406c80d10016108407e800d095e011403484d309b6079400f860300aa134c2a8810f069a36740354045803e41e40258054801b002c210800d0dd200be00f802903d50036005842101a243cc00a910d0aba00341e4833b221a1ba4156804517010036879855d1776001411586e9049a07dc8d781dd0161002e00a800b01aa43cc006802f03f206f2006c01500160354835843d0d3601dc0e18191002a03640649079001a07aa00ac191006e013c084906b017e03e401b81910d360054087804d004d005600f80548017002c00a81910191020604080890c3e0522044c5d30b9a02ec05c819c81031754015400180020212009c17f002500fe8fd803e80f3007c2e34075808e01d203bc01f0b7901c6096803080bb41a401840578422476a025d01903d500c600f803109ee49040388057083e01c401884f700ee007c02b855b01e6011c1a9826f00ce01749494031800e00c404f804b00f2024403b801f008e01041728375028a03ea02bc07100ee007c02b80f70ab615a4044806700ba02040614089809601c402b80f701ea05b400f80910386147c28c839501f5015e038807700ae486c20485f901a5015e03b8057008e156c2b480e880af015c0ad804b0121015e00f804700ae020431f405d80620d6402e405780e217d40258079008e019c2e786410da6024403b853700ae007203cc0770ad6003a038c079008e01c40574079803e07ac00f87c901f5019606b806480e305bc211406582d60194038405d808e091c00740238b1207aa007c00f025a003c011800f003e01e400f8117008e02cc0258077010a38c40a283750472001c04f402382de1772007c02b003e008c02e8117001e007c039801101120b1402580470bc202ca02ec02300ba1772011c023011a007c031408d803e0462011c085003e008c05a8b15022e047c57f817f1b8a2c3422b81a51b45008e015840d0046001c210876b003e004404f8073023a42a436185c50702080c047408997f20eac0534023804626c400f801100c202145c880ad02be004c1d48b811b8a2e2498887f30e0a00143b585431459008e4d88023000e011c3b58f54810b007c0238085024e022405b85dd011a040c8cb8020811b007c09680fa8113007c0ce4085803e15ac02ac05500210176210802a80a7007c0238110805700ac00f8541010a00ac27b801f06a6012c02980470a6a132c02e81eb0f3a07ca042c02b00a6007c0238085041a46b2042d1f90057011c057802b007b007c0f5402b80a600ac0238f2300a6011c31f8b13007a012c834801f00222bfc29380b502fe016c94787550e360e8c5838589035a11dc544403d80a64284023863f005607d479180890132149c5448075053600f2029c047015e014c2b5816300ed014e2ee8067003e07ac046801f00a60212046c0470ec61b440e34053803e011c02980770d1a1c0c04684c080a700ac02384fd0ab60382015c0a3012a00ac060822509aa011c0c88052814700ac0608047044a012c1108e75099a135413540958056030411285b50442025426684d5008e012c73a826a812b007c834819103d60ad40b387272041014e8518e7500a500ae023802b01aa00ac00280a280af007c02b80d2805701dc00f80470ab615a406e802b06a62002015c0770ad600ac00f80470c7e025405e805701a6087c3a2835d024502f60259040812b011c03b85690ab603aa015c077003e011c27e80670b5a15ac6a190850ec60edc14880d300ae09bc01582b303d5015e0dd81ea8097042400f8047015e07ac025801f0109012e04a804b00ce01dc2b4855b0212011c167812100ae03a416b80d2812b042402380af00ee15ac2b4855b003e1b6c04a80eb028e043402b40958212011c057801f03d6)) (q (ReplayFast.packedGroup 5 0x21ec005807d000e4ada000c00d00020024008804106b20062008c22b157221ec005400d8436000400f8009001a11d406c80fd020a010471880190372031a006c22b00120104004800b05ca0da46c2400b803a002600a8109020e02bc004800b001a0452004c01b06b6041c115800b00b6004408380090079004601782fb0055002e00d80150062016c0238011005608ac0c9800a8023011c016803d000a0a04012802f001300dc08484750066075c025838d01050006000803b0216004c0848015000e041406c80d1219a05bc24a849120a2002434d81f500222afc523806b002e0b045ae815d025e071471840118022008c1cf809701362ac2000c0110216004c084844b002a103401e8005000e11d401080650396014c089802900020ee4947808f148e1d64382813880430044361844b002a103400384750922072c6e1811300b201dc85485cb011d004e21080210006005420680110012018400386e90332003401e800508f24614014805d008a004c22087550fc201442df919325422aea010c10b20f200f420e82b2803f01c401e401d868a1ec2002c07324ca004403180ad00262e14001800900221ad40028a2d00722e24324811b0cfa00945c785bf004e02ac010812900b2007c13a801c807337140104027a4ca2e3c008800d06b600140138003015a00240098039145a482c84a8dc5171100e613180ac804f00fc874804323f2004401c8069009e2e0401380208087064401f9246807300fc0c89247032200fc55391f900aa010c01c81730092022c92e81070a19015602391f9154e00cc09e403f821200fc0018009170a11c40028a2c807f00fc2108068807f01bc5538055004200fc013ce5f06e2009a02ace5d1ce601540368783000101be00880639702013e1d480ac809b091c7918024807705bc8fc4025804a004201ad08500ce2b32012c075016a04c41d486bb0c0a000c01d92f5160a00245858dc50bce2c3401a8aff20d2103458489b1004a4c4201dc60525ea0ea45828dc5161a00d43cf8afe806b000c00482e3000a131c506845f1362066a013d0190079002603c8bf924ca01ec5c8800901fe2ffa004c06f00f62e4403c8bf9000a2934053801108821d543ac87970e0a013c0319265178e2ffc01a8dc517e611640048b15004e2fac20883b30bce0fbc18e803a804f0644076927f221a0664068804d006e009a037c08117fe01ec5c880a7002209cc22087590e9e1d543f0807917f20014526807f15d202141d18bd500c640645e38337069200d45f98459023610bc215868b00de0f5429d408581022ffc0f68010810301e49328bf880ff01ec0f1803c80f7) (ReplayFast.packedGroup 3 0x23800100060014033804c800700c4001822b001d0016012804721420024020800b013a13d464387150ece0c42000d0a1002a00048fc8297000200240038e75000a002400880078002019c00f800908ea03640e591f900be001c20f816104520acc0da81f1029d001e8fc8633059e07c40924005a3f2019c01a8057056a0582000c047002a090c00f81f50012000400980071cea0014006800b044e0d641f083d30dea074c7ef400d83ea03bc03e4005801208ac73a80070c7e001443d800d05fa002c84c86bd0515004e000800900230354018400d8456))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26590 : (runProg 6 (evenMask 217) (s26590,get4 s26590 0) p26590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5069 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2229,(R Z5789 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6672,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z269,(R Z4218 u84 84),Z269,Z269⟩,⟨Z1405,(R Z5211 u84 84),Z1405,Z1405⟩,⟨Z2383,(R Z5956 u70 70),Z2383,Z2383⟩,⟨(R u118 Z3220 118),(R Z6924 u70 70),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4496,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5538,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6242,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,Z7388,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),(R Z4668 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1983 40),(R (R Z5708 u36 36) u100 100),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2846 127),(R Z6500 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,(R Z7691 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4010 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1282,(R (R Z5128 u36 36) u100 100),Z1282,Z1282⟩,⟨(R u76 Z2287 76),Z5808,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3101,(R (R Z6720 u70 70) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z343 79),Z4336,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1455,(R Z5254 u84 84),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6008,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4542,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),(R Z5567 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,⟨Z3522,(R Z7487 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u18 Z880 18),Z4714,(R u18 Z880 18),(R u18 Z880 18)⟩,⟨(R u40 Z2039 40),Z5731,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2921 49),Z6536,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3730,(R Z7727 u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4122 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1318,Z1318⟩,⟨Z2342,Z5836,Z2342,Z2342⟩,⟨Z3122,Z6823,Z3122,Z3122⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4402,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1510,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R (R Z6044 u70 70) u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z7030 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4582 u36 36) u100 100),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1893,(R (R Z5616 u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R Z2698 u84 84) u100 100),Z6414,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3578,Z7624,Z3578,Z3578⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2109,(R (R Z5757 u36 36) u100 100),Z2109,Z2109⟩,⟨Z2978,Z6568,Z2978,Z2978⟩,⟨Z3773,Z7762,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4170,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1369,Z5170,Z1369,Z1369⟩,⟨Z2359,Z5856,Z2359,Z2359⟩,⟨Z3175,Z6847,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),Z4454,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5454 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6078 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7333,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z4624 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1928 40),(R (R Z5670 u36 36) u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u118 Z2793 118),Z6464,(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3633,Z7651,Z3633,Z3633⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z4865 u36 36) u100 100),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2150,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2150,Z2150⟩,⟨(R Z3016 u106 106),Z6611,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3860,Z7845,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3978,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1236,Z5103,Z1236,Z1236⟩,⟨Z2240,Z5794,Z2240,Z2240⟩,⟨Z3082,Z6678,Z3082,Z3082⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4226 u84 84) u106 106),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1416,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1416,Z1416⟩,⟨Z2390,Z5982,Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R (R Z6960 u70 70) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4504,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1712,(R (R (R Z5544 u36 36) u100 100) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2598 49),(R Z6252 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7394,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),Z4680,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,(R (R Z5712 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R Z6511 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,(R Z7696 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨Z2312,(R Z5817 u106 106),Z2312,Z2312⟩,⟨Z3109,Z6767,Z3109,Z3109⟩⟩,⟨⟨Z353,Z4352,Z353,Z353⟩,⟨Z1470,(R Z5259 u84 84),Z1470,Z1470⟩,⟨Z2454,Z6015,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6996 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4554 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z5577,Z1808,Z1808⟩,⟨Z2665,(R Z6312 u85 85),Z2665,Z2665⟩,⟨Z3540,(R Z7578 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4722,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u40 Z2046 40),(R Z5735 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2943 113),Z6546,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3738,Z7737,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,(R (R Z5154 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2347,(R Z5840 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6828,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4418,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1519,(R Z5281 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2525 113),(R (R Z6058 u70 70) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z7296 u85 85) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4590,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1899,(R Z5636 u106 106),Z1899,Z1899⟩,⟨(R u49 Z2719 49),Z6434,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7633 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u18 Z973 18),(R (R Z4816 u36 36) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2131 u106 106),(R (R (R Z5761 u36 36) u100 100) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2989,Z6584,Z2989,Z2989⟩,⟨Z3799,Z7775,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4178,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1388,(R Z5175 u106 106),Z1388,Z1388⟩,⟨Z2363,Z5875,Z2363,Z2363⟩,⟨(R Z3198 u54 54),Z6869,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4462,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1628 u24 24),(R (R Z5472 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,(R Z6083 u70 70),Z2541,Z2541⟩,⟨Z3326,(R Z7343 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4636,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1935 40),Z5677,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u118 (R u86 Z2798 86) 118),Z6476,(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3641,Z7663,Z3641,Z3641⟩⟩,⟨⟨(R Z1151 u24 24),Z4877,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,(R (R Z5777 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6619,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1257 u17 17),(R Z5108 u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2245,(R Z5798 u106 106),Z2245,Z2245⟩,⟨Z3091,Z6688,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z317 15),(R Z4238 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1427,(R Z5236 u84 84),Z1427,Z1427⟩,⟨(R Z2397 u106 106),(R Z5988 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),(R Z6974 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4514 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1735 u36 36),(R (R Z5548 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2622 113),Z6262,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R (R Z7434 u85 85) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4692,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2025 u104 104),(R (R Z5716 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2886 118),(R Z6516 u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3715,(R Z7708 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4032,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1293 18),(R Z5141 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2321,(R Z5821 u106 106),Z2321,Z2321⟩,⟨Z3113,Z6776,Z3113,Z3113⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4374,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5266 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2493,Z6020,Z2493,Z2493⟩,⟨(R u127 Z3263 127),(R Z7010 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R (R (R Z4562 u36 36) u100 100) u106 106),Z669,Z669⟩,⟨(R Z1814 u100 100),(R (R Z5598 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2672 u36 36),(R Z6338 u85 85),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3557,(R Z7587 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z923,Z4732,Z923,Z923⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6552,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3746,Z7744,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4150 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1350,Z5159,Z1350,Z1350⟩,⟨Z2351,(R Z5846 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R Z6835 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4432 u36 36) u100 100),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1553,(R (R Z5295 u84 84) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z6063 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R Z7304 u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4602,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,(R Z5656 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z6446,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z7639 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u18 Z984 18),(R (R Z4849 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2137,(R (R Z5765 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2998,Z6590,Z2998,Z2998⟩,⟨Z3829,Z7804,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4198 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,Z5179,Z1393,Z1393⟩,⟨Z2367,Z5915,Z2367,Z2367⟩,⟨(R Z3202 u54 54),Z6875,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4476 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1649 88),(R Z5514 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2549 49),(R Z6088 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z7350 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4648,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1955,(R Z5691 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2808 63),Z6484,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3649,Z7678,Z3649,Z3649⟩⟩,⟨⟨(R u88 Z1162 88),(R Z4887 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2212,(R (R Z5781 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z6655,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1264,(R (R Z5117 u36 36) u100 100),Z1264,Z1264⟩,⟨(R (R Z2267 u12 12) u36 36),Z5804,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3096,Z6706,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z334 79),(R Z4246 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u76 Z1439 76),(R Z5247 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5994,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6982 u70 70) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4524,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5554,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R (R Z7443 u85 85) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4706,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2032 40),Z5723,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6524 u94 94),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,⟨Z3722,(R Z7720 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1303 18),Z5146,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2330,Z5827,Z2330,Z2330⟩,⟨Z3118,(R Z6818 u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z424 1),Z4386,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1503,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1503,Z1503⟩,⟨(R Z2504 u104 104),(R Z6038 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),(R Z7022 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4574 u36 36) u100 100),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1873,(R (R Z5611 u36 36) u100 100),Z1873,Z1873⟩,⟨(R Z2694 u100 100),(R Z6408 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3566,Z7604,Z3566,Z3566⟩⟩,⟨⟨Z960,Z4764,Z960,Z960⟩,⟨Z2095,(R (R Z5753 u36 36) u100 100),Z2095,Z2095⟩,⟨Z2961,Z6559,Z2961,Z2961⟩,⟨Z3760,Z7755,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,⟨Z1362,Z5163,Z1362,Z1362⟩,⟨Z2355,(R Z5850 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6842,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z4444 u106 106),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5312 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6068 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),Z7327,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4610,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R (R Z5663 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6454,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3618,Z7646,Z3618,Z3618⟩⟩,⟨⟨Z1037,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1037,Z1037⟩,⟨Z2142,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2142,Z2142⟩,⟨(R Z3012 u106 106),Z6598,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3848,Z7833,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4210 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1398,Z5188,Z1398,Z1398⟩,⟨Z2376,Z5939,Z2376,Z2376⟩,⟨(R u118 Z3211 118),(R Z6919 u70 70),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4484,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6098 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,Z7359,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R Z4658 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5701,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6495 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3666,Z7684,Z3666,Z3666⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5062 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2219,(R (R Z5785 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u127 Z3056 127),Z6663,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3907 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1228 88),(R Z5070 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2236,Z5790,Z2236,Z2236⟩,⟨Z3068,Z6674,Z3068,Z3068⟩⟩,⟨⟨(R Z270 u22 22),(R Z4220 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1407,(R Z5222 u84 84),Z1407,Z1407⟩,⟨Z2384,Z5966,Z2384,Z2384⟩,⟨(R Z3226 u94 94),(R Z6928 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4498,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6243,Z2594,Z2594⟩,⟨Z3455,Z7389,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z768 15),(R Z4670 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,(R (R Z5709 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u127 Z2847 127),(R Z6503 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3691,(R Z7692 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4012 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1283,(R Z5131 u106 106),Z1283,Z1283⟩,⟨(R (R Z2289 u100 100) u106 106),Z5810,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3105,(R Z6721 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z344 79),Z4340,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1456,(R Z5255 u84 84),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6010,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4544,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1787 u36 36),(R Z5568 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,(R (R Z6307 u85 85) u94 94),Z2647,Z2647⟩,⟨Z3524,(R Z7567 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4716,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u40 Z2040 40),(R Z5732 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2927 49),Z6538,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3733,(R Z7729 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4124 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u74 Z1324 74),(R (R Z5151 u36 36) u100 100),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2343,Z5837,Z2343,Z2343⟩,⟨Z3123,Z6824,Z3123,Z3123⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4404,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1512,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1512,Z1512⟩,⟨(R u49 Z2514 49),(R Z6050 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7033 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4584 u36 36) u100 100),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1894,Z5626,Z1894,Z1894⟩,⟨(R (R Z2699 u84 84) u100 100),Z6420,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3579,Z7626,Z3579,Z3579⟩⟩,⟨⟨(R Z967 u84 84),(R Z4775 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2121,(R (R Z5758 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2981,Z6570,Z2981,Z2981⟩,⟨Z3774,Z7765,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4172,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1375,(R Z5172 u106 106),Z1375,Z1375⟩,⟨Z2360,Z5860,Z2360,Z2360⟩,⟨Z3177,Z6851,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z529 15),Z4456,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1606,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R Z6079 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7338,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1929,(R (R Z5671 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6470,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3635,Z7655,Z3635,Z3635⟩⟩,⟨⟨Z1129,(R (R Z4866 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2153,(R (R Z5774 u36 36) u100 100),Z2153,Z2153⟩,⟨(R Z3017 u106 106),Z6612,(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3861,Z7847,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1247,Z5104,Z1247,Z1247⟩,⟨Z2241,Z5795,Z2241,Z2241⟩,⟨Z3085,Z6679,Z3085,Z3085⟩⟩,⟨⟨Z300,(R Z4230 u84 84),Z300,Z300⟩,⟨Z1421,(R Z5231 u84 84),Z1421,Z1421⟩,⟨Z2394,Z5984,Z2394,Z2394⟩,⟨(R u63 Z3237 63),(R Z6970 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4506,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1729,(R (R Z5545 u36 36) u100 100),Z1729,Z1729⟩,⟨(R u49 Z2609 49),Z6254,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R Z7412 u85 85) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),Z4682,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2019,(R (R Z5713 u36 36) u100 100),Z2019,Z2019⟩,⟨Z2855,(R Z6512 u94 94),Z2855,Z2855⟩,⟨Z3706,(R Z7701 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,Z5137,Z1288,Z1288⟩,⟨Z2317,(R Z5818 u106 106),Z2317,Z2317⟩,⟨Z3110,(R Z6768 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u40 Z366 40),Z4356,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1471,(R (R Z5261 u84 84) u106 106),Z1471,Z1471⟩,⟨(R u40 Z2465 40),Z6016,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3258 127),(R Z6997 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4556 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z5580,Z1809,Z1809⟩,⟨Z2669,(R Z6314 u85 85),Z2669,Z2669⟩,⟨Z3542,(R Z7583 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4724,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u40 Z2050 40),(R Z5736 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2946 113),Z6547,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3739,Z7740,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,(R (R Z5155 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2348,(R Z5842 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R Z6829 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4420,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1521 u22 22),(R Z5284 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2526 113),(R (R Z6059 u70 70) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z7297 u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4592,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1901,(R Z5637 u106 106),Z1901,Z1901⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6436,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3593,(R Z7635 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u18 Z974 18),(R Z4819 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2133 u106 106),(R (R Z5762 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2990,Z6586,Z2990,Z2990⟩,⟨Z3800,Z7783,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4180,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1389,(R Z5176 u106 106),Z1389,Z1389⟩,⟨Z2364,(R Z5879 u70 70),Z2364,Z2364⟩,⟨(R Z3199 u54 54),Z6870,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4466,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1629,(R Z5490 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2543 49),(R Z6084 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R Z7345 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4638,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1937 40),Z5678,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u118 (R u86 Z2799 86) 118),Z6479,(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3642,Z7673,Z3642,Z3642⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4883 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,(R (R Z5778 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u63 Z3031 63),Z6620,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1259 u17 17),Z5110,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2248,(R Z5801 u106 106),Z2248,Z2248⟩,⟨Z3093,Z6691,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),(R Z4240 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1430 76),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2399 u106 106),Z5990,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3244 63),(R Z6977 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,(R (R Z4516 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1736 u36 36),(R (R Z5549 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),Z6264,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R (R Z7436 u85 85) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z792 79),Z4696,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2027 u104 104),(R Z5718 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6518 u94 94),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3716,(R Z7709 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1295,Z5143,Z1295,Z1295⟩,⟨Z2326,(R Z5822 u106 106),Z2326,Z2326⟩,⟨Z3114,(R Z6781 u85 85),Z3114,Z3114⟩⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨(R Z1496 u94 94),(R Z5267 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2501 u104 104),Z6026,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7011 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R (R (R Z4564 u36 36) u100 100) u106 106),Z671,Z671⟩,⟨(R Z1815 u100 100),(R Z5601 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2673 u36 36),(R Z6340 u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3559,Z7592,Z3559,Z3559⟩⟩,⟨⟨Z934,Z4757,Z934,Z934⟩,⟨Z2084,Z5749,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6555,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3756,Z7745,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4152 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,Z5160,Z1355,Z1355⟩,⟨Z2352,(R Z5847 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R Z6836 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4434,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5296 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6064 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z7306 u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4604,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1919,Z5659,Z1919,Z1919⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R Z7640 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u18 Z985 18),Z4855,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2138,(R (R Z5766 u36 36) u100 100),Z2138,Z2138⟩,⟨Z3002,Z6591,Z3002,Z3002⟩,⟨Z3830,Z7807,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4202 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,Z5181,Z1394,Z1394⟩,⟨Z2368,Z5919,Z2368,Z2368⟩,⟨(R Z3203 u54 54),Z6878,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),Z4478,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1650 88),Z5520,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6090 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3359,(R Z7352 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R Z4652 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u118 Z1956 118),(R Z5692 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z2814 63),Z6490,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7679,Z3651,Z3651⟩⟩,⟨⟨(R Z1181 u85 85),Z4892,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2214,(R (R Z5782 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z6656,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1265,Z5118,Z1265,Z1265⟩,⟨Z2274,Z5805,Z2274,Z2274⟩,⟨Z3097,Z6708,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z335 79),(R Z4250 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1442 u84 84),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5998,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4526 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1763 u106 106),Z5555,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2634 113),Z6282,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,(R Z7448 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4708,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2033 40),(R Z5725 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6532 u94 94),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3726,(R Z7723 u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4042,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u18 Z1306 18),Z5147,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2338,Z5832,Z2338,Z2338⟩,⟨Z3119,Z6819,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z426 1),Z4388,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1504,Z1504⟩,⟨(R Z2505 u104 104),(R Z6040 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),(R Z7023 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4576 u36 36) u100 100),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1874,(R (R Z5613 u36 36) u100 100),Z1874,Z1874⟩,⟨(R Z2695 u84 84),Z6410,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,Z7607,Z3572,Z3572⟩⟩,⟨⟨Z961,(R Z4770 u84 84),Z961,Z961⟩,⟨Z2096,(R (R (R Z5754 u36 36) u100 100) u106 106),Z2096,Z2096⟩,⟨Z2965,Z6560,Z2965,Z2965⟩,⟨Z3762,Z7758,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R Z4162 u106 106),Z141,Z141⟩,⟨Z1363,Z5164,Z1363,Z1363⟩,⟨Z2356,(R Z5852 u106 106),Z2356,Z2356⟩,⟨(R u127 Z3164 127),Z6843,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u74 Z502 74),Z4448,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5419,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6070 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,Z7329,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z742 79),Z4612,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1924,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1924,Z1924⟩,⟨(R u118 (R u86 Z2789 86) 118),Z6455,(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3619,Z7647,Z3619,Z3619⟩⟩,⟨⟨Z1038,(R (R Z4862 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2144,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2144,Z2144⟩,⟨Z3013,Z6599,Z3013,Z3013⟩,⟨Z3849,Z7836,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4212 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1399,Z5189,Z1399,Z1399⟩,⟨Z2377,Z5943,Z2377,Z2377⟩,⟨(R u118 Z3214 118),(R Z6920 u70 70),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4488 u106 106),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5528,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6099 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7361,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R Z4660 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6496 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3668,Z7686,Z3668,Z3668⟩⟩,⟨⟨(R u88 Z1218 88),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2223,(R (R Z5786 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z6664,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3927,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5072 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2237,Z5791,Z2237,Z2237⟩,⟨Z3071,Z6675,Z3071,Z3071⟩⟩,⟨⟨(R Z271 u22 22),(R Z4222 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1409,(R Z5223 u84 84),Z1409,Z1409⟩,⟨Z2388,(R Z5970 u85 85),Z2388,Z2388⟩,⟨(R u63 Z3232 63),(R Z6929 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4500,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5542 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6246,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z7391,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4672 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2003,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2003,Z2003⟩,⟨(R u127 Z2849 127),(R Z6504 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R Z7693 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1285,Z5134,Z1285,Z1285⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨Z3106,(R Z6728 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z346 79),(R Z4344 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1464,(R Z5257 u84 84),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6012,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4546,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u36 36),(R Z5569 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2654,(R Z6310 u85 85),Z2654,Z2654⟩,⟨Z3536,Z7573,Z3536,Z3536⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4718,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u40 Z2044 40),(R Z5733 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3735,(R Z7731 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u74 Z1330 74),(R (R Z5152 u36 36) u100 100),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2344,(R Z5838 u106 106),Z2344,Z2344⟩,⟨Z3124,Z6825,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),Z4406,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1513,Z1513⟩,⟨(R u49 Z2518 49),(R Z6054 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7035 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4586 u36 36) u100 100),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1896,(R Z5633 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2713 49),Z6426,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3585,Z7629,Z3585,Z3585⟩⟩,⟨⟨Z969,(R (R Z4777 u84 84) u106 106),Z969,Z969⟩,⟨Z2122,(R (R Z5759 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2984,Z6572,Z2984,Z2984⟩,⟨Z3793,Z7767,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4174,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1377,(R Z5173 u106 106),Z1377,Z1377⟩,⟨Z2361,Z5861,Z2361,Z2361⟩,⟨Z3190,Z6858,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z531 15),Z4458,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1619,(R (R Z5469 u36 36) u100 100),Z1619,Z1619⟩,⟨(R u113 Z2539 113),(R Z6080 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z7339,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4632,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,(R Z5673 u106 106),Z1931,Z1931⟩,⟨(R u118 (R u86 Z2795 86) 118),Z6472,(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3637,Z7659,Z3637,Z3637⟩⟩,⟨⟨Z1141,(R (R Z4867 u36 36) u100 100),Z1141,Z1141⟩,⟨(R Z2159 u10 10),(R (R Z5775 u36 36) u100 100),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3018,Z6616,Z3018,Z3018⟩,⟨Z3864,Z7850,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3982 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1248,(R (R Z5105 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2242,(R Z5796 u106 106),Z2242,Z2242⟩,⟨Z3086,Z6680,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),(R Z4234 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1423 76),(R Z5232 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2395 u106 106),(R Z5986 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4510,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1733 u36 36),(R (R Z5546 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2610 49),Z6255,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7429 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4684,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2022,(R (R Z5714 u36 36) u100 100),Z2022,Z2022⟩,⟨Z2859,(R Z6514 u94 94),Z2859,Z2859⟩,⟨Z3707,(R Z7704 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4028,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1289,(R (R Z5138 u36 36) u100 100),Z1289,Z1289⟩,⟨Z2318,(R Z5819 u106 106),Z2318,Z2318⟩,⟨Z3111,Z6774,Z3111,Z3111⟩⟩,⟨⟨(R Z374 u24 24),Z4360,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1492,(R Z5264 u84 84),Z1492,Z1492⟩,⟨Z2477,Z6018,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R Z6998 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4558 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),Z5583,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2670 u36 36),(R Z6330 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3543,(R Z7584 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z917,Z4726,Z917,Z917⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z5737 u106 106),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3741,Z7742,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,(R (R Z5156 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2349,(R Z5843 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3140 63),(R Z6831 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1522 u22 22),(R Z5291 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2527 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z7299 u85 85),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4596 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,Z5638,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6438,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3602,(R Z7637 u94 94),Z3602,Z3602⟩⟩,⟨⟨Z979,(R (R Z4828 u36 36) u100 100),Z979,Z979⟩,⟨(R Z2134 u106 106),(R (R Z5763 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2992,Z6587,Z2992,Z2992⟩,⟨Z3823,Z7786,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4186,Z194,Z194⟩,⟨Z1390,(R Z5177 u106 106),Z1390,Z1390⟩,⟨Z2365,Z5903,Z2365,Z2365⟩,⟨Z3200,Z6873,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4470,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1630 u24 24),Z5509,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6086 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7348 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),Z4640,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1939 40),(R Z5687 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u118 Z2800 118),Z6480,(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3644,Z7674,Z3644,Z3644⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4884 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2209,(R (R Z5779 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u63 Z3036 63),Z6628,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1260 u17 17),Z5111,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2254,Z5802,Z2254,Z2254⟩,⟨Z3094,Z6692,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),(R Z4242 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1432 76),(R (R Z5240 u84 84) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2400 u106 106),Z5991,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3247 63),(R Z6978 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4518,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1737,(R (R Z5550 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2624 113),Z6274,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R (R Z7440 u85 85) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z793 79),Z4698,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2028 u104 104),Z5721,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),(R Z6520 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3718,(R Z7711 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4036,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1297 18),Z5144,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2328,Z5824,Z2328,Z2328⟩,⟨Z3115,Z6813,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4382 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z5268 u36 36) u84 84) u100 100),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2502 u104 104),Z6027,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3266 63),(R Z7012 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z685,(R (R Z4568 u36 36) u100 100),Z685,Z685⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨Z2678,Z6402,Z2678,Z2678⟩,⟨Z3560,Z7596,Z3560,Z3560⟩⟩,⟨⟨Z935,(R (R Z4758 u36 36) u100 100),Z935,Z935⟩,⟨Z2086,Z5751,Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z6556,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3758,Z7747,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z5161,Z1356,Z1356⟩,⟨Z2353,(R Z5848 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3154 127),(R Z6838 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4436,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5297 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6066 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z7321 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4606,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,Z5660,Z1920,Z1920⟩,⟨(R u118 Z2781 118),(R Z6450 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3616,(R Z7642 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u18 Z986 18),(R (R Z4859 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2139,(R (R Z5767 u36 36) u100 100),Z2139,Z2139⟩,⟨Z3004,Z6592,Z3004,Z3004⟩,⟨Z3832,Z7811,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4206 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1395,Z5183,Z1395,Z1395⟩,⟨Z2369,Z5931,Z2369,Z2369⟩,⟨(R u118 Z3208 118),Z6880,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4480,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1655 u94 94),Z5521,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6091 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3372,Z7357,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),(R Z4654 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u118 Z1958 118),Z5693,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z2815 63),Z6492,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,Z7681,Z3661,Z3661⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z4893,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2217,(R (R Z5783 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6659,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,Z5126,Z1267,Z1267⟩,⟨(R u76 Z2275 76),Z5806,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3099,(R Z6715 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4330 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z5249 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6000,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4534,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R Z5559 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6284,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7479 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u18 Z878 18),Z4710,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u40 Z2034 40),Z5726,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2912,Z6534,Z2912,Z2912⟩,⟨Z3727,(R Z7724 u94 94),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,⟨(R Z1311 u10 10),(R (R Z5148 u36 36) u100 100),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2339,Z5834,Z2339,Z2339⟩,⟨Z3120,Z6820,Z3120,Z3120⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4396 u106 106),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1506,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1506,Z1506⟩,⟨(R u49 Z2509 49),(R (R Z6042 u70 70) u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R Z7026 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R (R Z4578 u36 36) u100 100),Z695,Z695⟩,⟨Z1885,(R (R Z5614 u36 36) u100 100),Z1885,Z1885⟩,⟨(R (R Z2696 u84 84) u100 100),Z6411,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3575,Z7608,Z3575,Z3575⟩⟩,⟨⟨(R Z964 u84 84),(R Z4771 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2104,(R (R Z5755 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2968,Z6566,Z2968,Z2968⟩,⟨Z3763,Z7759,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4164 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1364,(R Z5165 u106 106),Z1364,Z1364⟩,⟨Z2357,Z5853,Z2357,Z2357⟩,⟨(R u127 Z3165 127),Z6844,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4450,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6071 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7331,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4618,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1925 40),(R (R Z5668 u36 36) u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u118 Z2790 118),Z6456,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3620,Z7648,Z3620,Z3620⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R (R Z4863 u36 36) u100 100),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2147,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2147,Z2147⟩,⟨(R Z3014 u106 106),Z6608,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3854,Z7839,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z262,(R (R (R Z4214 u36 36) u84 84) u100 100),Z262,Z262⟩,⟨Z1401,Z5191,Z1401,Z1401⟩,⟨Z2378,(R Z5954 u70 70),Z2378,Z2378⟩,⟨Z3215,(R (R Z6921 u70 70) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4492,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5531,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6100 u70 70),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3393,Z7373,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z762 15),(R Z4662 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1978 40),Z5706,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2837 127),(R Z6498 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R Z7688 u94 94),Z3686,Z3686⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5064 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2224,(R (R Z5787 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u127 Z3061 127),Z6669,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3939,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,(R (R Z5092 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2238,Z5792,Z2238,Z2238⟩,⟨Z3073,Z6676,Z3073,Z3073⟩⟩,⟨⟨(R Z272 u22 22),(R Z4224 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1412,(R Z5224 u84 84),Z1412,Z1412⟩,⟨Z2389,Z5978,Z2389,Z2389⟩,⟨(R u63 Z3233 63),(R Z6931 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4502,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5543 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6250 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7392,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R (R Z5711 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6510 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3701,(R Z7694 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4016,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1286,Z5135,Z1286,Z1286⟩,⟨Z2300,Z5813,Z2300,Z2300⟩,⟨Z3108,Z6766,Z3108,Z3108⟩⟩,⟨⟨Z349,Z4348,Z349,Z349⟩,⟨Z1465,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6014,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6993 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4550,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u36 36),(R Z5571 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2660,(R Z6311 u85 85),Z2660,Z2660⟩,⟨Z3539,Z7577,Z3539,Z3539⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4720,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u40 Z2045 40),(R Z5734 u106 106),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2940 113),Z6540,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3737,Z7736,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5153 u36 36) u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2345,(R Z5839 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3126 63),Z6826,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4410,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,(R (R Z5278 u84 84) u106 106),Z1516,Z1516⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6056 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3291 127),(R Z7294 u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4588 u36 36) u100 100),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1897,(R Z5634 u106 106),Z1897,Z1897⟩,⟨(R u49 Z2718 49),Z6430,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3589,Z7631,Z3589,Z3589⟩⟩,⟨⟨(R u18 Z972 18),(R Z4782 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2130 u106 106),(R (R Z5760 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2987,Z6582,Z2987,Z2987⟩,⟨Z3794,Z7770,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4176,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1382,(R Z5174 u106 106),Z1382,Z1382⟩,⟨Z2362,Z5865,Z2362,Z2362⟩,⟨Z3196,Z6862,Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4460,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1627 u24 24),(R (R Z5471 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),(R Z6082 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z7340,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1933,Z5676,Z1933,Z1933⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6474,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3639,Z7662,Z3639,Z3639⟩⟩,⟨⟨Z1142,Z4872,Z1142,Z1142⟩,⟨(R Z2162 u10 10),(R (R Z5776 u36 36) u100 100),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3024 63),Z6618,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3984 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1256 u17 17),Z5106,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2243,(R Z5797 u106 106),Z2243,Z2243⟩,⟨Z3087,Z6686,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),(R Z4236 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1426 76),(R Z5235 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2396 u106 106),(R Z5987 u94 94),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3239 63),(R Z6972 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4512,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1734 u36 36),(R (R Z5547 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2621 113),Z6256,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z7431 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4690,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2024 u104 104),(R (R Z5715 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6515 u94 94),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3710,(R Z7707 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1290 18),Z5139,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2319,(R Z5820 u106 106),Z2319,Z2319⟩,⟨Z3112,Z6775,Z3112,Z3112⟩⟩,⟨⟨(R u88 Z385 88),Z4370,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5265 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2492,Z6019,Z2492,Z2492⟩,⟨(R u127 Z3261 127),(R Z7000 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4560 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),(R Z5591 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2671 u36 36),(R Z6336 u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3553,(R Z7585 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z922,Z4730,Z922,Z922⟩,⟨(R u40 (R Z2052 u36 36) 40),Z5738,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u113 Z2952 113),Z6551,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3745,Z7743,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,(R Z5158 u106 106),Z1349,Z1349⟩,⟨Z2350,(R Z5845 u106 106),Z2350,Z2350⟩,⟨(R u127 Z3151 127),(R Z6834 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4426,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R Z1525 u22 22),(R (R Z5294 u84 84) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2528 113),(R Z6062 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R Z7303 u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4600,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R (R Z5653 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6440,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3613,(R Z7638 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z980,(R (R Z4839 u36 36) u100 100),Z980,Z980⟩,⟨Z2135,(R (R Z5764 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2995,Z6588,Z2995,Z2995⟩,⟨Z3827,Z7793,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4188,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨Z2366,(R Z5911 u94 94),Z2366,Z2366⟩,⟨(R Z3201 u54 54),Z6874,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4474 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),Z5510,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6087 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3353,(R Z7349 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z752 79),Z4644,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1942,(R Z5689 u106 106),Z1942,Z1942⟩,⟨Z2806,Z6482,Z2806,Z2806⟩,⟨Z3647,Z7677,Z3647,Z3647⟩⟩,⟨⟨(R u88 Z1161 88),(R Z4885 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2210,(R (R Z5780 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u63 Z3037 63),Z6654,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1262,Z5114,Z1262,Z1262⟩,⟨(R Z2263 u36 36),Z5803,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3095,Z6700,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z331 79),(R Z4244 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1436 76),(R Z5245 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6979 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4522,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5552 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2632 113),Z6278,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R (R Z7441 u85 85) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z794 79),Z4700,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2029,Z5722,Z2029,Z2029⟩,⟨(R u118 Z2896 118),(R Z6522 u94 94),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3719,(R Z7718 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4038,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u18 Z1299 18),Z5145,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2329,Z5826,Z2329,Z2329⟩,⟨Z3117,Z6817,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4384 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1501,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1501,Z1501⟩,⟨Z2503,Z6028,Z2503,Z2503⟩,⟨(R u63 Z3267 63),(R Z7015 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R (R Z4572 u36 36) u100 100),Z691,Z691⟩,⟨Z1871,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1871,Z1871⟩,⟨Z2684,Z6404,Z2684,Z2684⟩,⟨Z3561,Z7600,Z3561,Z3561⟩⟩,⟨⟨(R Z941 u17 17),(R Z4761 u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2087,Z5752,Z2087,Z2087⟩,⟨(R u113 Z2958 113),Z6558,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3759,Z7754,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,Z5162,Z1357,Z1357⟩,⟨Z2354,(R Z5849 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6840,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4440,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5299 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6067 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z7324,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4608,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1922,Z5661,Z1922,Z1922⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6452 u94 94),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3617,Z7644,Z3617,Z3617⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4860 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2141,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2141,Z2141⟩,⟨Z3006,Z6597,Z3006,Z3006⟩,⟨Z3847,Z7814,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4208 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1396,Z5186,Z1396,Z1396⟩,⟨Z2370,Z5935,Z2370,Z2370⟩,⟨Z3209,(R (R Z6917 u70 70) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),Z4482,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,(R (R Z5522 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6092 u70 70),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3375,Z7358,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),(R Z4656 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u118 Z1967 118),Z5696,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u63 Z2821 63),(R Z6494 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3663,Z7682,Z3663,Z3663⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5061 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2218,(R (R Z5784 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z6660,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4008,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1274,Z5127,Z1274,Z1274⟩,⟨(R u76 Z2278 76),Z5807,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3100,(R Z6719 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4332 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R (R Z5251 u84 84) u106 106),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6006,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4538,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,Z5564,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,(R Z7485 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u18 Z879 18),Z4712,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u40 Z2038 40),Z5730,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2920 49),Z6535,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R Z7726 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u74 Z1317 74),(R (R Z5149 u36 36) u100 100),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2340,Z5835,Z2340,Z2340⟩,⟨Z3121,Z6821,Z3121,Z3121⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4400,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1507,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2510 49),(R (R Z6043 u70 70) u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R Z7027 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4580 u36 36) u100 100),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1886,(R (R Z5615 u36 36) u100 100),Z1886,Z1886⟩,⟨(R (R Z2697 u84 84) u100 100),Z6412,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3577,Z7623,Z3577,Z3577⟩⟩,⟨⟨(R Z965 u84 84),(R Z4773 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2108,(R (R Z5756 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2977,Z6567,Z2977,Z2977⟩,⟨Z3765,Z7760,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4168,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1366,Z5166,Z1366,Z1366⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6845,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5430,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6072 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7332 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4620,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1926 40),(R (R Z5669 u36 36) u100 100),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6458,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3632,Z7649,Z3632,Z3632⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z4864 u36 36) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2148,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2148,Z2148⟩,⟨(R Z3015 u106 106),Z6610,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3858,Z7841,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1403,Z5192,Z1403,Z1403⟩,⟨Z2382,(R Z5955 u70 70),Z2382,Z2382⟩,⟨(R u118 Z3217 118),(R Z6922 u70 70),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u76 Z600 76),Z4494,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5532 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6234 u85 85),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3395,Z7387,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),(R Z4664 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1980 40),Z5707,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2840 127),(R Z6499 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3689,(R Z7689 u94 94),Z3689,Z3689⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5066 u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2225,(R (R Z5788 u36 36) u100 100),Z2225,Z2225⟩,⟨(R u127 Z3062 127),Z6670,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26590 ok26590)
