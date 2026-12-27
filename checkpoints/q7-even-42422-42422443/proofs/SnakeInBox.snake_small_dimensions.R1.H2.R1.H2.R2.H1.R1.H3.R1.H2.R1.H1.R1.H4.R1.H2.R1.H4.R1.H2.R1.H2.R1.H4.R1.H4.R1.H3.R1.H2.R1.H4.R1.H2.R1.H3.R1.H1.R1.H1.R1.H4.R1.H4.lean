import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s26895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848735823216664) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 1135017068937674798) (lf 15100813469) (lf 15100813469)) (node (lf 16174932113) (lf 1004418176765280294) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 882798990016725028) (lf 8121147447) (lf 8121147447))) (node (node (lf 9740205138888510980100) (lf 119859251011674) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 7600977402648716738632) (lf 11745419407) (lf 11745419407)) (node (lf 2039961) (lf 1098986074036666436) (lf 2039961) (lf 2039961)) (node (lf 2023663) (lf 891813887463702584) (lf 2023663) (lf 2023663))) (node (node (lf 9731956877) (lf 1008908580776837136) (lf 9731956877) (lf 9731956877)) (node (lf 16711622809) (lf 1004403881100640264) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 630578721870413832) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 31337759301653) (lf 8855401009271242670104) (lf 31337759301653) (lf 31337759301653)) (node (lf 15638012101) (lf 882810540257738772) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 1044912086343516172) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 1204359) (lf 131954482839664) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1080963978207559734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1080987069563076752) (lf 945860936517435434) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 13872528070710259515496) (lf 107758314094628) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624254603) (lf 138551887462467) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 1135043458961965128) (lf 133602945179827) (lf 133602945179827)) (node (lf 999919527894007962) (lf 1098987173548294214) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249018097) (lf 891820485607211076) (lf 17249018097) (lf 17249018097))) (node (node (lf 3422773267) (lf 900805697582202904) (lf 3422773267) (lf 3422773267)) (node (lf 565315) (lf 105012488142856) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 7231871349203642138632) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 12416393353) (lf 100067639001142) (lf 12416393353) (lf 12416393353)) (node (lf 120410416455883) (lf 1044916484390510612) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662171752) (lf 828739303424589836) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244397))) (node (node (node (lf 4630683653) (lf 12483723427) (lf 4630683653) (lf 4630683653)) (node (lf 1908873) (lf 1117005969366122574) (lf 1908873) (lf 1908873)) (node (lf 16443400341) (lf 1099000916571226162) (lf 16443400341) (lf 16443400341)) (node (lf 8255266907) (lf 134148203970596) (lf 8255266907) (lf 8255266907))) (node (node (lf 112710479093893) (lf 138553096429658) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152768102578) (lf 8265105228598277226574) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827035) (lf 115455097012306) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 1044946171472969802) (lf 3260681) (lf 3260681))) (node (node (lf 1243006692703223812) (lf 1008905282778824728) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8412634141899923931268) (lf 1004400582834143244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 7748515291257270468616) (lf 66527500738633) (lf 66527500738633)) (lf 3342663)) (node (node (lf 87971467575436) (lf 918844285615964232) (lf 87971467575436) (lf 87971467575436)) (node (lf 59929625468997) (lf 107758515421220) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255332403) (lf 8560235083095773691916) (lf 8255332403) (lf 8255332403)) (lf 3473785))) (node (node (node (lf 10134560903) (lf 900827140072210486) (lf 10134560903) (lf 10134560903)) (node (lf 892971) (lf 1135017069474545718) (lf 892971) (lf 892971)) (node (lf 16577650839) (lf 1099000916973879352) (lf 16577650839) (lf 16577650839)) (node (lf 17181942004) (lf 8560181056392919564330) (lf 17181942004) (lf 17181942004))) (node (node (lf 9731956871) (lf 918820095554846736) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 12818571300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 127556167499880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375385)) (node (node (lf 1237015) (lf 7527172385566955733016) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 122604942622732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 1098953083654602760) (lf 7449960523) (lf 7449960523)) (lf 3277139)) (node (node (lf 1564827) (lf 138553096110170) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 127558314950692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 204517216788580) (lf 765693307761541140) (lf 204517216788580) (lf 204517216788580)) (lf 102265521307664)))) (node (node (node (node (lf 548869) (lf 981891931351760920) (lf 548869) (lf 548869)) (node (lf 1008894837687255184) (lf 8855355985369596788782) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 16175079629) (lf 1044957720237375526) (lf 16175079629) (lf 16175079629)) (node (lf 16712130775) (lf 93464662720548) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268778629) (lf 131954483085424) (lf 10268778629) (lf 10268778629)) (node (lf 131403384971407) (lf 8855355999663247949896) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 909835982755938374) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 909828285973217336) (lf 1958079) (lf 1958079))) (node (node (lf 9731940489) (lf 9150485859658302554128) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 891817738707189768) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 666607518889443336) (lf 7047258149) (lf 7047258149)) (lf 3162411)) (node (node (lf 10330428900450345598996) (lf 1135026963066077208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1908937) (lf 891794096455729172) (lf 1908937) (lf 1908937)) (node (lf 16175194347) (lf 6789149493632830849036) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 1597579) (lf 107214464729134) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 123157786034272) (lf 15503581351) (lf 15503581351)) (node (lf 63228026183699) (lf 93465736896554) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710125199416) (lf 1044943972181000228) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624369291) (lf 981896874993221667) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 9150512914241415659596) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817037) (lf 945866978798223434) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 1044942872669552708) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 1080949682677350424) (lf 10403094675) (lf 10403094675)) (node (lf 1614019) (lf 1098953083654496264) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 6789167505832317108232) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 10537361555) (lf 113261778534478) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478226456770) (lf 1098983322371915796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194345) (lf 7453367388276404027404) (lf 16175194345) (lf 16175194345)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 113262785364046) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 138552827871318) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443285653) (lf 891817741928415288) (lf 16443285653) (lf 16443285653)) (node (lf 16980598971) (lf 765703203366191142) (lf 16980598971) (lf 16980598971))) (node (node (lf 918820095555379338) (lf 138555109695608) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134152768102548) (lf 9150593980134220103758) (lf 134152768102548) (lf 134152768102548)) (node (lf 70925010313249) (lf 115455969452114) (lf 70925010313249) (lf 70925010313249)) (node (lf 3244301) (lf 1044950569519480914) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190675) (lf 837769596450029592) (lf 99516071190675) (lf 99516071190675)) (node (lf 98531217821735768226848834) (lf 1004410478438940684) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004680) (lf 7453376393276635529224) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260747)) (node (node (lf 778273) (lf 138551888150600) (lf 778273) (lf 778273)) (node (lf 12249124496039062568972) (lf 122608834625572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 1098955282677727244) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 981891933365026870) (lf 13355835527) (lf 13355835527)) (node (lf 7315169293) (lf 8265123229802647207990) (lf 7315169293) (lf 7315169293)) (node (lf 2040023) (lf 909834883244310596) (lf 2040023) (lf 2040023)) (node (lf 1007727) (lf 1044928579018391594) (lf 1007727) (lf 1007727))) (node (node (lf 11745222791) (lf 1135002773273034768) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 860268901815189512) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1099005860212703327) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 5838659603) (lf 8855337958876459368472) (lf 5838659603) (lf 5838659603)) (node (lf 40136939708425) (lf 105013292859412) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 7453151215494289850380) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 1826967) (lf 138555109376120) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 134153237332004) (lf 16040714439) (lf 16040714439)) (node (lf 16980582645) (lf 945837292856688660) (lf 16980582645) (lf 16980582645)) (lf 963877532305375248)))) (node (node (node (node (lf 286739) (lf 138551552573464) (lf 286739) (lf 286739)) (node (lf 417827) (lf 9150593962542034059310) (lf 417827) (lf 417827)) (node (lf 15101141137) (lf 1099000915765919782) (lf 15101141137) (lf 15101141137)) (node (lf 16577781975) (lf 882806686598234148) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885787659) (lf 918844286085726280) (lf 2885787659) (lf 2885787659)) (node (lf 16174669969) (lf 9150512912042392404040) (lf 16174669969) (lf 16174669969)) (node (lf 51133398212635) (lf 1004418178912763974) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034785) (lf 1044936275599786040) (lf 8658034785) (lf 8658034785))) (node (node (lf 1187977) (lf 9150503874056812068880) (lf 1187977) (lf 1187977)) (node (lf 1126004372998078618) (lf 945860934235734024) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 882780298319003656) (lf 7852564549) (lf 7852564549)) (lf 3162419)) (node (node (lf 10268893321) (lf 9150666008041444212760) (lf 10268893321) (lf 10268893321)) (node (lf 50033081294923) (lf 1004413777510744084) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 7305676342096147333132) (lf 16040943791) (lf 16040943791)) (lf 3260771))) (node (node (node (lf 872488965) (lf 900827139535339566) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 1008916279774150728) (lf 1515687) (lf 1515687)) (node (lf 12470512453668770955282) (lf 1004403883919212594) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249018101) (lf 1044946171204288548) (lf 17249018101) (lf 17249018101))) (node (node (lf 1140957195) (lf 1008919579315667022) (lf 1140957195) (lf 1140957195)) (node (lf 8929043885775664726162) (lf 8265123241897275113548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 191321265094732) (lf 122609103241290) (lf 191321265094732) (lf 191321265094732)) (node (lf 3260675) (lf 8560199086184591867974) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 6715398552731947221016) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 1004384090159480844) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 765686710691774472) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 12550627475) (lf 136351522717816) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 122606686879780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 8560181039900245147660) (lf 17248952553) (lf 17248952553)) (lf 3195253))) (node (node (node (lf 882786900221427845) (lf 131954483036272) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944579064422562) (lf 1117015864970772576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834326425623) (lf 1004418177973239864) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 945847188461338662) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973579) (lf 7526956208386795044880) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 8855419057754612645974) (lf 65424633258023) (lf 65424633258023)) (node (lf 2105569) (lf 127556167467100) (lf 2105569) (lf 2105569)) (node (lf 3440913) (lf 1099005860212736104) (lf 3440913) (lf 3440913))) (node (node (lf 99516339658901) (lf 8264961083723387158552) (lf 99516339658901) (lf 99516339658901)) (node (lf 98531217821735768159698950) (lf 1004413776973873164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 909801897694150664) (lf 15638257865) (lf 15638257865)) (lf 3359055)) (node (node (lf 10551960966120767406094) (lf 1080976071224852556) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 13758980237) (lf 115461539381284) (lf 13758980237) (lf 13758980237)) (node (lf 16846315699) (lf 765693303332306964) (lf 16846315699) (lf 16846315699)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 138551552819254) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 1135043457754005558) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101255833) (lf 1004418178778546244) (lf 15101255833) (lf 15101255833)) (node (lf 2105591) (lf 7305793459875714990136) (lf 2105591) (lf 2105591))) (node (node (lf 1187857) (lf 963869285968166928) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 74773166325768) (lf 8120639513) (lf 8120639513)) (node (lf 1892547) (lf 5460866824533992112136) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 12282175639) (lf 8043699234030272217112) (lf 12282175639) (lf 12282175639)) (node (lf 13490512069) (lf 1004393986301149204) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764498567338) (lf 765688905285795852) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391835)) (node (node (lf 2214797329) (lf 1116991675312308270) (lf 2214797329) (lf 2214797329)) (node (lf 15101190349) (lf 1004396186532397094) (lf 15101190349) (lf 15101190349)) (node (lf 16712114357) (lf 1098959680724369428) (lf 16712114357) (lf 16712114357)) (lf 107212853936152)))) (node (node (node (node (lf 1204357) (lf 13087752348) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 900819993112412214) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1008919579920498832) (lf 882798991828877354) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 101162317971492) (lf 2039929) (lf 2039929))) (node (node (lf 5033517067) (lf 981894683016511560) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 1135026966287302728) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 1044943978019749958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056865) (lf 1098979471933669432) (lf 1056865) (lf 1056865))) (node (node (lf 1812111379) (lf 1135039057157292048) (lf 1812111379) (lf 1812111379)) (node (lf 1564855) (lf 74773166784520) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 74772964999176) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 10268876937) (lf 900815593455288366) (lf 10268876937) (lf 10268876937)) (node (lf 99739700883462732043010058) (lf 105013293318164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 7231952416195958210572) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 1080971124630487086) (lf 1409392645) (lf 1409392645)) (node (lf 15637880999) (lf 1080976072835465292) (lf 15637880999) (lf 15637880999)) (node (lf 1728709) (lf 1004411580500721714) (lf 1728709) (lf 1728709)) (node (lf 17249018041) (lf 1044950569250865188) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321394720907) (lf 1008923977362178134) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025331) (lf 1135030265090670668) (lf 134702591025331) (lf 134702591025331)) (node (lf 778331) (lf 122609103372362) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 945866978596896842) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 1135002773809905688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940559313576148996) (lf 860278797688422412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 8560117987306438590472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 88521223348365) (lf 1116992773615976502) (lf 88521223348365) (lf 88521223348365)) (node (lf 42336231399437) (lf 122607492284452) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 8560199054298754662412) (lf 7852679251) (lf 7852679251)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 136352529547384) (lf 4764803079) (lf 4764803079)) (node (lf 352293) (lf 138555109572728) (lf 352293) (lf 352293)) (node (lf 103367511432038389123694614) (lf 105015709368376) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140754468946164) (lf 828755797172748330) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5301723147) (lf 1134990678644949008) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957911) (lf 9150593986731289870426) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 14966161500) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 12147957909) (lf 1008908581313708056) (lf 12147957909) (lf 12147957909)) (node (lf 118211393151111) (lf 76972190040076) (lf 118211393151111) (lf 118211393151111)) (node (lf 9150666052579048063176) (lf 945830695786921992) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539279)) (node (node (lf 1564833) (lf 1008919576698421326) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 6376095780) (lf 1695823) (lf 1695823)) (node (lf 1675405039932162148) (lf 81370034765844) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 878285499884830736))) (node (node (node (lf 13745036271621) (lf 113262181245006) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328842320922066958) (lf 138551888396360) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 2040033) (lf 1044942872669577284) (lf 2040033) (lf 2040033)) (node (lf 2056439) (lf 8560172056890246201400) (lf 2056439) (lf 2056439))) (node (node (lf 1224988445433233416) (lf 138550545874960) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416639129) (lf 1004396184519131144) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 7231754255613330292744) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 14429642887) (lf 8265069170114444247064) (lf 14429642887) (lf 14429642887)) (node (lf 13490512009) (lf 801722103908155412) (lf 13490512009) (lf 13490512009)) (node (lf 13429734148749317144652) (lf 891789696731217932) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293533)) (node (node (lf 6509830161) (lf 7527172397661583638574) (lf 6509830161) (lf 6509830161)) (node (lf 16174932169) (lf 1004410480183771174) (lf 16174932169) (lf 16174932169)) (node (lf 9298276040563618513076) (lf 91265639432228) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 107214867202072))))) (node (node (node (node (node (lf 90117) (lf 963853888912646168) (lf 90117) (lf 90117)) (node (lf 10805780625) (lf 7600977388355065577518) (lf 10805780625) (lf 10805780625)) (node (lf 15101173961) (lf 91265841201190) (lf 15101173961) (lf 15101173961)) (node (lf 7986667575) (lf 891806189405683748) (lf 7986667575) (lf 7986667575))) (node (node (lf 9740205143286557491204) (lf 123157785895008) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 7896125307828606435400) (lf 16040452263) (lf 16040452263)) (node (lf 16711950537) (lf 1098986069003329604) (lf 16711950537) (lf 16711950537)) (node (lf 2023647) (lf 8560181064089500958776) (lf 2023647) (lf 2023647))) (node (node (lf 9731956873) (lf 138550948528144) (lf 9731956873) (lf 9731956873)) (node (lf 1116994424628740248) (lf 882810539452432392) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7315726437) (lf 9002641686692668473352) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 18143619751945) (lf 9150548914451132366872) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490495625) (lf 882786897200971796) (lf 13490495625) (lf 13490495625)) (node (lf 7584210991) (lf 76973061996556) (lf 7584210991) (lf 7584210991)) (lf 3440993))) (node (node (node (lf 1335431) (lf 136352529350776) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1116992775226589238) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 945849386612178986) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 1044942872669356068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11476787339) (lf 138551888470088) (lf 11476787339) (lf 11476787339)) (node (lf 102816485367955) (lf 8043708269816829296716) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126021967331868826) (lf 1098987168514957382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249018081) (lf 909834883042984004) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570256915) (lf 918820096091717656) (lf 5570256915) (lf 5570256915)) (node (lf 581699) (lf 74774039224328) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 7748380183268449107976) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 6789122479188201341064) (lf 12483723420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129206509478091) (lf 105013293449236) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200723052) (lf 828739304498331660) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 13087752372) (lf 4630814725) (lf 4630814725)) (node (lf 127555698213000) (lf 138552291000398) (lf 127555698213000) (lf 127555698213000)) (node (lf 2007237) (lf 882810542673657912) (lf 2007237) (lf 2007237)) (node (lf 16980599027) (lf 127550597431332) (lf 16980599027) (lf 16980599027))) (node (node (lf 702640716170477700) (lf 1080987068958376032) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1098979476296319124) (lf 1135024767666667598) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827031) (lf 1044950575089516626) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 1098989367538319434) (lf 3293449) (lf 3293449))) (node (node (lf 151734014066692) (lf 1080962876816883736) (lf 151734014066692) (lf 151734014066692)) (node (lf 1630279) (lf 860288693293219852) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 882780299929878536) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 86321998758028) (lf 1008916278163537992) (lf 86321998758028) (lf 86321998758028)) (node (lf 51132458639373) (lf 122608700391460) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 945832894810177548) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 11208302727) (lf 918841538581725238) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 7896125297933001785398) (lf 7315218445) (lf 7315218445)) (node (lf 9076798001593970114710) (lf 891820491177246788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 891806191956049962) (lf 1056887) (lf 1056887))) (node (node (lf 13892722831) (lf 927827294809604112) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 860264503768612872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 127550597431391) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 3691192343) (lf 7600959361861928157208) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 1098983321835044876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 666609713080860684) (lf 8255266891) (lf 8255266891)) (lf 3293523)) (node (node (lf 1826971) (lf 1080987066341130336) (lf 1826971) (lf 1826971)) (node (lf 13893198023) (lf 12818677796) (lf 13893198023) (lf 13893198023)) (node (lf 136905641320629) (lf 7231952420594004721684) (lf 136905641320629) (lf 136905641320629)) (lf 107214867136528)))) (node (node (node (node (lf 90119) (lf 1008913529116033048) (lf 90119) (lf 90119)) (node (lf 303139) (lf 9150503890549486485550) (lf 303139) (lf 303139)) (node (lf 15101173905) (lf 105014501408806) (lf 15101173905) (lf 15101173905)) (node (lf 16712130743) (lf 1044928579017981988) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268844169) (lf 136351925428344) (lf 10268844169) (lf 10268844169)) (node (lf 8781505959233624260750) (lf 9150503904843137646664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 1004413780866187334) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 909828287046959160) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731940489) (lf 1135017066924408848) (lf 9731940489) (lf 9731940489)) (node (lf 138001260044443) (lf 1004411577682149384) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 747672307484622856) (lf 7852630117) (lf 7852630117)) (lf 3391789)) (node (node (lf 10330428900450345598984) (lf 8855446045267516456984) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1646729) (lf 1004411578487455764) (lf 1646729) (lf 1646729)) (node (lf 16175194343) (lf 747674511205515276) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 1597587) (lf 878301994572759086) (lf 1597587) (lf 1597587)) (node (lf 12282290311) (lf 136351925567608) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668972421186) (lf 122606955888682) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130805) (lf 108858899480612) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624500363) (lf 1008918479804039244) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 8043744298613848326220) (lf 133602945163411) (lf 133602945163411)) (node (lf 1567305453124927564) (lf 1004418179181199434) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3187075) (lf 107759388033092) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 1116978479696379928) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 1099000913752653832) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 7231889363602151653384) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 10537361547) (lf 119858848301146) (lf 10537361547) (lf 10537361547)) (node (lf 8043708269824413548682) (lf 1099000914557960212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194345) (lf 882782498953134092) (lf 16175194345) (lf 16175194345)) (lf 3506545))) (node (node (node (lf 10000375941) (lf 117660831875158) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 1117012566435889242) (lf 129205167055019) (lf 129205167055019)) (node (lf 134154513055892) (lf 1004411580903374904) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 7231952430489609371686) (lf 16846315739) (lf 16846315739))) (node (node (lf 918820095354028164) (lf 810731505474273296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 1135030265224888398) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 122609640243282) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 1098993765584830546) (lf 3293453) (lf 3293453))) (node (node (lf 10268876947) (lf 7379517368183718068248) (lf 10268876947) (lf 10268876947)) (node (lf 98530627489893313900199942) (lf 891817738975625228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860044872) (lf 7748524298456525225992) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293515)) (node (node (lf 221199) (lf 963882480913006668) (lf 221199) (lf 221199)) (node (lf 12249124504285601153036) (lf 111063492804644) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 1044912086612508684) (lf 16577880275) (lf 16577880275)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 1008913531129298998) (lf 11208417415) (lf 11208417415)) (node (lf 892941) (lf 9150593966940080570422) (lf 892941) (lf 892941)) (node (lf 1761433) (lf 1004413780731969604) (lf 1761433) (lf 1761433)) (node (lf 974959) (lf 93465736871978) (lf 974959) (lf 974959))) (node (node (lf 13892706439) (lf 819754097892048912) (lf 13892706439) (lf 13892706439)) (node (lf 3825655833) (lf 666607518017028104) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 134153237332076) (lf 1876131) (lf 1876131)) (lf 3244315)) (node (node (lf 5838921751) (lf 9150485864056349065240) (lf 5838921751) (lf 5838921751)) (node (lf 57729259986953) (lf 81370236092436) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 666609716838957068) (lf 16846250187) (lf 16846250187)) (lf 3490135)) (node (node (lf 1564815) (lf 102266662404142) (lf 1564815) (lf 1564815)) (node (lf 13893165199) (lf 134148203995172) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 1044916484390486036) (lf 139104933028021) (lf 139104933028021)) (lf 1008913528579162128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087703196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1135030263077404718) (lf 1368227) (lf 1368227)) (node (lf 16174882961) (lf 860285396771553322) (lf 16174882961) (lf 16174882961)) (node (lf 16577781943) (lf 891813885987192868) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033271307) (lf 918844288233209928) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 8043744296414825070664) (lf 1974417) (lf 1974417)) (node (lf 50033349713947) (lf 108864469696582) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056889) (lf 101162318266424) (lf 1056889) (lf 1056889))) (node (node (lf 1319057) (lf 1135019265947697168) (lf 1319057) (lf 1319057)) (node (lf 1126004372998013082) (lf 945830694914506760) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564517) (lf 891787497707962376) (lf 7852564517) (lf 7852564517)) (lf 3195187)) (node (node (lf 12416393367) (lf 1135039057694162968) (lf 12416393367) (lf 12416393367)) (node (lf 58829979623499) (lf 945860935041040404) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 765688908641288204) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 927848737299611694) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 1117002670831239240) (lf 1368201) (lf 1368201)) (node (lf 14698602707) (lf 882810542271004722) (lf 14698602707) (lf 14698602707)) (node (lf 16712114409) (lf 111057922768932) (lf 16712114409) (lf 16712114409))) (node (node (lf 1140957189) (lf 1080977173353726030) (lf 1140957189) (lf 1140957189)) (node (lf 8929061900174174208146) (lf 9150566957436944203852) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 191321466445900) (lf 1044946177043005514) (lf 191321466445900) (lf 191321466445900)) (node (lf 3285391) (lf 945864780647383110) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 7379481339386699038744) (lf 12013756563) (lf 12013756563)) (node (lf 11953940561512800755778) (lf 105012755988492) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781959) (lf 7231952413996934955016) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 12550627467) (lf 16912908444) (lf 12550627467) (lf 12550627467)) (node (lf 1679437) (lf 105014769303588) (lf 1679437) (lf 1679437)) (node (lf 1974505) (lf 891789699281633292) (lf 1974505) (lf 1974505)) (lf 3277173))) (node (node (node (lf 1105927) (lf 136351522422819) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 138553498959968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672326) (lf 122607895281720) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 91266713616422) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140973575) (lf 8043465042451602014224) (lf 1140973575) (lf 1140973575)) (node (lf 11437512781245968695318) (lf 1135026967226826838) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843361) (lf 127550328922204) (lf 1843361) (lf 1843361)) (lf 3457297)) (node (node (lf 10537345173) (lf 8855256894083166552088) (lf 10537345173) (lf 10537345173)) (node (lf 118211393167559) (lf 945860934504169484) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016101) (lf 8560199052099731406856) (lf 16712016101) (lf 16712016101)) (lf 3440975)) (node (node (lf 1319067) (lf 1117004868243882060) (lf 1319067) (lf 1319067)) (node (lf 112713566560397) (lf 115455096930340) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 828743699055018004) (lf 16309182643) (lf 16309182643)) (lf 3473791))) (node (node (node (lf 1122313) (lf 109963646361672) (lf 1122313) (lf 1122313)) (node (lf 1360112928808026126) (lf 918844287629230152) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14430052505) (lf 107758515617860) (lf 14430052505) (lf 14430052505)) (node (lf 2105583) (lf 7453367412465659838520) (lf 2105583) (lf 2105583))) (node (node (lf 9346855575561) (lf 1008905282241953808) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 122604673597448) (lf 12416639157) (lf 12416639157)) (node (lf 1892515) (lf 630578717038575624) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 12282159251) (lf 8265060162915189489688) (lf 12282159251) (lf 12282159251)) (node (lf 110514274869385) (lf 860280997248581652) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 801717702841630732) (lf 62129722712141) (lf 62129722712141)) (lf 3178845)) (node (node (lf 270361) (lf 138550546120750) (lf 270361) (lf 270361)) (node (lf 16174932173) (lf 1004400584578973734) (lf 16174932173) (lf 16174932173)) (node (lf 16980549861) (lf 765703198936973348) (lf 16980549861) (lf 16980549861)) (lf 107214464548888)))) (node (node (node (node (lf 1335429) (lf 109964250284104) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 918834391621926966) (lf 1368103) (lf 1368103)) (node (lf 1080977173958426768) (lf 891817740988891178) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 66528440393833) (lf 1098979471933243428) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9597722763) (lf 1008916280780783688) (lf 9597722763) (lf 9597722763)) (node (lf 1378164161560985618) (lf 9150593976835685220424) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 138003407855819) (lf 1044943972181205062) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 7453376426261984362564) (lf 17249050873) (lf 17249050873))) (node (node (lf 3422724115) (lf 1135043455203868688) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 122604674056200) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1044909887320260616) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 12416393365) (lf 918829991964803118) (lf 12416393365) (lf 12416393365)) (node (lf 99740291179273090748661770) (lf 81370236551188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 7305739392490930634764) (lf 1974385) (lf 1974385)) (lf 3260777))) (node (node (node (lf 2483134469) (lf 138550143377454) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 1117004869854494796) (lf 15637733513) (lf 15637733513)) (node (lf 2007251) (lf 945860937054306354) (lf 2007251) (lf 2007251)) (node (lf 16712016057) (lf 115455969345572) (lf 16712016057) (lf 16712016057))) (node (node (lf 112710479093899) (lf 1080981571400237142) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 9150666036628746534988) (lf 134702322573461) (lf 134702322573461)) (node (lf 778327) (lf 1098989367538212938) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 945866979670638666) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 819754098428919832) (lf 1220629) (lf 1220629)) (node (lf 11953940561512599404548) (lf 1004393985764278284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 828737105475076104) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 109963646304328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 59929625469003) (lf 105015708942372) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 909804097791148044) (lf 7852679219) (lf 7852679219)) (lf 3375481))) (node (node (node (lf 4764917767) (lf 16913031348) (lf 4764917767) (lf 4764917767)) (node (lf 2885984269) (lf 7527172402059630149686) (lf 2885984269) (lf 2885984269)) (node (lf 14430134471) (lf 101162318291000) (lf 14430134471) (lf 14430134471)) (node (lf 140754468946164) (lf 7305793452179133595690) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5301723143) (lf 783712106733486096) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 9150666047623862812768) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 134153237332060) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 10537312389) (lf 1080966175351767064) (lf 10537312389) (lf 10537312389)) (node (lf 8486466157489772093634) (lf 1044940126306500620) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1044909887320719368) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 1826977) (lf 138552290803790) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 14966030372) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675405039932162148) (lf 1044916484390027284) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 107212853870608))) (node (node (node (lf 40133315338245) (lf 113262785413198) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745452199) (lf 138552156831820) (lf 11745452199) (lf 11745452199)) (node (lf 1843353) (lf 107764958199876) (lf 1843353) (lf 1843353)) (node (lf 2056431) (lf 882806689282687032) (lf 2056431) (lf 2056431))) (node (node (lf 1224996691971784716) (lf 9150404794865009737744) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622839) (lf 860285394489851912) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 7305541231908302716936) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 14429905047) (lf 9150512885654113337368) (lf 14429905047) (lf 14429905047)) (node (lf 15638012103) (lf 1004400583371014164) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 909804095509135372) (lf 1957999) (lf 1957999)) (lf 3342685)) (node (node (lf 794657) (lf 7600959373956556062766) (lf 794657) (lf 794657)) (node (lf 13893181585) (lf 1004411579695415334) (lf 13893181585) (lf 13893181585)) (node (lf 2023543) (lf 1044926379994693668) (lf 2023543) (lf 2023543)) (lf 900827138058944536))))) (node (node (node (node (node (lf 155653) (lf 963859940656201752) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 7896125293534955274286) (lf 15100813465) (lf 15100813465)) (node (lf 16174915785) (lf 122606687322150) (lf 16174915785) (lf 16174915785)) (node (lf 16712130803) (lf 909820588183601188) (lf 16712130803) (lf 16712130803))) (node (node (lf 9740205143287027277828) (lf 123158390063200) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 96218744414351) (lf 8043699260418551283784) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950489) (lf 1099000917779185732) (lf 16711950489) (lf 16711950489)) (node (lf 2023615) (lf 891813888537444408) (lf 2023615) (lf 2023615))) (node (node (lf 1187983) (lf 7527172381168909221904) (lf 1187983) (lf 1187983)) (node (lf 102816351084699) (lf 882780300131205128) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 666607514057605128) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 31337759285257) (lf 1135024764042788888) (lf 31337759285257) (lf 31337759285257)) (node (lf 15638012101) (lf 1004410478975811604) (lf 15638012101) (lf 15638012101)) (node (lf 7449960527) (lf 1098955282677268492) (lf 7449960527) (lf 7449960527)) (lf 3473761))) (node (node (node (lf 1597575) (lf 16912769180) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 138550680387638) (lf 12282355879) (lf 12282355879)) (node (lf 63228026216531) (lf 1044940128319766570) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872496543863466164280) (lf 107759387836452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624270987) (lf 927853686511222860) (lf 13624270987) (lf 13624270987)) (node (lf 133603213615283) (lf 8265069198701746569292) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126021967331803290) (lf 1099000917913403462) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17248952545) (lf 8560199085085080240196) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570453523) (lf 981870490875019288) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 122604674187272) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 747672312182259720) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 1269787) (lf 109963243651144) (lf 1269787) (lf 1269787)) (node (lf 113813212455051) (lf 81371108990996) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723048) (lf 9002839847275296391180) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375473))) (node (node (node (lf 9463472261) (lf 109964250480712) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1008923976355545174) (lf 1400875) (lf 1400875)) (node (lf 1613973) (lf 882806688410271800) (lf 1613973) (lf 1613973)) (node (lf 16980599019) (lf 1099005860212703268) (lf 16980599019) (lf 16980599019))) (node (node (lf 7526974222789667537028) (lf 138553499082848) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098979476296319124) (lf 8265123242996786741326) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827023) (lf 1044950569250971730) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 1044950569250947154) (lf 3326217) (lf 3326217))) (node (node (lf 151734215417860) (lf 1116991673835913240) (lf 151734215417860) (lf 151734215417860)) (node (lf 47834058006599) (lf 882810539720867852) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 882780301003620360) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195211)) (node (node (lf 87971467526284) (lf 1080973872201597000) (lf 87971467526284) (lf 87971467526284)) (node (lf 59928551661581) (lf 108864469516324) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 1044912086343974924) (lf 16577896691) (lf 16577896691)) (lf 3539321))) (node (node (node (lf 13355786375) (lf 927848737836482614) (lf 13355786375) (lf 13355786375)) (node (lf 303117) (lf 9150503894947532996662) (lf 303117) (lf 303117)) (node (lf 1843415) (lf 891820484734795844) (lf 1843415) (lf 1843415)) (node (lf 1056879) (lf 909820590465564714) (lf 1056879) (lf 1056879))) (node (node (lf 11745222795) (lf 1008892088102420496) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 630578720997998600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 127558314983528) (lf 1925349) (lf 1925349)) (lf 3473689)) (node (node (lf 5838675991) (lf 7896107267041817853976) (lf 5838675991) (lf 5838675991)) (node (lf 1646665) (lf 1098955282677751820) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 6272559594774731063308) (lf 7181262891) (lf 7181262891)) (lf 3342675)) (node (node (lf 1237135) (lf 138553498763360) (lf 1237135) (lf 1237135)) (node (lf 16040714443) (lf 7248535588) (lf 16040714443) (lf 16040714443)) (node (lf 16980549875) (lf 8560117993903508357140) (lf 16980549875) (lf 16980549875)) (lf 900827137522073616)))) (node (node (node (node (lf 155655) (lf 1080971123154092056) (lf 155655) (lf 155655)) (node (lf 319523) (lf 1135019267960963118) (lf 319523) (lf 319523)) (node (lf 16174915729) (lf 91266713640998) (lf 16174915729) (lf 16174915729)) (node (lf 16577880279) (lf 93465736462372) (lf 16577880279) (lf 16577880279))) (node (node (lf 13490135177) (lf 16912957603) (lf 13490135177) (lf 13490135177)) (node (lf 1433745) (lf 1135019269705793608) (lf 1433745) (lf 1433745)) (node (lf 51133398278171) (lf 945864786217418822) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 8560235107285029503032) (lf 2105473) (lf 2105473))) (node (node (lf 1187981) (lf 7896125277042280857616) (lf 1187981) (lf 1187981)) (node (lf 855786745484361882) (lf 909832137216704520) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 765686706262540296) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 84122774184073) (lf 9150593950447406153752) (lf 84122774184073) (lf 84122774184073)) (node (lf 15638012041) (lf 909832138022010900) (lf 15638012041) (lf 15638012041)) (node (lf 16175194319) (lf 6789167508031340363788) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 102266259660846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 16912957620) (lf 15503646887) (lf 15503646887)) (node (lf 12470404365078690807826) (lf 1098983323848310826) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130793) (lf 945866977925742628) (lf 16712130793) (lf 16712130793))) (node (node (lf 7453250302387237781643) (lf 138552156905548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 8265105227498765598796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1567305453124927564) (lf 111063492952138) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3219847) (lf 1044942872938086468) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 138548935327768) (lf 14161191059) (lf 14161191059)) (node (lf 1663171) (lf 860268902083624972) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 7305676339897124077576) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 12550643867) (lf 123157383184480) (lf 12550643867) (lf 12550643867)) (node (lf 8634004080183119200394) (lf 105014500835364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974511) (lf 8560172032700990390284) (lf 1974511) (lf 1974511)) (lf 3539313))) (node (node (node (lf 13221601413) (lf 119859855130714) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715851) (lf 138553096306778) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 1004413779926663224) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 882796793678037030) (lf 16846315707) (lf 16846315707))) (node (node (lf 918820095555379332) (lf 6715299469142098378768) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772796967) (lf 1135043459364618318) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1098993770618060882) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 127550597431388) (lf 3326221) (lf 3326221))) (node (node (lf 10537312403) (lf 7527091320773662916632) (lf 10537312403) (lf 10537312403)) (node (lf 98531217785703672605851654) (lf 1004411577950584844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 891787500258377736) (lf 136905372803303) (lf 136905372803303)) (lf 3342667)) (node (node (lf 188431) (lf 981896879422521420) (lf 188431) (lf 188431)) (node (lf 12249124504285601103884) (lf 111057050353700) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880243) (lf 9003056020057410568204) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 13355901063) (lf 1080971125167358006) (lf 13355901063) (lf 13355901063)) (node (lf 1351139264657915916) (lf 1135030263614275638) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 15101255881) (lf 945863686705791044) (lf 15101255881) (lf 15101255881)) (node (lf 14093889000144529899614) (lf 1044928579286925354) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 13892968591) (lf 102266662158352) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 1004384089891045384) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 134148204101727) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 10268893331) (lf 1135017067461279768) (lf 10268893331) (lf 10268893331)) (node (lf 57729259970569) (lf 122605478903828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 666609717912698892) (lf 16846250155) (lf 16846250155)) (lf 3539287)) (node (node (lf 8191210140627507527822) (lf 900818893198131246) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 134155384815652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 81371108966420) (lf 16712114405) (lf 16712114405)) (lf 1080971122617221136)))) (node (node (node (node (lf 1106053) (lf 107214598799414) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 1135043457217134638) (lf 1400995) (lf 1400995)) (node (lf 16175079569) (lf 860288695306485802) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 945857082320945188) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885902347) (lf 927851487487967304) (lf 2885902347) (lf 2885902347)) (node (lf 16107552912) (lf 8265105225299742343240) (lf 16107552912) (lf 16107552912)) (node (lf 67626072694811) (lf 108858027245638) (lf 67626072694811) (lf 67626072694811)) (node (lf 8657969249) (lf 1044936275868319800) (lf 8657969249) (lf 8657969249))) (node (node (lf 1204243) (lf 1135020365459341328) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 1004418174752014344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 909801896485879816) (lf 6778560549) (lf 6778560549)) (lf 3326259)) (node (node (lf 88520954912905) (lf 1135043455740739608) (lf 88520954912905) (lf 88520954912905)) (node (lf 58829979639883) (lf 945837291984273428) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 8560054939110678544396) (lf 16040911023) (lf 16040911023)) (lf 3342691))) (node (node (node (lf 2483101701) (lf 963877534318641198) (lf 2483101701) (lf 2483101701)) (node (lf 1908903) (lf 138551888347208) (lf 1908903) (lf 1908903)) (node (lf 14430134419) (lf 1004410480989077554) (lf 14430134419) (lf 14430134419)) (node (lf 16712114361) (lf 1098989367538040868) (lf 16712114361) (lf 16712114361))) (node (node (lf 5167521805) (lf 138552291123278) (lf 5167521805) (lf 5167521805)) (node (lf 8929061901273685835922) (lf 8855446073854818779212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 111063493083210) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 1044943972181180486) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 8264925054926368129048) (lf 14161240211) (lf 14161240211)) (node (lf 11953832472922519257092) (lf 76972189581324) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 7305739390291907379208) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 14698373275) (lf 900819991501799478) (lf 14698373275) (lf 14698373275)) (node (lf 51132458688581) (lf 122606955348004) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105585) (lf 7748542315054057996300) (lf 2105585) (lf 2105585)) (lf 3309941))) (node (node (node (lf 1006706695) (lf 136351522775160) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578863022218) (lf 1117024661063794800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 1044940129259290680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 1044926380263669798) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154255887) (lf 8264825971336519286800) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968597014) (lf 8855446079352376918102) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 843877) (lf 12818677852) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 99516071190661) (lf 1135007171856482328) (lf 99516071190661) (lf 99516071190661)) (node (lf 127007486189767) (lf 945832893937762316) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 909801898767892488) (lf 15638241481) (lf 15638241481)) (lf 3457359)) (node (node (lf 1319063) (lf 138552156586060) (lf 1319063) (lf 1319063)) (node (lf 13758931085) (lf 122609640030244) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056519836713138) (lf 882786895388770324) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 109964250529864) (lf 13745036271623) (lf 13745036271623)) (node (lf 1360147563759878158) (lf 1080973874214862920) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16711868569) (lf 122608700588100) (lf 16711868569) (lf 16711868569)) (node (lf 2105567) (lf 7748515317645549535288) (lf 2105567) (lf 2105567))) (node (node (lf 18143082815497) (lf 1080962876280012816) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107974297) (lf 1004393985495842824) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 6272523563778688778248) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 14429642899) (lf 9150503878454858579992) (lf 14429642899) (lf 14429642899)) (node (lf 1646791) (lf 1004396185324437524) (lf 1646791) (lf 1646791)) (node (lf 7584194661) (lf 828739301008506892) (lf 7584194661) (lf 7584194661)) (lf 3244381)) (node (node (lf 6509830169) (lf 9150404811357684154414) (lf 6509830169) (lf 6509830169)) (node (lf 13893214353) (lf 1004403883113906214) (lf 13893214353) (lf 13893214353)) (node (lf 16980549813) (lf 882796790993436708) (lf 16980549813) (lf 16980549813)) (lf 878301993096364056)))) (node (node (node (node (lf 1597573) (lf 117660831678550) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 963870387895713846) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069697327248) (lf 1004411579963850794) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 70926621122665) (lf 891820483057057828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403029131) (lf 1080973874818842696) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 1135030264822235208) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410684874907) (lf 108864469827654) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 7748524331441874059332) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570207763) (lf 98966516727832) (lf 5570207763) (lf 5570207763)) (node (lf 175930450837536) (lf 1044940126038065160) (lf 175930450837536) (lf 175930450837536)) (node (lf 134155989721284) (lf 74774038741000) (lf 134155989721284) (lf 134155989721284)) (lf 3350935)) (node (node (lf 10805780617) (lf 1008901984512376878) (lf 10805780617) (lf 10805780617)) (node (lf 99740291233316286277107722) (lf 122605479362580) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856946281) (lf 7453313345080875483148) (lf 62129856946281) (lf 62129856946281)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 138551552753710) (lf 4630618117) (lf 4630618117)) (node (lf 1515657) (lf 138552156782668) (lf 1515657) (lf 1515657)) (node (lf 1728661) (lf 105015306584114) (lf 1728661) (lf 1728661)) (node (lf 9445854497302812360888) (lf 127550328897572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321394720901) (lf 1117010368419266646) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025301) (lf 1135043459230400588) (lf 134702591025301) (lf 134702591025301)) (node (lf 778319) (lf 1099000918181838922) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 1044946171204436042) (lf 3211529) (lf 3211529))) (node (node (lf 1243006692703223812) (lf 900818891721736216) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13758963909) (lf 860280996711710732) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755017) (lf 7305793433487435923464) (lf 66527500755017) (lf 66527500755017)) (lf 3260743)) (node (node (lf 720662262378037388) (lf 112162669559884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 51132458688525) (lf 122607894986788) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896947) (lf 9002920912068589207564) (lf 7986896947) (lf 7986896947)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 102266796531766) (lf 4765048839) (lf 4765048839)) (node (lf 7315218469) (lf 7896107283534492270646) (lf 7315218469) (lf 7315218469)) (node (lf 16577650887) (lf 122607895412792) (lf 16577650887) (lf 16577650887)) (node (lf 17181942010) (lf 8560172049193664806954) (lf 17181942010) (lf 17181942010))) (node (node (lf 5301985295) (lf 98966516662288) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 1135043460572577888) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 134148203995228) (lf 942187) (lf 942187)) (lf 3293461)) (node (node (lf 12147990677) (lf 1116994972370796568) (lf 12147990677) (lf 12147990677)) (node (lf 7896134315035445444742) (lf 105012756578316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 74774039199752) (lf 7315742795) (lf 7315742795)) (lf 3195219)) (node (node (lf 1269911) (lf 138552827674710) (lf 1269911) (lf 1269911)) (node (lf 43435743043599) (lf 127556167467044) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039932162148) (lf 81371108507668) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 107214464483344))) (node (node (node (lf 40133852274697) (lf 117660227756118) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452175) (lf 138552291049550) (lf 11745452175) (lf 11745452175)) (node (lf 2040009) (lf 107759388057668) (lf 2040009) (lf 2040009)) (node (lf 2056415) (lf 9002893914660080746552) (lf 2056415) (lf 2056415))) (node (node (lf 1224996691971784712) (lf 1135007171319611408) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416622745) (lf 1004400582565707784) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 630578720796672008) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 7896026202252887867526) (lf 1135020365996212248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490512009) (lf 860288693830090772) (lf 13490512009) (lf 13490512009)) (node (lf 7584211051) (lf 945832893064970252) (lf 7584211051) (lf 7584211051)) (lf 3318163)) (node (node (lf 10805813401) (lf 8265042160611307880494) (lf 10805813401) (lf 10805813401)) (node (lf 16175079631) (lf 1004413778718703654) (lf 16175079631) (lf 16175079631)) (node (lf 8121147507) (lf 91266713174052) (lf 8121147507) (lf 8121147507)) (lf 918823944382414872))))) (node (node (node (node (node (lf 286725) (lf 963877532842246168) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 8265060175009817395246) (lf 15100813457) (lf 15100813457)) (node (lf 13758963857) (lf 1044926379995160614) (lf 13758963857) (lf 13758963857)) (node (lf 16712130791) (lf 945849385739436068) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268778631) (lf 131953878917232) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971431) (lf 8265060189303468556360) (lf 131403384971431) (lf 131403384971431)) (node (lf 1117015867253129368) (lf 909835989198389318) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1958111) (lf 9002902921859335503928) (lf 1958111) (lf 1958111))) (node (node (lf 88520417976457) (lf 8265042144118633463824) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260109995) (lf 1004410478170505224) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 7231790284410349322248) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 10330320810210796666888) (lf 8265123213309972791320) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 13490495625) (lf 891817739512496148) (lf 13490495625) (lf 13490495625)) (node (lf 7449731119) (lf 6272640659568023879692) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 1204363) (lf 16913031324) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 109963646500936) (lf 11745419399) (lf 11745419399)) (node (lf 50033618214931) (lf 105014769844266) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259417144) (lf 1098986069003108388) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476885643) (lf 963882483530252364) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 8855365009061525962828) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 945866985240674378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1157563659344281824) (lf 909834884116725828) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10134659219) (lf 1008892088639291416) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 1098983321566609416) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 9002758780282980319240) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 1270064574753816586) (lf 112162266906700) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 129207314800843) (lf 122605479493652) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 7305793435686459179020) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 112163273736268) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 1117010367412633686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2007189) (lf 1004410481391730744) (lf 2007189) (lf 2007189)) (node (lf 16980599003) (lf 134148204101668) (lf 16980599003) (lf 16980599003))) (node (node (lf 918813498284261508) (lf 138554572824688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134152566751380) (lf 1135026966689955918) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 115461539594322) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 115455969427538) (lf 3178765) (lf 3178765))) (node (node (lf 86321931657363) (lf 138550545940504) (lf 86321931657363) (lf 86321931657363)) (node (lf 47834057990151) (lf 882782499154460684) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040712) (lf 9002893888271801679880) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244363)) (node (node (lf 270351) (lf 1117002669220626504) (lf 270351) (lf 270351)) (node (lf 59929625468941) (lf 108858027065380) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 76973062455308) (lf 16846332147) (lf 16846332147)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 963877534855512118) (lf 11208351879) (lf 11208351879)) (node (lf 892965) (lf 9150512902146787754038) (lf 892965) (lf 892965)) (node (lf 1761481) (lf 1004411581708681284) (lf 1761481) (lf 1761481)) (node (lf 1056863) (lf 945849387484594218) (lf 1056863) (lf 1056863))) (node (node (lf 13892706443) (lf 138548935262224) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1004379691844468744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1099005865245966440) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 3691175955) (lf 8265042148516679974936) (lf 3691175955) (lf 3691175955)) (node (lf 57729259987013) (lf 1099000914021089292) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 7231790286609372577804) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 1564823) (lf 138554572505200) (lf 1564823) (lf 1564823)) (node (lf 13893197967) (lf 14966161444) (lf 13893197967) (lf 13893197967)) (node (lf 16443662517) (lf 828743702544842772) (lf 16443662517) (lf 16443662517)) (lf 927848735286345744)))) (node (node (node (node (lf 155659) (lf 1116999920173121560) (lf 155659) (lf 155659)) (node (lf 352291) (lf 8265069182209072152622) (lf 352291) (lf 352291)) (node (lf 16175079625) (lf 122606687453222) (lf 16175079625) (lf 16175079625)) (node (lf 16577880247) (lf 882803388063301668) (lf 16577880247) (lf 16577880247))) (node (node (lf 7379382255801213173892) (lf 16913031354) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1974447) (lf 8043708267617806041160) (lf 1974447) (lf 1974447)) (node (lf 67626206978123) (lf 945864779774967878) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034801) (lf 945857084065988664) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805715081) (lf 8265060158517142978576) (lf 10805715081) (lf 10805715081)) (node (lf 1126004372998078634) (lf 1004413776705437704) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693605) (lf 828737101985251336) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 10268893333) (lf 1135030261601009688) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 909808494965243924) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 7231889365801174908940) (lf 16040943823) (lf 16040943823)) (lf 3228003))) (node (node (node (lf 1089541) (lf 107214867382318) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 918844287226576968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512451469747699730) (lf 1098971775352168490) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130745) (lf 111056849027108) (lf 16712130745) (lf 16712130745))) (node (node (lf 1155085) (lf 963883583041880142) (lf 1155085) (lf 1155085)) (node (lf 8929061901273753084066) (lf 9150548943038434689100) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 191321466445914) (lf 111057050501194) (lf 191321466445914) (lf 191321466445914)) (node (lf 3227907) (lf 909835982554611782) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 810743600639229976) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 666609717040283660) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 8560054936911655288840) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 14698127515) (lf 131953476206704) (lf 14698127515) (lf 14698127515)) (node (lf 8634058123378647646346) (lf 91265840758820) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17248952553) (lf 882782500026875916) (lf 17248952553) (lf 17248952553)) (lf 3178869))) (node (node (node (lf 13221666949) (lf 123158390014048) (lf 13221666949) (lf 13221666949)) (node (lf 837765199679471754) (lf 1080987067951743072) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 65426781003847) (lf 945860937456959544) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 891803992932794406) (lf 16846250203) (lf 16846250203))) (node (node (lf 1171471) (lf 7379382255796850196496) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 8265123247394833252438) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337444088922144) (lf 1099000918718709842) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375377) (lf 134148204101724) (lf 3375377) (lf 3375377))) (node (node (lf 86321931657349) (lf 7600878297068635340824) (lf 86321931657349) (lf 86321931657349)) (node (lf 98531217821732469624815622) (lf 909832137485139980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 9002902895471056437256) (lf 16712016103) (lf 16712016103)) (lf 3391821)) (node (node (lf 778263) (lf 1008918477186793548) (lf 778263) (lf 778263)) (node (lf 13758980293) (lf 122609103093796) (lf 13758980293) (lf 13758980293)) (node (lf 16846315731) (lf 1098955282677858316) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 1116999922186387510) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 945863680263340100) (lf 16711950551) (lf 16711950551)) (node (lf 2105595) (lf 1044932977333436466) (lf 2105595) (lf 2105595))) (node (node (lf 7600842263877932630150) (lf 900818891184865296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 105012487553032) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 134155384815724) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 10268893319) (lf 7896125281440327368728) (lf 10268893319) (lf 10268893319)) (node (lf 13490512069) (lf 747678908379611156) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 747674506507878412) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 1318945) (lf 1008905284255219758) (lf 1318945) (lf 1318945)) (node (lf 13893214409) (lf 860280998456541222) (lf 13893214409) (lf 13893214409)) (node (lf 136905641205941) (lf 1044916484659019796) (lf 136905641205941) (lf 136905641205941)) (lf 138551552507920)))) (node (node (node (node (lf 1138821) (lf 12483584156) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 102266796671030) (lf 1466531) (lf 1466531)) (node (lf 1080987069697327304) (lf 882810541734133802) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9150697582724241866934) (lf 1044936275599491108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033385995) (lf 963880284506996808) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 1135024767264014408) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 122608834805830) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056881) (lf 9003056044246666379320) (lf 1056881) (lf 1056881))) (node (node (lf 1543675923) (lf 1135030261064138768) (lf 1543675923) (lf 1543675923)) (node (lf 1564859) (lf 105012488011784) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 945830694041714696) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 10805780629) (lf 98967724720174) (lf 10805780629) (lf 10805780629)) (node (lf 99740291233317385855918146) (lf 1004418175557320724) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 765688909715030028) (lf 16040714415) (lf 16040714415)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 1008913530592428078) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 1008918478797406284) (lf 12416508041) (lf 12416508041)) (node (lf 8929206034056095482002) (lf 891817741525762098) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 115454895603748) (lf 17249018089) (lf 17249018089))) (node (node (lf 9887797105876965343236) (lf 981902379597906006) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740181) (lf 9150593979034708475980) (lf 101716973740181) (lf 101716973740181)) (node (lf 794719) (lf 111057922941002) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 1044943972449714246) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 9150368770466037219352) (lf 14161436819) (lf 14161436819)) (node (lf 97926681079912863791333380) (lf 122604942032908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 828737104401334280) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 86322065875085) (lf 918834390011314230) (lf 86322065875085) (lf 86322065875085)) (node (lf 59928551710789) (lf 105015306240036) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 909804096717406220) (lf 1990771) (lf 1990771)) (lf 3342709))) (node (node (node (lf 2617319431) (lf 136351522422851) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 138554572701808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248573974) (lf 1044936275599810616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946164) (lf 7231952432688632627242) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5301739535) (lf 9150269686876188377104) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 1135043459901489238) (lf 101717107957927) (lf 101717107957927)) (node (lf 827427) (lf 7248535644) (lf 827427) (lf 827427)) (lf 3522833)) (node (node (lf 10268876933) (lf 900822190256619544) (lf 10268876933) (lf 10268876933)) (node (lf 127008023109831) (lf 1004418175020449804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081641) (lf 8560235080896750436360) (lf 16712081641) (lf 16712081641)) (lf 3490127)) (node (node (lf 1319055) (lf 963883580424634446) (lf 1319055) (lf 1319055)) (node (lf 112713499443340) (lf 12818546724) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 909808493555646484) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 40133315338247) (lf 112162669617228) (lf 40133315338247) (lf 40133315338247)) (node (lf 1360147563759845390) (lf 1117002671233892424) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1843401) (lf 1044942878508122180) (lf 1843401) (lf 1843401)) (node (lf 2105535) (lf 882806688208945208) (lf 2105535) (lf 2105535))) (node (node (lf 10035172900632860393480) (lf 1116991673299042320) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136901614297269) (lf 860280996443275272) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 6789032397843495747592) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 12282159239) (lf 1135019266484568088) (lf 12282159239) (lf 12282159239)) (node (lf 15638012103) (lf 860285395295158292) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 882782497342259212) (lf 7584194637) (lf 7584194637)) (lf 3277149)) (node (node (lf 270353) (lf 1135007173332877358) (lf 270353) (lf 270353)) (node (lf 15101190345) (lf 882796792805621798) (lf 15101190345) (lf 15101190345)) (node (lf 16443547829) (lf 891803990382395428) (lf 16443547829) (lf 16443547829)) (lf 102265521373208)))) (node (node (node (node (lf 1138823) (lf 123158389817440) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 1008906384169500726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1080987069697294480) (lf 909832139498405930) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 66528306077753) (lf 909834881834975268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476770955) (lf 138551887462435) (lf 11476770955) (lf 11476770955)) (node (lf 100617462112403) (lf 1135039060915388488) (lf 100617462112403) (lf 100617462112403)) (node (lf 1126021967331868874) (lf 108858899685446) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249050849) (lf 891820484533469252) (lf 17249050849) (lf 17249050849))) (node (node (lf 5570224147) (lf 819740904289386520) (lf 5570224147) (lf 5570224147)) (node (lf 1597507) (lf 1044909887320743944) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1098953083654012936) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 12416458905) (lf 138550143320110) (lf 12416458905) (lf 12416458905)) (node (lf 99740291233317385788735498) (lf 1044940126843371540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 7748461250260765179916) (lf 70926084186217) (lf 70926084186217)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 107214598996022) (lf 2483200005) (lf 2483200005)) (node (lf 1908921) (lf 1008919578309034062) (lf 1908921) (lf 1908921)) (node (lf 14161584277) (lf 105015306715186) (lf 14161584277) (lf 14161584277)) (node (lf 8255332443) (lf 7248511012) (lf 8255332443) (lf 8255332443))) (node (node (lf 112710479126669) (lf 138552827994198) (lf 112710479126669) (lf 112710479126669)) (node (lf 101167217918100) (lf 8043744299713359953998) (lf 101167217918100) (lf 101167217918100)) (node (lf 1843423) (lf 115461539463250) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 111057922916426) (lf 3227913) (lf 3227913))) (node (node (lf 151734215417874) (lf 918833290231250968) (lf 151734215417874) (lf 151734215417874)) (node (lf 15369609413) (lf 860285394758287372) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 7453367386077380771848) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)) (node (node (lf 87971467575444) (lf 16912957596) (lf 87971467575444) (lf 87971467575444)) (node (lf 59928551710733) (lf 107764957872164) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332435) (lf 945832893736435724) (lf 8255332435) (lf 8255332435)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 107214867447862) (lf 9597689991) (lf 9597689991)) (node (lf 352269) (lf 9150485880549023481910) (lf 352269) (lf 352269)) (node (lf 14430036119) (lf 1098983324787834936) (lf 14430036119) (lf 14430036119)) (node (lf 16980590836) (lf 882798992701292586) (lf 16980590836) (lf 16980590836))) (node (node (lf 9731956875) (lf 900805697045331984) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 1135043461646319728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876579) (lf 134155384815708) (lf 876579) (lf 876579)) (lf 3326229)) (node (node (lf 6641530511650192507012) (lf 138550948593688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8486430125394151096454) (lf 76973062479884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 1044909887589253128) (lf 7315742763) (lf 7315742763)) (lf 3227987)) (node (node (lf 1269903) (lf 1008926173768187994) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 127550328922148) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 204517015437412) (lf 1098959680723779604) (lf 204517015437412) (lf 204517015437412)) (lf 878301992559493136))) (node (node (node (lf 9739988966106397196292) (lf 117660831924310) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 138553499009120) (lf 16040452267) (lf 16040452267)) (node (lf 1646745) (lf 122608700719172) (lf 1646745) (lf 1646745)) (node (lf 2056383) (lf 7748524324844804292664) (lf 2056383) (lf 2056383))) (node (node (lf 1224996691971768328) (lf 900822189719748624) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16711622837) (lf 860288693024784392) (lf 16711622837) (lf 16711622837)) (node (lf 8929278100447367282850) (lf 8559919828922833928200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 1253401) (lf 8043744270026546003992) (lf 1253401) (lf 1253401)) (node (lf 1646789) (lf 1004403881905946644) (lf 1646789) (lf 1646789)) (node (lf 7584211047) (lf 76971988254732) (lf 7584211047) (lf 7584211047)) (lf 3375457)) (node (node (lf 10805813393) (lf 9150485876150976970798) (lf 10805813393) (lf 10805813393)) (node (lf 15101190289) (lf 945847187588923430) (lf 15101190289) (lf 15101190289)) (node (lf 8121147479) (lf 828755793682972708) (lf 8121147479) (lf 8121147479)) (lf 918841536568459288))))))
set_option maxRecDepth 524288 in
private def p26895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcbc21b436186560d82231c4c308c50b7e18c82de85c70c6417142b5842e0ad2157c217055d0ace10b82b284af085412b435f86560d7a1adc32b06b50d76195835c875b0cb41d643af865a0eba253c4c1094d128e26084a28943130425044a58982129276fc32d1dbd0d8e19583629ecb08547b24efd809a3bf22fcc5170bf13e6e3c186e38f7e1b8a7ccc04106713e5e7af83389f2b13bc2fc476b8f121daa38cc7bf0e313e4e2ee83391f231b743da4f8f84fa028c1294f8d8a6a14b431e436380de14dc1b14f8b81d20394016433986420ce27c4c4b70d32132a7c3c20303453e16324830e899f12dc26745898b16162427f4f83863205c416f4f818f061ef63df87bc9eff19c433c86569efb0c8402081411ebe0ce27bdc32d0ade13fa7bcc04b0e050c4618b83109eef074c0ee81a29eeb076c0f481a29ee73dc40fe81dd037d14c629a85310d150a6610882989ee307f40d14f6f8c920c4279ac69d1e693db63ce86c38efa1b0a789c32b06f614ac1af470d9e261c327b5c0d504ed0c4e18b83129ed30c5c32483129ecf06b40e04f658ade02ac12a4dbb8a0e15226d4c5950b2213fa511ca231b5236ac1db8dc69b53288c6d483b51b5d36de1b68507067136a61dd8a239b7636dc1e08da8927724ec17582f1144524ee4a282ed12753aae1de83b91d551cd601e833b8a1a0cea36ec77d0e6916c63be86dc8b5716c42d5868a9ec70c841e18ef71ec33cbc7afc7370dbf1c7436f4f5d87820f0c6804f5b89da13bc32a4f5989ca139c32a4f578b06035413a44cd896e1a542664f55865613142618362814b0a2c05280ed07591c463e387109ea704dc21b4f518d7a1cba7a7c037066d0aae016816f05560b8a7a6c0a107553d2e0d781ab07553d262618eed005a06a40f64f478f9e1c32066c6450c8613fa064c0c9002e03327a2c0a107593d0e323865c9e83160c2d24f3f81420eba79ec7270f0f1e243c34f3b83f60c7279cc04b000600b279bc3170ca23cd62c4868a9e67130418b86530d153cc60278340838b17a432d41c38386074c0e24f2f8236050a796c50904313cae292805d069d3ca604087c98df21af63e486bc9e4f04340634f258e5a0ce2791c6490d153c7e34e86569e3b1ce4396433386420cca785c0451e153c5e190833a9e1f0ecc7854f0d818606dc0dc81ec9e17042c0634f038e621e863dc87a08d671acc3d985de9e03027478047438e861f1c3964f01803e005c04d810b011e3be60ca818d03d93bde288804106753bce08e81429dcb0c9c2dc811d0861389e0a18e0f8df61b6e3d186da9c0b01341a049898c4e1d1637387890f851cee0b1860105aa189c38b87cf0f751c1e32384a28e07027c06147018c5a18dc34546b7865a15bc05583ac8d5b141435e86c30d5a1adc3d8879d0bba136c2a4466186520f541bf83408253027c13d8252800704a409381ec800303c403c80010006198401a83d5006600bc06680c7013a02845f38ddd1c66112421f8153000e38fc71d84a109162622330c037006a389203dcf0d0e01000e01a80311b05000606a807b01ae03c40678ef90002000c33083d5006a00cc01780c7013e1aae1308dd08cc3000422280028cbf13142cb83ec86ef0984704400984c23812001c037006a00cc017800900062f0c5df8dd51e3a0ecc1e88ef30aba0e6c3a286ad0e061cec7878f0b1bea3874109832b00de14dc7728f01036e06e405d87068003000401a802f07aa031c04f8efd043f098470540078cbe19bc3304001806e00d47118f1f1dee3c741d98035006e0f447798f030e8a1ab438187430d561ebc71185b30066375400380011e2e088410f8e1d09aa136c28f82cb06ee156411f86191c220b347078f210bb6389a790c21705763b8a77bc035006e388c77b8f1f846a37d277bc037006a13ac27484e51e3a0ecc1e88ef31e061d143568703006637545df8bc3005e001c0008f17043e38741658f1f048a027c12a8ef7035a06e40f6816d024e01b4776817c9e3f00dc01a8f1a9e3b00dc01a802f018e027c78dc2611c013c0e00480031e053c660b882f503451c1e77681ec8d731ae43834f178012001c000852504420d3478ac7050e7f1df439f4f138f9e1e92788c7c70e851ce635587389e1f001c000852304413c363e387968e131f1c3844f0184c23c023b0c6b30ec13c2e00480011e1314841a64f078a921e6635687989dfb146477e4f058d5a1cea77cc037006a00c40198ef89e0715741cd4ef7806e00d40178ef71e030334061809f07aa380277bc037006a00c4019802f001200140018ef71ac635dc6c0832907020d0421f844907660f3c6be8d7f1b0a35ec6c185b9091615741cd84310e8e1ee43af4eff8f921c0a77ec32907020f541a0474b8d6e1d2a77dc68f0c453be66b184451aed3bde6bb85191b013bd63e387009de70f5470f4ef181fe3bbe3c286d38f521b4a776c17502f200b20b7c17702e600b20b6c16f02da00b2775c647035e128a774c0d501f93b9e15b812b05613b961b083ef06c53b8e09585c905613b860ea81dd03813b7e0d581af075d3b7633a867306560cb41f64edb9db63a2c1e28e729db70efc1dc8e7a9db3141476bc61f0bb13b5633b866f035a0c42769c06700d607b219ac321066933c67698cf1006200d46b14cf19da6341401d8cf09da700cc01c803f19e5) (q (ReplayFast.packedGroup 6 0x6b47b482450d3a1a642008a4113e2161c06e82750e1e1294792485986a6043442c8207202123de05e8f4890b329440fd885914762954528869506a626c40ff810d11ee132c3c287a70aee3fb42d14945835206ac01648f789523c2242cc353136207fc05f8ffa90af058c0c546ef8da61bba42ac7a50b450d4e803835287973f9407e4353936223dc52883530b6a0f2c51d80b5094a3fe40fc80d501f61b3c3698f470f0a132c332827514b209145158853835a3da2252c4a914b23d0c52543cb86a63fe447b835307e6290452881f90796116634c842583f2133a1e5c0d70efe1e147a386d31ffe097c07d435391ee29440fc89b114aa1a5414a8855147610742108577098a165c076885906a612a452c8a4b035e3bac32384230866129452380a1018e012c0df81fd128a059426787830f0a1da43d384550cd6168a1a9c36507b215dc05a869503f2215c4298f9d1d561e0c3c087850ed21d3c36987a707960f3407d85a30b420e3c01b8507039a0344335857d0afe0fb41a18353148e116419c872d1e221bd4212839e90b30a540768597098a28ec52a89b110b212a40e18a5914963bac220800690b315dc47b80b50d2a07e47ce87830f021e143b4874f0da61e9c1e580fb0b460e3c0e6866b07da0d0c1a98457148d2156528829514aa1a5447b81f91362296480580af10aa07f44a28fdf14660fbc52080d71fba03ea42ac007136202ec06080af063623dc0fc84cf03f2216442a87850da603ec06780d7148228ac26281ad1ede06fc0f6816f1dc5402e5288a550d2a0a5452c88f703f226c480881fd1f623cec49d8a2b044a402a808cffb1361403e0d4814d037d40363a18338a01719241748ee11ece07f449d82e50ce219727fec58301aa1dfc3c28f470da61e9c7ab8ffd01f5402633886790cb9401e5158a59200b1a7c7fb460d8c1a1a2a801c3912003161c1ef45cd8b9a1a2a7ffc58704e93ff613185a29ff73d9c5154f099e1207027fcc28f13e13fde324865c9feb3d3c07d4ff381aa03ea7f8c6471f71053e0a7814700593fbe3b484569fdb160c14689f09fd701f407e4fa39f46168a7f4c1f900fa3f9e2678f9b03153f9637186d09fc708647f0c6ff0e6d3f7e03e80ff1fbb3bbc2674fdb9e8e1b3a7ecc1e503453f5e0b782e49fab03741f04fd38ca6129a7e8c3451f9f180c0b584569f9b05c41714fcb81ae0f841b585a49f93012c0624fc781ae03da7e2c1b509493f0e2f286569f830a9c16f4fbf82e20b927dec25306293eee00f83609f7306bc2524fb78a6e0d827dacf4704e9169e0da8653094916862d386650b413ece36a87269f631c9c7d7c787099d3eb636980fc9f571a542c08fa30b493ea63d385a49f4f16041a283e09f4b1ca43d64fa39ec6133a7d0c6e70e4d3e7e2658f638f0e1eaa7a7c7510d9d3cd62c382769e5b1d843994f258f0e132a786c6dd0de13c260d78a4a9de31ad43bf4eab83f202d477884ca9b6f017c03081ec8faf004c37847d583a21e4a36bc0fb0b461b5c3d647d381ae03f23e8c5111e491f3e0258f0c85570c6415540a5865a029239dc2ef0e751f3628585de8f97144c2ef47c7877e3aaa39ac3c50e691efe01b8db68f73191479a433b86420cea3d9c3211e9d1ea60208f628f130c8c784477d84163cb23abc0411e5d071634d81c4825308540944247841e091a1cfc325073d1cae0fb8ee886930c8c1a4434f86460d3a111c20d04450886106822087370c941cd42198416086214dc21105350cde1908336885f0c9c217434b86460d2a1a6c32306990d46191835088570c9c215442d864e10b224cc4b909310f7e25e83de8ddb1cac37647298e561ca2374c72b0dd11b5e39586d683a31e240e8471d8f121d5a36ac7890da91b9e3c486e68dff1c7437f46cd8e3a1b32362c71d0d891c5638e871480271df400947798efa1de2365c77d0d951d8e3be87628f4f1ea43d347558f521d523b4c7bf0ed11dc63e587708e9f1f2c3a7470b8f961c2a3c7c7cf0f1d1ad63e786b48edf1f3c3b747678f9e1d9a3a8c7cf0ea11c5e3e787168f471e8c3d947778f461dda0d3c7b9034d1dd63dc87748e8f1ee43a346c98f721b2237ac7c70de91aa63e386a88eb71f1c3ad466d8fa619b23cac7d70cd91e4e3ea866c8f231f44336478f8f9a19b2270c79109c11e363c784e08deb1e3427046f38f2a1382378c79309c1074637981d08ddf1bc40e846ed8dea0742375c6ef03a11ad637681d0834f1bac0d340138d6a004a358c6b100251abe35780128d531aa400944978972125a229c4bb08a5115625d845488b312ec22c44578976115a1f0c4bd07c10e661928398873b0c941ce4397864a0e5a218c3270861132e25b84ca9f1f08547c74f8983f63e227c2c3171f091c1e26087069ef708547bd4f6f862e3dba7cec1f909993cee34c8f3a9e970cb47a54f4d865a3d327a9c5d31ea53cfe1968f3e9def0c8477b4f45865a3d12795c3231e553cc61948f309c0b0ca47024661809a1982145c31b05150fb626283ec849f08541274253842a094a128c21504a10d061948340893f130424f43b1865a0ec21d5c32d07550ea619683a89dcf085c7734ee3842e3b8a170c31905c10b9618c82e485cf0c641734315862e0c52187c317061d0c3618b830c845f084c1174255842a0952156c21705590ac610b82b0886f) (ReplayFast.packedGroup 6 0x1704379508f871e423a849d07d06320c6c28f8521045e018c584508f8cfe0c5c34483190636423c2768571045e007c127509184662c22847c31706360974128823315ed324e0f58c8784662bba0f5d07d03d6318c5e28c9d0b3b010c1b6859d190e0edc19b8c1f8e6e170637f877c8b3b41f47d78c9283d707ac5df8ae117c616f42ce8bca8b7b00dc290836b00b20c8c10883b70aba0cdc39687370e5e1ce437a86c5183d167601b8ae10a420dac02c832304223ebc5d9855f20961e7437885470a92170c2e085bd0d1e16743c9876b211a0cdc39687370e721b141a79033010542361e08bd6a09700dc1b586dd067127c601b836b0dfa1b743d983c5076e27c20f5c52106d6016483e868903d600d436b8c7b0efa097437e86f9182e1b0c3cc8faf0102151c1f680f10b36107423b841a8daf412c1b586d70f65412e01a852106d6016418d87370e5e1b143cc80810a8e03c42cd82948daf00d4290836b00b20c8c3df872d0e6e1cbc39c86c50f321e2404180810a8e15240f880d7016a1a3c2bb85810dad27c6290836b00b21bdc37e86f90e721b0c3cc8789010602042a381f101ae16744f84faf862e0c6c62fc56f0156095a60fc7990f120d3c2e185c10b7a020c2a385490b0240cc3478a658ed61e4a531c5210646307a009cb3920fa004c28085190a360c6c18c84e3045e018c18b84e5003e095c2738021056a298c0298c5f14ca2f1464e8c9384ba306a62fcbdd18ab3384539c25d1849299618b831b04ae29cc5d98c2d184e00d4532877d20961f32539c5210646083c62a8be917c629945394c5586d600d462a825d19d531561078521064629943be86f7183f1ce437a87890aca157c1ec83ad196929ce2af86f50f5e1f32532c5bb0b7210e461d4a6396422bbc4e6c25d15ed0e1611a8b3880272ce418c831b002614b41c2822f005f00541a0401380260dfc7988341005e012421c8b1d15d22bbc588877d12eb0474713496f92ea0bac532401386fe004a38dc4ed0759013e7d7871a802725bc039804f167241f418b868903d60c6418d8f311c0a0d0400a8017003200bc21c9081045e13b4277852d04ae0ebc15a801307da307c4e68a6314e527360ec81e1037a324c646848b1399298e1a2836b1546330c2458cd092df013c0ec81e112de11fc7988e0508d606f44e5496f809e2ce483e81e706321a1421c84450886118c531896f05d608d41188c55189e2df46248c5f06d6148408e80590b724232027cb39009e0dfc1a0508d869e10bc845c7610e79422601a877ca107144c10c48cd85da2332707c24f18252dce1288c1296b7046c707404fa0fa0c5c18c831b002a005c00c802f009e0124026822f09da13bc28f852d04ae0ad45ad8b731836096c5e24b73862e0c6c12b908316d2096c5b95083862e0c6c12b908315de096c57b5083862e0c6c12b9081075e307c1de809317ae420c1b58cd0a107082c02c8323062e0c6415a90830e721aa41a7811d0236113421b8c3aa10f144c6734b5b862e0c6c12b8b5b16962b8c599801306d601641d6877d07b21bdc39c8788a10b1d8c37e50838d7602d40404c1f983e096c5e5401396b62cb45a58b3f169e2b8c5998b3d0646084408d805901321df400986fca10319fc0f0907f8872128a83ec319063641ee29b806f045d41e601f81851c1d41de276801f045d41d60479073803e0312838c6ff043141be1f186b6869314841a4506d88b641ae0328360a0d3042c04750678222023a832c317063204de09b85d30569418e0248340981716cc14a4bef862e0c6c8304bad8b920aba59ccbad062e0c6c605825d04d22fbc59c9061813e093a707c1411c1e1df282fc36b0a4201641a7505d807e416e0a08e0f04314166221863ca0af0d9c2908dbaa05f010c81750558a560d82829c5c3024a10ba828ca1905d624f2826d04d0431413e3d185dca09b1774825c7a30df5412677784248b9b17442e650478bfe1882800c0dd2001411605f81ff0381410e01a851301061f263e48218a083015c01b80831ea20cd281fc1650d2240f60fa903b83121b8c3c184cea07306d432984a29f673ecc18e50378c260b9a4d8c1f9136140d619e844aa06705942ff8454a0630a5c2eb82c6a05f145419c502d82de00b414f82e29e73027c10a8f38a0430bbc810502b85de058c16ac60105a940a60bd8462a04f17fc311502182c64082812ca230f8e3a8c1e28ebe826304d409881eca04712a44f050218d223f9e0fa8fe6a03f0c5c0d681eca03b06b4189485780fa215a80dc225051540662ac82429497292c19b5017835a3dba80ac1f71eae1a5c809cf4720231c7c18e48558f1e2152252ceef01f5055e34a81f90949052e0a5815700591bbe37780faa01701140614ef19de2133a803c05704453fee03e818a9ff3062c373871a9fdf011c04747558eaa1e127f6c12b05593f1621b844a9e9f07c42524f49865e0cb42504f25835a06fa784c02102bd1d4e7f787528eb31bb43ac4ee39e9e03f252cc6e30dd51f5e02b85230fad295602580c294a31d1c3574a4b8a92291e3cc872e9483011c6db802c94771b8c391831c9467094c127856f1f8928ae3b4878293e33fd41ef47718ee21e024d8c0d701f521667f08338894b16041a9c0d70dad0a461a98859082a294414881fb06a6216420a8a51081a28ec4d88a591456))) (q (q (ReplayFast.packedGroup 6 0x14345f14297852e14542878c7a852f419418b8319052e15cc57f8043169e1f2c5a98b2d023a2c245b185c9164e0ad45a180190042086437e85b10dba050419c817f030a0d940478ae2961315cc5c047cba0ca2c245888cc300861f2a627c019004e031a588c04320ca08fc63682190dfa16c436e8ef706720ecc1b28ef3028a313c0bf8185162201140478c8d803e031a636c043183e318e71382189727011483a4b7d847e2df2584d0651726010c10c86fb0f46318c5848ba898c70c5c18c85c9056a009c00c80430432318c63683b3018931b60ec81e1037d318e37e8c598dba3c5a624cba307822e6260fc11518c52e062eb906508952d3e57f80430ae641940868b530f962cb25a2c4bb085d2c9e18b83190b920ae41574aff8ae641946368b8112eb00fc3e5c97504311b462dc85de8ae70a5c4e684f50ae62d142ce8afe8ae7010c2b990710f6d15ce18c89cd1e4215cc3e586d092630bb417889308f9716dc3e546d18482339a2cec3170636324a2b9c319139a16dc79085730086086437e86dd1e2e177467583c119b515ce18c83171fda010c10c86fd0dba0adc4e684e709de0ce41b286190026086c12183938b66156214bc2970026083418b83190a462cf4190804307263c844e68fed0b6e0adc3be86f70dfa1bec37c8ef50dea1b743d18799169e15cc2ce805706da088c36882208ae715cc19c459d964e16742ee4b4f96c63b5c5a1457386ce307c2b9861f169e31222b9c0130a4615cc2a24c1f99422d3e03287448ae73c5c2ee857319d50e4e59e8393165a010c1908b4f15d22e1e60f87be969f010c18b8319008a2d3c5d485c9056a009c3be86fd0dba3c3c78b4b4fa0ca2e4c2dc8b4b808a010c3be86fd0df61b743d183390bba0d941b3861f170e2df408580650342023a1c9cb3d00860c84009852320ca0c5c18c877d0dee1bf437d85b10dba1e8c62c8ef70f7e0ce41b2836707263bcc5888c8d008a042c032808f02fe06840a08c4f022a187c15a85b70bb90e4e3ad8013041a2d4c5718b4b023a16e403286f5085e10c4226839306ba0f8c5a74cb3803200848334c5980861df437e85b112ea316408a8142984f16c47794c25855e17242254b3d968a2fbc57f4b39821a0e12584c5b90f951b4637c87990dfa1b0c04080830a9203540f8816305de180407d82d30e321b42581c48b073929ce078838586360a52009ca7316722dcc009838504b609a4613438596722dcc5398b3d04ba2d72009ccb3167208cc5818c25167229cc1c2850900260ecc83e8b091e1a0cda57bcaf704ba2c82786c7370dfe2c0c539877d0709309659c8b7315fe29ca581cb39046629cc01a803b0086004c58183d515c50e161c28ce114e60e1459c825d184932ce1ea8012984b2dcc6124a73967208cc5398f0d15de00c45994a7394e63c340098cb320ed3c367d78f0d002641de1ea8bbea09714842a34faf96662f8c7d7826317653ebe5b98b3880c7018c36b4f0d870a2f74283801307662ce483e823316120cdc39787990e6e1b141188bc515de2eec82b85bd0c3e06145f4844716d1383e08e8140999b08647f0833680272ce411a80129967010c01b8aee993313d412b4c778c661562631c11d18b30c5c18c9065056a17246664c43890e16e430c85dc986f00dc19c8f510101306e3968338982f00dc39b872f0d8a1e6404182ef1b752c261b3836d16112dce18b8319063607ae1289077049d004e00981eb161b2c342848507177d2c3663b851517b907ae00981eb16712bfe12c8c1694e708cc59c49cd862e0c6409582b48e8b042c36bc04703320e2c04745c18e8a06222dec05901051676593861f15fd11062208bd083d707ac83e859d18c631dc5df852104662c0c1b5803504321be43cc85490c3e08c4621459d83d641f44e685bb14e616f45e28c9d0b3a41f464e908f0b822c342af8faf183516f653985bd17c6010c36b8b21046e316410c861f0df2298e3cc90568b7b29cc2dd8b7304662bbc570852104220c842de8bcb1f5e2ecc2af904b0de127360f58a6317ba338402182190dfa1b744e6833a94c741f45318bc5186e010c8328c8d190316e457dc2190d661bea531c36715f6298c5f18c33808627c2531d06506ce1484190831706320c6c5b98bd10b72298c11784ed09de0ad4013812b04ae2da45d98041041e157c786833894c70d9c190831706320c6c029801f0042018c15a8aef09ea1efc12b872d1766083c5314b7380860d9c4f8c859043107ae83e8317063207ac64c8cb315f62dcc0108063056a17246408ca1164e2fa4675803713e208625b9cb7315f630cc8484c8780b206140414c33862e0c6418d822f09de0ad4095811518662fa45b482b91efa2eec0c28c869867010c42c877c95f741f46198c37176e30fc0218afb0ef92dce18b831b212a2edc61f8e0f09da09745b94afb93e208cc57d4e0f862e0c6418d822f003e09747075095862e0c6418d82af055a13bc849c021045d42465df826718f532ce83e8cb318c60dac8494cb3a0fa0d9c1b6909099332f7458ec26719c107ae0f58c7714e72f746708233163a41f464c8369008629cc65983b71fc61eca649c09f04ad29ce7d78a72939b0f0466841eb83d62734649509384662c0a4e6c9cd04662c824e6d08f139a2c361198b0c939b3ebc11989cc8b83010c19090930422) (ReplayFast.packedGroup 6 0x19b60cc84bf098618648604573887a2f8425f84c318d6321463885050b7215cc30c861f188e066c243838b158a00443368bc28023122c1928b030e921d2c3b086f1002210c2562c4c3098a148c29086bf97f20d8c633466d896a15845f0861b0c3a158c33687a70aba136401d83650b72141458386bf0eba1e642d185468d7f158425a85630f261dac3c3836509160ef404984bf098213142158431001a05a409184570d7e133c2278ac48d7f03d435f80b68ae7321421e8c710b722f84282857318ea13642ec8f070f6131d62dc85051606413c3a44573887a31c45f080930cea1a0c1b28c750c7a325c633836b160e08dc5fc820d00ba32c461a857300762f0a658c047033602bc0ed81e302560adc0e0815e992f10f46388093098613141b1835b06ba2fe4277805300ca083458380310ae630d417d8ee68ae70c942b981250d6131d61b284bf0986121c0ac82908923124424787d498a7130c2628c1106c63292096c4c3098204b258dccb1216a2f8466f90bd088a31d41dc85051e2e1cbc3cc90bb18a6186423e8c9716360db42a44c97897e131464b859b0222107a64bd0bb0a89314e85a8cb117c2337c85e844518ea0ee42828f170e5e1e6425f84c32186187c629819b090e0e2c25f84c3216a32c45f08cdf217a111463a83b90a0a3c5c39787992186187c629819b090e42fc1ba8be1216a337c28290bb196231d41dc8f170e5e1e6458d80af192e01641eb84bf098a30dc2a380f10b361072861cbe118ea42fc85d85050a9143061c58486a17f12fc261836506da121c0cc8b1aa17b00f42228c74a177130c26285230a4230141b18c96a1731a547d150b5888e42d45d350b788fa107a2b9c48b0ae542d61348b6c8577172409582bb056541a60229068a13f1304262909ea1631cc43d087330eee12b40fa90b1089d42ce3de87908d7f1afc04050b18d2a15e2857c05d0a4a0d32856c3d5097e13141bf810d08311ac63b086b0a1571abc3a38b3ca1533e0431350a78dbe1d5a672c619090d2f865f0826719c942962ae83bb09160e5a359c6b30e65428e1c19062a14313d421b509f87a23d3284ec4c1098a426e055856f076142662e482b288a300e408e83270d921cd2227c451089e0f741ed87d481b7007c06140d981b2036c354509789861304838509587863c5a847c2e305ca0a8411684fea11b05740df4fff81ba3ffa845d07108953d7e1be8fe28d933d7c09e46bf8d921afa83ecfa9063941de7b185a49f533ea43924f4f8e6e1b147a785bc825b04b421b50758f461e6a5a0c4c30982045408e811b16ae2d042e98436a0e30cbc7a94f4f8e5e1e6439b86c50e5a1ce42908b7700b2151c7a7808086a707c41a94b4d969a0d8c59d4fe380ca0d727dbc5ff02ca1a4c178831d0e461b8c3b487bd0316115c1b586269f5f194c0da83129e5f01bc7db4f238d3a3c8a787c2f905c93c36269810f083d339e2838419083e0ecc2cd8cdb8666330e5238546989301741104b0381260ef45814c3b84b634c2613c4dd0861304e295835e978b13d412a4bbf8eb61b625dbc42f001a0d3a5d9d08b08552ea6323849e973f15bc1d7419f833e064c0f64b7d8a46015c1104b3d8126157459e4b778a420dac02c834c96d315741cd46d18da2309c3da46f38a46401a35cc6b90de52d2e290836b0a912cf61df839a96230f1419b4b0d8c2a40a2577c4e509c60f8c1af8a17803e0eb24f5c03b006a33e238aceff0df10b3e10e829713d60b3c021851504321bf436e8f170b621c547978c488e2b14540218b7704321bf42d88aee859f0b1c22082cf0a2a010c38a8ba90236318a38ac013062e0c642dd8b0d0e2a2e7c50b82cd16f92c3608d85bb0a2a010c10c86f70e220a6a577c143023a10ec61d4ae98a2a2b8602182188f771eec31349eb967a08723e2c10d01911c5628a80431fc6145419087bf16962ba22b9c1250b8610c2220c26716b90b3e12c8bef18250af639487c4843b0a5c5db8bbf0ae62eec15e82cf16d2046c5df832100260c5c18c831b13d6285c10e823f047a2c345ee8aef06da1efc7be872f02fe1e6418186190a910b3e14b8bb7059e16ec2e1844117d10b3e14b8bb7177e2ccc2b98bbb057a2fbc5d9823f161a0c84009831b062e27ac18c8a17059e08741388b3315c208340868be311da157c0fb86ef02421c5215ecbb716222da45dd82bd17d214445e285bb05361c44650c7af0bbd2c460ec81e102760b1c0df8b108e2b0a6c38a86f298f707cc18e4c6d8d26188c3e28c258e520c7260fc69306392c462fa8317137d16761e0833a8ae715cc2ce4949891610c22cecbb70b3a2da44a4844717d22c442dd8013059a049414c87110f5e0bc42ee4bc5824a2c4621e8bd092932da400982cd062e0c6450b8317063205644a4459d976e2ccc08d8041021a16740a086db0e663c5c8468be28b3b010400982cd1666061457780450b3a004c0298065178a14941208bdd06ce0ce411187cb8d721cda2cec38b18490a5e18b8319052e1f2c5df8b33162216745f482bb0b922da415a8c1f0032009c5b48b8107663c9a612c17f030a023c5774b8180823c5c5a7c7370dbe050a2cec297166616744e68b808b3b16745f14b438d521b622cec4f50b3a09845d94b11a0ca0c5c18c8fed18492c2633f86770cb52bfe0c2836d1ef91f2e14b8bbf0ae7)) (q (ReplayFast.packedGroup 6 0x1ab6336804102d214f626a853c8cdb148429184d50a76016c0b484470086314c29ec9f109aa136c29e904c8ae71cc43d08578823f30e41b18bf2810b148c2908563010a425c08f85850ae600cc30d811d0cd9186e26184c518020d8c64845738ae614ec21445738a4614842b186750d0614ec629863d0c3e0a4430d805b02b215ca30dc5230a42158c629861f0cea1a0c29d863d023e161425f84c3027600cc0c28f75090e19b41b2800d0d5a020a08fc085212e148463a8c910c36047c374811d1c4e1ba426a86ed843205a230dc1990ae50216042811f0c361ba601f81688c37186c0b4466d830a148429184d509b62bfc0a08ac50b62110c3da8ed718a5186e042811f0a4614842b184d50a3e130c26282190dfa1b0c336836318ea2bd40c2861a8cdb148c2908563010a047c61c811b0cda41e42c2466d8a461484320c23317f502160f4868305c6148c29084d50a3e14ec09d805502d215842b9817f0332161401a82190dfa1b0c30d8bfb08fe02141b690ad1589021625f84c50106021402980f1045e0a3c20f461b898613141ad8f5506ca014c041458589861314585836315e915ce223853b02d2148c290856309aa136c33a84bf09861a0c629863d0c3e121c2228365158a010c7c9456389861314625836317e9158626184c51699137e77a86ba8993015c2a4807b044105a626184c502d1124604f825288ab130c2628fe28853111c02d43dd8d8a1d0202dcba700aa2cc422a8be100aa2cc41ee805b215a2e121eecb6d041613242148bab07ba2f8408f8509064a1bc436e8491170a010c1db8336892301548568b3088532f84248842889b3130426280a1076113262ae855f172242745ba449180b61242214cb6d00aa2cc45f084290923110c5c2448d898213141e98f4c885310a422ad09f1721114e04f8f268853142402183b71999109e086841c87bb130c26085b90b762e5c8388b7a869b177483a854480ab0f741a68055213a098c5da43df948e36ea1eec34d17cd0f6e2dc85dc869b015484e834c872b009c0af405b80b60d9c5c5434d84d2096c615434786da1eca108c36d182d05a6291852102cf2ec41b18bc8824307ec34c831d1e7a3e2207ac4bf09860e2c079c1a1090d036635484290de9016e26184c506ca0db41ae806515d901560578be10986076c0f184b5098a42d402a8b9d172206f45d5832501260ef428280d9170a00f484a872d0e6e1cbc77a8f110d8a1b343cc811f00b60e7426f85610ac603cc5c5836318ea2dc4576805706da03d43548dbb0106088c0b3861b0c3e1874374818881e72eac5ce8b850a0a00f484a872d1e220ef404980af03b6078c0de805b073a158c2b084df0732047c39c8325098613041b383dd024203cc1a78a9300b20e2c57640f386ce141401e90950e5a0d1c07986a88243108c22540f382d2047c282803d212a1cbc3cc87330eee130c25a84c1172e0cbc7a98b7b024203cc2ff8dba81e711543b687690dda1e4426484ac80b7047c282803d212a1ccc3d1872d0e720c9426184b50982122c2478b97065e3d4c5bd82110b7603cc30d861d0dea15841ca87930ed60f6c229845506ce016c1a643db898613144eb411f89861314291852116e20d8c5c540f38b76177206ccbab17c2141421c8b970b720dfc0798b8b0a420362079c4c3098a0d6c28f80d9802215745d34055888a2c6c85a8be1087a15cc1908507007a0f0c06c8055195632f42dc8f170e5a03cc37a820b179d03ce26184c50a4614845fe8363191501561e1803d17c2141c190843d098612d4262809307be333c08f836d0f7e015439687370e5e1ce477a8f110d8a1b343cc839d073603d424780f319220d8c600852300ae1bcc11090410a92151c300858302c6187424840f38a4201641ed80f287bf0f0c01e8b030e863c5a08fcbe10a0e10f425f84c3162a066463a8f1719221cbc3cc838b090e186482b40d9887a0364655855d199503ce1a785490106186c30e8a65206501561b6850700aa03ca06cc4dd163642d42b983c3007a2f8428384b51e2e1cb439b87390eb61b343a58cbd0cda2c3c1b680d90862003c006811f0246109c2c280f507be03ce0798c3687bf1d641ef40f5878600f407a80b6884f13042628b7719622a3a06cc36d078600f42838f170e5e1e643968ef50e72136426184b5098a190424680d916ee322c1b18bfd00ae1bcc11090410a9230dc2a386010b06058c30e80f301ea1f5206cc64106da0f0c01e85071e2e1cb43ad873909be0c8425a8c97152a109c06c8794952b12fc2618bb7152a32c61ba8c8a8f2b161405784bf096a0f5c543847d156e186c30e87950f25325e2c28641078600f42838f170e661e8c26e85d90c3618743c787930efe1e540e384ce8cdb42d43a58cbd163615cc5f084dd0cd91e5638e83de8dd31ba43ca4bb789ba13645db4c75898613147af466d878600f42838f170e661e8c336474b963642d42b983c3007a2f842838f170e962fb439b86ff007a1df23a5c4dd216a2c6c2b983c3007a2f842838f170e5a1d6c2458431024610ac0b4800d1e22024c1cc87330f4619b42ec85071e2e1ccc3bb87370d8a187c3a5817f03362c04469c36d01051d2e30e861f0c3212fc261848718ea101c25584b5098240fc3a588d298eb12fc2608ab1207e25c2336c66d0bb11d2e06b81f91de1) (ReplayFast.packedGroup 6 0x133a84fc17b05cd3b5e76b903aa12b016482f83dd87ba02023a9c75307c141e617882eb14dd41d617982c8a0b7059482d5071853a3dba169c16305a5416e1a285ff08ad415e34a84ce809f013c81547c986da0dac70e407f8f9201fa826c0431e2d40fe001817ca053180417786269fcf17dc28e4a5994b2062276dc6991fcd367676d8da31b320edc6ce46e989d613a437450038a4a0d427efc3b706753f2e22284391bd604747624f9d8f2e3bd46244f9398921c5410c4f8982f60b927bac021011d3d7e1b48e609eab357c75683691d6d03de0fc84cf1dde03da624c525189110ce21990389ea71c641694f5192c20bc45454f238c7a121a787ce431a3a0db47124f0d8092023a783c06108c53bc63488c4a983b15dc5464989983a38cc71283b51c7d215e300898910ad1abe02b8c1680f7148c5be807b0a8d069e0d386ae9dd701b422f83609daf00cc26f4ea18d22389e0fa84ce81b7005406d4ce59c2233946874dbb9c8638ac1b38e2499cf1c1439f8f2a97f7005c5fd4ce586d2384a66fc6730d0217bc2a9863c999f00cc6884ccb86d638aa65ec1fb189532c61a28456995704ac1584c978006057a645c36b06da3a82643c479216d318e0ac82c8989742a42674c39844a0b92615c22515e9309e3008626983b307471083bb1c3d30761db83c11c5d305e01b8081181f3d443d94c099f02133a602c1ad0621300636e834697fb027c0634b439686050a5fdc01f011d032e189901d0366032a5fac03706da137e02b8b7d09be02025f9c1ff03752fc6032835e853716ec08d829a976f330c19b4b9d8f960cda5c3c11b05312dd605382528fa30c843e84b5b83e23f7a155c4fb055514f6021853c969f142c2ec4b4d8a161b4259dc03f16b5215e0f88856814b0c6c052476d83f21db22dfc5070b7d2cc61c58f0c96370c5c7914b0b807a425257fc0dd20052bee0fb8ff29567145455949d782ee275a3eac6150fa92bd60b88f0e93d7010c4f5473586421cd23dfc3210f7d2b162608eea802300446044ab380860cda1a3c507068d2a8e29385290d150b4e30082d2952b06bc2514a9389e213a42ac4a8f80da0d72532c1dd03aa06f2523c52f06bd27c603481ec93af08ac17242218a4608824a4c5cd0565201e26280e303d920160f981888fab10ec8144795900a201c27f47938b02035c39387250daa1c743d38fcb01f91e462c784fe8edb03542528f9c8eb3035c2c083e08eaf027c12a474b8ce619ec32b46f18c920a7418881dd05bd1bb62548f9c8dd305b40d146bf85da0bac4c646418d22409a2e9c03f0da10a662dd82988b7f0d9c7cc4585823a252226ec75b085d136615c82b086c7047482e40978886025c1b18c7e889f00fc6314363812e110c1338bc2812f14ec214809701ea0d9c2838041023a2d3c19c4097812e10ec5ab853b00aa00e407a83670a0e0ce439b86ff007208645ea4097812e08c4008409781ea0d9c2838085097e131429d844700b6010419c87370d8a1bfc10c8bbd021a339c1c58c8715e5004629d801100b6015459d8bb1087a3004284820b01ea0c8c0428097182216e42228bf906ce136419c872d0dea1ba460740978a7610a4008cc0501ea00445fc836709b2141c19c872d0eb63c442e98c010b0a13042628363012e2ff484e8f4d17e2303c1318b3a812f12fc25a84c1098a122c1da842d156210c45518a8509ba16fc23f847d073a25c4559809703ea1a44227436381ea00445fc836709b2141c19c87370dbe1cb43ad8f110ba630042c284b507660d8c5fe848b085a10c426e85bf073a0e5c04b8c0f216204f21b1c5d3180200445fc84d901ea0d9c28383390e5a3c443ad909f0b0a2cec30d8bfd213a0d8c5f8461b8916309c58140118ba6300409d808503b6078c2218c11180a14142dc90ad167606f430d83cf17fa303c2ae80108c37301433e8675181e195c1e389d48ba7174c21c8bf88ba7174c1b2850709b20ce439b86df098613041978f530eae2fca2e9c0f508722fe428384d906ce10e45fc84c309820cbc7a98bf30b0a12fc21d8c110b763df47c9817f19c9161626184c1023a046c600907117e515860138019018513660218bb086c7096c5d841678066321a07ac0f502cd05a609d844a82cf130c262816681eb14ec07a805b02d210f430d41698a7603d402a85610c82161401a85090416021419386bf18a616e41b18bfb02d21bd437b821882d3156c26c816919150d8e26184c506c6174a374c55b0aba13645fe46bf864e03d429d805b0d7e112421b46bf8c82161401a8b868d5b04347bc45d384ce303a21bc4c3098a1afa07ac0f50c82161483c86ad0462158a07ac11d023610dc30d85d301e91ab65fd832b0c82161401a850904321be43cc86fb0f461bf436e84bf098641e482d856302fe1ba41b284870c3218d462986ad0bb91ba604284bf09860ce42a48bf90c320dc4243464198ea190221bc4c30982045408e84370c351ab626184c10b7216ec30d8f5301e905a62b281291839047e01f821881eb130c262811e810b1484291851f0a76021407a8ac50d5a2fec11b858502d219b6222805a82d31484291866d18a6135426d803315f605a2356c4c3098a0dc41ad466d81ea110c56240f58cda010426a80850a42148c3568c530c6a03d419c87370dfe1bb207ac5210a4602141b680f50b09)))) (q (q (ReplayFast.packedGroup 6 0x45ee27984eb0ab145e61358d74a2ef15dc56f517589da13942ac5137842a44da171c60b05c50a7e14f82dea2e725140dd4d8f9b1e397c712825b1b5d3366291854691ab07cc0fb88d48c07161c301420f86663e4476c4091841e02443544bdb99b22f6a8b8c5b3083d198628d86609903144c6404cd984ce3362218c5b908613cf68a58f3d21ed45be0d7916d840206fa8b5c52b06b5194e0da86530621215e1778856894f077c2534fd3836a3f4a325c64b0c9e13fa8b4c5111615459e3a491658eee12b23b1c7630f6941b61be906ca2c712f425c80990aca0e7a8b0c5a70ead115e80384570955457e21c8b12a2bb11145cd515b86fa45660238199011d1f461a487390fa13d7e25e84b91ebd2efe5df8ef2a2af16e425c84bb085512ae25c84b70955041e04e90dd1df2041c46b5155813e00b2803c4bd097215741cb4349897a12ec1a44f5f81260e62796cf2d1da712e425d811d08591bae1cc84579e221dca1cec55d0739084629180570e5a084477a90068233415c5158456822f046408b811b0dd5397618c860b0d152e7e0558b9e8b9f01bc2e746098c1218f272dced3045d1f261b68f5e8cc7396c72e836b1a55172e2e587c90cc5173e29b835e8b97346c68883671a25171e2e785cb0d1517162e385c50d150af60fb8693057a0c728a9c14d02b63e2a79ac0dd1e69448634c912090df150c437866b0c4d4546303860509fd453e18e81cd0e461b8c7fd4fb383ee3ecc07e514d8c1630aa7fdc1f11ff53e867d090f6a2971a5421251498d36195a8a3c68f084a1e0c3c287bd0f4e18848a2c66b0b49450e1788f3aa28306f405782cea27f0d6c871913d8a661a2a89dcaa30ab144e62c0858313f544de109828aa26b3d94145470d80d20d7213bc5830b461c3413b486f8d1e21ba899cfb301f544c60b881a2a25f090411f81a2a033084c27984eb203144b60a981bea25715ac1d451298bd218f2893c5e9000d25463478950a24b17d400351238d2644860fd8fb0a23f1c74387511d812e2f820a2c51506c504fe0a28005027d446e2938c768ba7144c2e94b4d80722d32883c515220d0b4e17782d29fab161c7ea4f898c2a3e227a7c36b1e9d036619380d89e0f019478350fba1f6415a523c3e9148d44661348dfe9f3707d47cd4d8f9b1e09a41318e009b1f363c12e8d76a207390c8818dca9ae309ac13082671ae1445e0328a468b33149c2cc51158eea1cc2666c51500863332889cd6f04be37ca7cfc143001e02da612c6951f3e168a604cc0921ed1eb634b81f3184a1eb2888c29d1f09443e1328d969f6f38646d1825b1cb133d667a826304d2343267fccfb06ce33fa7d2c1f31f6d18a62a1868f0c5130267d28c089b0f099412c8d8690b314540218858a21b015c02c8df6a2170b2416b82c6a213142476851078a1a141c72151058a12143c28a8eac99eb33d412e8cf2929f0bb44a7510384b639b261dcd0118763472143c28721b13ca601a8f290431440671282591cbd393e02c80571c9d341e01f8d06a1ff14347be50fd8a1e0862694cd2904ba343a87dc69520ed43e61c48242a16b05647bb49b9a16a121a2e0c2ef0b81247e48f89b8a1d307cc17890f6923f0bc448f4951a0ae150c83b486f8a86169235fc6bf10de0bc44a8492183e62482407d0e9101d43de34b831c929b0bb4178894ca1d30bc48744f639ec616827d8cfb11e7536c61b48db0a1cb0574164508f8ce61a04812c5eb0c793a9e17990bf211d302634b85a294d707ec0f98926937326e4175892a90df1afc535480f90de203a538c99505d629c2511c69118121902344c6890d0e15a412b90e5014607b23e3ca23204a1f1c1e383c31d4d43d602e8222a16305740e14a0f81ae03545075027808a03127e1d0b11f86162215ec2bd204d43ce0fd84ce98971a442ff8c4aa1e30a4417888caa1df0a4417688eaa1a305447b85003853a434418848fb80ba400a46bc045011d233646b82f11199235e46b82eb11f532f63498cbca1db0d640384fe98d2201f47f481cd01ed41ce00a907285430a842ea4fc38cf619cc7e1427981ba09e2875c3672095247e176891ea1d30bb43fa486f85d621ba6dcc3c31b71439605390e4a1cf0bb44a9502d93ae40b2872c56904ad438e297835aa1c3008c00f8015045605bc038496792ce0bc454d4a9185e22a4252ec16502c62972155c9d70555437e14882f10fe524f6178893c943b17fc50e4eb58a86356c75a83691d51437604e809b03d9436e02680c2a1b315a412950d7814e07b286ac1fd02a20bf47b981bf0112021c0d481ab005a085c15f50d3853a3dbc868c1dd05c5433e00f835ea19b15a41284c278aee28f2027c1f521521e0c3de869102c6013c6139020a1970d1426787551fa93d4e27784f50b3117060b186010b812dd61878b7506211bae7a986eaa1930b9c0ee8314a18f012c0af50c5835a0a7418850c38bea1d2a85fc213042e0b8285ec56909213e067c08624a177149c2ac47918b261e4285bc2a506213e6e7cd81869daf0aa417046298c52416a3ddc5430f753ac6339868105fe178c31e4c279dae309a3ddc2ed184d198e71483691c4518a62ff87670f75189631486630c493a6e6a48eb106da3a6a3a9c0a304a5180e06e816b068a180c3a950b58872118a858c5f30e95337e17f8cde8b83170431150a98d22) (q (ReplayFast.packedGroup 6 0x1b9445384a911760ca419687c7015e1f048d283fb0eda20d23e0c8a706520cb421387c68dcb0ca4196840707de1fa445786e181ae46a407d434f882a18840b4834f09ee13c427484fb0f2a07d4012801d1d421e14369906700e6104c1fc84050fd222bc45380b51f8d0d3e20a862102d213742438ba9116e0d94194832b065a0fe42028389115e229c25483911d5e3a8c6a88ebd00b214841a78f1d0f7d10560b484dd175213ec01284e909ee0ca4278801d065a11ec23288b708ee225c3ca86e1082a0ff43f4808f081222bc03e88a70722354469f83c11aa91b8627b84f102d2137423d84e909f611943ca8477112e2ea445b88bb1526150c370802506520074196808f08160ffc08588a7115e0e4475e8db91d491b8626e847b08ee119444b8a93175222dc194832d0dc2102c1ff88a7115e0e443e08d5306d23a92370c32d0fd222b403e8d528c43137440f8f49109d05a626e816908f61b8443780290652007419688150c42030c1eb462189ba05a437286911036232421287830f7a18842eb90470a86210c74d8850902b21bc0b48029003a031c40a881982a6070a40ac4dd02d21b9440942c38d2210943c587290bea056479d82ed05d20b0c40c829d1029232643784dd02d21b943ee481b90de137446487e521521e2c3948f3b10ea0bb4324881b108a431443048c988fe05a2437c86f09ba05a423d86e186520cbc370884e90df05a426e86910dca21bc87987830f7a204c46486211052175c8238543051e2142464c1fb0d222324625884908022544428486f8dca11fc42246e7821a070a372c329065e1b862fa8159089518a6195832d239505a631487f102d21b8c39182f10d2631ea0b4c4dd0dc217d40b28329065e0bc40b488048dc3204c314c4dd1e921fcc86f816509ba3d242268a23109e11dc42286e11ff61f7420a83ff10a218a442446e1908a1b8437286e70ece1e9c3e1917d07fa2144347886e94470594194832f0d2207d4511903b0bae05a27a4c329065e17d48d64f41a34a200275ac87500fa1f8a74dc69d1fed355e6ab8622916720e443688b30c06227226ec4dd10b51ffe0fc87fe9bcb21842a1886c9193160c2c38851080221223aac3fd10a118860a991d089bb188423d88c503f6188423f88a308d622fc46482fd118a05640bf8e9b118e2a4c2a184dd1bca1fbc7fe8755116a469441e4e9b904e188423588bf1192231474d85d7144618840fe88c511921a440ac8de505da1fbc43884251e321e1403986d30e560a3c41e4e9b8c4205648e84de59192080c0458f1905da21c2625c587219517f6176912289bb07ec1978e8d1bca047409f8cbd18961b642fe84dc9aaf175c2254621a36a18844624d4984363cd2460c3b51d8122f625d84b9116d215e2a18856915b13ec27484f7065213c4195832f0f2a22f43f488bb116e01f42a18d571d691f06194832b065a3a6a310c02506520074195832d065e204446488271e920574460844b0bae11dc23288a3117e188446383fd082a102445a87ef011e22b41a2807d07223522310c5ff0d1e150c31087c30f821dac3d3905b116a46947a0883c906f035c06a8836a3a30ca4197844aa36b20448da88c903ea4744194832f089604ec75087830dc60bc40c451b586560cbc0b28163236947462eb881111923a843c187bd05e21a44195832f0c46190430091b4a39f1a64462476d8eda1fa28e6c4170842472e07183eca3931a5c2d251c78b02160c41bc8b1234a20da8e2c5831165470e0f1868aa38311e442751bf8c160b828decef521e946ee0d6830c914b229c1a288a49dc70a7417082df0cf23b8a108c211068d46e6194832d07ad303e6078082a36f04343e350f58a4a43d28dac871161a22fa8d9c02909ee46c61298852899707e407d44a583f212942654c2583f2309244cc32d065e21d47e9889891730cac197816302ca21ac58688b8a35f160485c51ad82ba112a8d5c29d058146a605783d6a34f1b4c3c2914a9aaf122c6ab4ba9865a0cbc5d451a58b2e0cac19680ed07d9468e0ee81d5037d4686195832d0b1a0fb21bbd1a106ee38fa8d0c25904ce39aa7a4c1af1e913a7e7548d4306d63a7a7edc9b11fb63ffa32fc0ed0cbd467e0fe8151037d467614e82e2a3370a3c129519983fa407a8cbc5330c2a41aa894c69b22510d7e1e7835ea32b163488b5193a1320b9a8c8c66f0ba9463e2f7851ca20f28841758942a20b44148838e250a06388a8c6c253049e15b41884cc38666148c6615155842a0194195804522a9462e28885071d2d46262838523176d30ce28a8c328eab035c7d38755229542a60fc90a89f2f3e5c09f509f8c2a427a1efc36d07be0d1a5d9cbb320bd461e00f801720cd461620c8293082d460e5bb8f1516f92bbe1f185ce8adf02ac2b7825289df13bc273855886bf2bbc1f18341002a005c38d835ea28b16c409f499185d63022306c4c30c19071e2e682b481ff41e44c840f981f2071c07f46278d1e1c8c39287bd0f4e45143134ee383ba0c423b8c1f701ae3b8c3ac449989961dc424c50d786ea0fb285bc64d216d30de283836d186d41de12780a321ad3ff62c1869520ee452a3ffc6951ffa452a3fec7ff0ffa00b28c0c2331f1145fe14882f1127d28ee0f98a3aa2fb2114148884920b6212a2a9c54f0aa613fa81fd03f03d9365e6c182591b2d) (ReplayFast.packedGroup 6 0x106a189c59b062603c41b2841f09f7469414a440d8bfa10340458287101510362cd81fb081a0a3434b804f0d3600a427b825309f6214c32488130bd6196227dc1fb0626022c02787f9105e210c23a90c310fe18a4625887a881b00a427b840d0fc646c43ed440da34a0c4c045804f0fb21f9c3f587ed08ea453482b87e90fbe28ac7e843138116133c171c7fb050f1204027408b8bfa022c421808b050e0c4c17482e3099e013c2f8860b0b36103431e86730c52105c08691b8881b0b8c189808b03e6221429d90570f0a1e9c34b828d0b4a160c41743138626022c174804f0be2182c444834f8d42155c31e431385c60bac18942e3899e0b8a18ac69b20490b8e04582e305d63ad42068875234a1f8c43d828f068a1dc444442e3869e0cac1978315059600a404584f704ae009400e817f011e013c18f8329065a0b8c319823509f634846a08d3d1a7e34ac6888d47041a017429282230b72159428986b889f70cac27d8d4f1a3e349c31090f489f7013c30c832b065e144427d85dd09b616e46918d4b1a2e017411186218e2a2ba227dc7af0f6e3bd437f8ae11a1643d468942e3809e0c54305808b05d213ec015862505c60acc2f88621009d189602783150c160ba40f286f10c7a1a8431246f1809e17c4378472b99ea30ea378c08b1085189602786a31dba107a1a7c62500fa0d3a372c32906561f2433146e186da3982312c08b10e9188631e83918d420a521a7c08b0fc50c56045828785d6217a045c2eb062a022c14387df069e20ac2fe886b0d32133c1c884250bbf3bbc39544cf88fa013a1a7d1a510ca0d3c147886c869f1f7c0f9804f0d2e0d3c43584250f0a1b4c07e847d07210d3e3ef804f08de219c1a78771068a120c430434f809e120c1c8428785d6022c41f828d10560a1c189c29310d90a1e2ef886503e6013c143847910d50a1e34b85871f46415c3bf8f4704c23ffa045c28706260d3c409808b10b50d3e3ee828d10920cac1978b0d10960cb47e9884d0fba07cc41485fd109e1a646258845080e133c423877f0ea22bfa189c2e9009e0a748df8225233a077401484f704a60c32143c04f062a07cc0bf82e9050e0c4c31083d901e2013c195832f161a009400e884b051e21441a786970c4a1eac2d2853b0dc201cc04780fd09061b4c427878508491b8611282428c4b013c3c3871d22963e9c427848310890c4e14382e90626013c14e91bf0436182c86985fd239e1894212877f1e8e3cd441e4625809e182c86988c48bfb11e40274313809e20a4189869923810c4e02788130bfa3ffc3878787062517f6122885310b50c4e21291c0850f0c5417485fd065e0cb47e9832b161a22f40f982871052212c42481650dca0c4c0d286b50efe1b3c31243138dca013c18981e50a82086c37046e58d321a5c3aa884e8dc31b94370870e8dcb09cc1228f6910b50c4e195832d07da15ec33d86e50e1e09d412283128dcb468442886970dc31e1c36a8625a1e61cac427807d07ee2112143c04f00520cac196919d053a07740f291bf0c4a0a1c1f64625809e182c86988b48bfb013c8d28624862b0bac174804f062a46942fe80d710ca189631088488bfb0bac18a85fd051a1f7a2fec2eb062a0ba402785fd0c430a7411291be8bfb0bac18a828d0fb90c56174804f0bfa182c310831521a620a406e88490116204a310c0cf009e00a427b832b065a035406b88291066467414e8620862b17f417483148c4307741f6867b1f790c560278029107a216c3f780dd233a0a7445a81dd237e18a4143c67b050e0c522fec82b107e035406e87df10ca177e31490c310e1150630582e489d300a427b86f12222089412944dd806e303a20cc1ad09f600ac80b919f0561105632490c4881b0cac197887f161a217a07bc0f7238a20ca1a7c8510b022122161c68f10ad07d60f990f682d3361c88940f78b02161c41c408ba34a46ca027c04f09ba0a447a48822809f013c23584150c4205a426e808b0fd2212c7a482c2811703dc0b4804f08d6080c17c808b2262054c40e40f782d21054310804f08d617f4433404f882a18840b484dd06560cbc0fa8b0d069e13a423380f7081a03c4200804f0c4a3a843c187bd0e321a44194832b065e0bbc300902905a6188c2a0836b06da16ec2ef8e9d0f5e1d6c829440d9d421e0c3de832b065e2c3434883290722058c177903d027618046ab439190c201f43ef40f789ba1054310832b065e07d4586834f09d2119c370869120420e443ef840d07e6468443180cf016a03da206c7df0d220ca4196841910ca0f5c06b80af01ed0e465d4902110d20cb4200840d10ca218c25483911aa11b8603990210c4b3a6c42f44e983ea119c26e8ba9082a1884195832f03ea2c341a78293004a007431287850da61f640fc8809005600a437083f30ffa12a427446e18fb20ca419684190dc22002027c7fb1d421dfc3a887830f7a1a443fd8861112a058c1779029204240f4019804f212a3f52312cea121521f621a7c34f06560cbc0fa8b0d082a1884407832b065e2c34348832921e61e0c3de86250bae112c09d86e50fea20343dd87fa8dcb07ec195832f161a1a4481d816102c6118c6f285fb1979189631186250c023792274c80f02410d3e23381f5882a18840b484dd09f613a427b84f10f2a0d3c24381f5175222dc75087850da6))) (q (q (ReplayFast.packedGroup 6 0x470a29ec1f7063913f6323865689ef145c88d42ab89fa0aaa278c69921e5124e284811e891f07ec46a429f82e60a7a1afc36f06bd121600e826f00463e2a1f0c0391f3d0aae30782aa85a30dac84a41898a1a15e20a8c0230312160c0a884f1042e08542498f8504260f8405f840b208a35c40b48883035e0fd420384b70d2a220443c88730b4603743d587a50e3a3d1c8008fa71ffe21f412c825f213e35cc6bf885d091e0b4442a43e18312054410b821509263e1443b8577021a13dc12c825f1b05062610b821509263e14443829302a3085c10a84931f0a054444584851081054610b821509263e140c487f702a221020c4c69305e2085c10a84931f0a1f840c4885d042e08542498f850426427c43e84f110820af42eb83e08313085c10a84931f0a1f840f882ef063a1c8c0c48840890b124c10b85eb05fe0b020a8c4f1042e054424244fb8d3e3d0a27bc215221e3832278c217042a124c7c288168927085c10a888d23762092242c2fd057d103610b821305f646fa1e5c1fd2259008e206802307961214441440d87960a3424983cb081a12143f0440d83f6415c3c2869507963cf41748485081a1e9c36982130b021f4c2d280730a76090a18ad0090629124e1e5828f090a221a206c40d10f1120e2c08c08883307dc87b402388320f2c23c847b004612144468483092644dc267c67b0cb9124e10b821303ca402417340238812100c011801b20ce40641818485224a2232242c217042a0c3418781df0cf644da241c21704260854338867305ce0794145441987960a341e58477051e106c206c0ed0b2e44da200c3f305290f2e41683cb10750f860ae82c68797085c10a8f84869b1a4c7d9432f868a1d443b383e10cd632c2196c5df08b1062630081630dc61c643de818905a6188c09d90308657116c797432986220c34189c56d09210b8e31586310d150a1e0508fc884e31d140858f0100c2017c3e740f79e5e02668cb8fbe8117181c29c404f80820474364833880571a5c83e402983e63e84402401d8052133c38a801d0bfa00aa00ec4cf05c600a438a801d0d2e166c045804f013212143f581f721ee1e4c27d88b08133007434b859b01161f640fb90f7052a1e4c7a04029803a022c027802909ee0a3412980990c7608f418082fb05fe0c4c3f98829107e1c8c0f9858302c61b8c0c580f7108a120c38a884e81ef007404583290656172c372825d1811026601484f7051a094c00e86970b36026429d828704e20ffc07b8fa90627007404590f703e61fe4206881084e3007404587151016471c3d691c881330264045804f06520cb4241810d080e0cba04cc111005213dc146825301160ca420c8099021a102c38a8d8f0c42226a04cc10d01160ca41968d8f1b3a1884449402b9172226c04587eb106e01f40f883cb1ff500961b58e70803b009400e86b90056026403e82930fb900ae04c801d0056022c027883f02c6196204cc04f090200743f94025899e211400ec04f0be2013c17f84cf003a22741a78f7f114500761388557009e0bfc015801d107a231c43886a1069a182445a8603117d007602782ff0aae09c4267802b0d36423c304801d117622cc3148294803b013c17f8557013218842678025003a1d54189434d81160ca4014801d065a10041fe83f3018e0cbe38a86f084e302642ab804f05fe022c30c832f04e23a341a6918b1d2e124c1ed434d809e17ac1a6449381161edc37f8ae11c2d09c61388099099e0d9c147889c84e302642ab804f05fe022c30c832b065e3a0c73f8507069a17ac74385b90bb61ec43cc85450656022c29e8e1281330264138834d851e231a138c08b06560ca402782ff1ce2155c73c8521065e39d430c85eb1cfa16e4282834c813300a427b8253009e0bfc0458329004a0cac73885571cf2133c00e8e570eda026409d827106d634cc18fc19920cd09c6045832900560094278822f1c960cac7388521065e39d41968e73188a133c027861910c2152c418879704e21ce4795829302d61f9414381f711321fec2498a588133013c17f808b0652395c3b6832d1ce602641958e7100560094278822f1c96017410685571cf214841978e75099e186418f801d1bc604743b8854b0f2e1aa401982931a660a1c04747718652013c17f808b065e39d46f1811d004a0cac73885571cf2133c00e836b1a66419c708817f220a41723b6c08b009e0bfc1948025065639c42ab8e79099e007444e836b1a661d5624090668aaf013c194832f0c66112c027855702ba208238ac08b224100ae02782fb0055196676d91c08627022c194832b1a6634d41b385b31a7100ae14386b9052600ac027860b069e013c2f487ee8057022c0fb83130cb2013c305855706560cbc5868715011600ac012802906520074195832d0eaa0ff420480c71b3a1ff444988a500fa34d23aac08b009e202c41b889b225201f48e78fb28e2b013c0458029065200741968483080a031c378cd9d11550c4e0278025003a0c4a35cc287101a07cc04585fd1186196634c8fb08c4b34d41b38d388c43022c19584e986d20db474144199a5234ea189c47d011d022e0458313111e209c42d81ad233d022e189808b10210c4e189808b05d2188440688891042214427484188c43022c01484f7051e094c14387f9081b214c3f84313881a17f418945dd87ae) (ReplayFast.packedGroup 6 0x68c21c844307520cf42af867d0cea130c2628c91172e314458a81850cae25f44c2834512d90a6602784430cea19f432b844507520cf42af84c3098213142458ac715322b4c1a28ca5171616e42c287630f9904b6788875b0c35013e120812d160e013c2238c85087a31c45e1813d806a3202096c299047616dc0278299022e109c25f819909860e342438619027a2ec409682cd969e2f9a096c525041a109c28883230f5e1bd40968be6853316dc14c8af30a2204f41d483b3097e131402c8369182e03c41c49170853316dc0278117888e2fb2027c13d00220f8422590970532013c25a8041022e318461885bb0d66317208bc4b50082425c11d83a9076617646208c11059a045c78b851517d9176684b83a9076614442ec87f71771176677b872d0e22046c2ec44b58022425c11d83a907662dfc5d58b7b16e214441668117209a2db2027c29907c2112c84b813d096a013c5d58b7b0b761acc5d3404fa12e00442f08b0118c230c41b48511009d178684b85e102362bf46208369030a14447cb45e187520ecc2f0863f0e2217645958cef06d2061487f463f87520ecc36c872d02823bdc0c28b2a8bc30ea41d98afd1882061436445d98b762e1c2888ef70d921ccc177904e853300441f0844b212e311c5c28c85186a046c2dd85d905322c1c0c281410b621ed43e68c7e8533046c0088c47027a08ec5fc852500ba0b3414c87131dfe088a2eccb85007e2f0a25ac4b5008200dc57644b5970a00cc58343e18c660e240f484bf0986076c897848686432f547078b6c827b157c5e4855f0b6e319a08bd1bd0e590046118801081e742841d8404f87520ecc2f04011897e130c08b8011009e18d4079404f809e2bcc5d88011022e0ea41d984bf0986110c31a8487178605fc09e87e517c104f65e18bb115e60ea41d9813d17920da4820413d898613148b5404f809e08fc5f0404f822e110c027409787aa06f2027c3e10642142408b809700220ea41d984bf098610ec31a848702fe068409e9041009e2c5209ec4bf0022130c08b8635090e06840bf843b07c20c8401f809718e22c1c08e805701061b0436d813c87c30c8408b8011097e130c34184c50c6a121c0bf81a107c2176458382b90b920dac633835d00422bd415843e18a121fe2190c53b0852045a008c1170c6a08fc3368011041a045c17481db03c606fc5f0808507520cf41b285d7080a441419083e106ca30ca190c67d0cea19741d483b3097e130c25a84c1098a2f0c5f38321066604b439689e513ba276c4f089e913ce1bd434a86410bfe160431f90b28cdb111c08b45e1866601047b045d997862cec61a45518aa213fa2dbc3a908630ecc343439d873a003c218455f898613141bd916a884f16e42dd87f517a904b62ae855f179e42745da4117847e2f84008812d022e1fb41d483d507520ecc3fb83e184ce31fa096c011022e08345f087ed010a0ea41d98bed04422f0c19083e100b604b45f38261176a42745e7855d0dea1cb43cf87af066615e42a185d8825b16dc2dc812d17a90f865e183a9076604ec22587f1212e1cdc8538bb884430f541d4411797c21fb40ed81e30f52045c59b8055027606f41d4867d0cea130421c83cf084e195c4f04117822e2d9c1348cee822f0ba408b866d07520cf401f8b410432417437d817f0f4610e425f84c318862d5a08bcbe1010a0ea41d984b500aa00ec2278219001a1bdc37e86fb1dea16c436587a30442088c09f83e101aa07c408b85e08f532f843f687a90ff62d2402a813b0896113c84b87f28ff71ea45f087ed0ff30ea41d987f7a09a1cdc37f8ae88f532fb45e18b3700aa04ec3d4844b0feb425c5dc47f18a0e010478b47eb95fa0d1c61a46c99dee010436447e78712121a3f2c36d20811a1e57485151fc24132108cbe104224472213cbcf09162f521d4c3a903b6078c84684270d0d03d602b80f4884f19f433a865c875319f41d486750cae0ea42fa842687530ea44ea4687875228f2213c9a70753109c26084c50fca0ea2213c687097e131421387e68d0f1304262868707521fc43f38cb9215a1faa3f9c11b18691fc61dd84c509821a1c1d483b518fe42b43f347ef802a32323f6c5050a122fb23f4d09718691a1e343867d0fca15c43f387e90fd632e41da8c7e8fd70f041dd8c6a8fd301342728e0508262ff23f3c7e716c20ef465c47e7878e0eec5a847e589ca13042628f4d07561f9400b834106fe1f963f28c7f078e2d223f2c3c107862d823f1c5e91efd1f862f785e309fd1ace28883c10d660cea3efc21704260be47c147dd83c207648a047db80da27c23ecc3af0ad619723e4c1fd0f833ddc0dd47bb8aee302206cc0d918351ede075802c8f6307340c547ad89e614b429587a580e200b23cac2f305f2325a13cc58704f11e4e34086730c791e4667390f48a5f14bc89e47719e2a31222a9c2350515007600e85528c970074325476d803a45ca3b3c01d22a51d5600e88f68e2b00744a246f1803a4542372c01d1fad1ae600e8ea68cb300747e1463b803a4382314c01d2059188600e90d48c1300743c8414f803a053a0a5c01d0295180e00e8f388bfb00746d445df803a29022c4c01d0b11033600e80cc82df00740b7416d803a05b22edc01d1dd900b600e802c89ff007427f45a5842e084c17b91be8aaf00f46bf454b83c2)) (q (ReplayFast.packedGroup 6 0x77c0eb81be8f1b19e4337863c8ec70f6435b406b813e01ac52a472f809a0f545fe406b813e083c0dc806b05311b2e29086ca828f01140eb80e9090a06fc0a388d68e27011446b900b0e0305b426046db80661b4236cc45f06b91b2e2838bb68d8b0f5470246c1832206740a046b392660bc44ff468b8852031a341cee3137519f638a81408ceb04ac016466d8cda360c2818d808cdb14242878dca8c8307fc31fc1ad0379178684c82af02e61782314c0cd0cad186e176829081ff41e487380fe8c070bac53345e18a820b9429485588bbf144c08f45d9859a0ac20d9c1b30bb236cc12d8e628bb309741348d90876315ac1d844e18616095212bc30b04ad0e76285855d064a122c2dc878d09c21d1c3b0839c8b9b040c0a041b39af238ac1318e02832b38246bf82631c7d053e0d981b100590316025818d032a10a40a780c5036e08422e3c1d71fb1055618c8171028105260a48155090906d60da8f64894f0e9c32784a707d9053e0a884290096053c06245c58a2a41322dec485051516ee13d856e86570dd419545b780d6019c0a045ab80723bca2b1c5111f31157e0db81408a93029c0a04531983a2a7a297c2f30c51004600887da898b00443ca44c3802214ba138c01104e10b8e00882e2898300448cc44bf802240fa25ac0110e01067e008819e891b004483b41c78022071a083c011020d11560088948886f004489d442980224372213c0110b8d108e00885c487c3004489f43a98022396a1c6c0111cb90d160088ef8867b00445514333802216aa190c01116350b3600885cc858b004480f42998022180a098c0110261088600885de842300446db420f80221f3a0f6c0110f7107a6008853083c7004479b40038022000a0edc0110d15050600881ec822f17d487240f5802206dc64b4097a0462752042c52b20d9016e178912080ab009c12a404f802a3c22008cbdb0022111c02d401180b60504027805502fe2f841d483b3097e130c3f68445087a121c1b28011010a2f0c5ea8bed0b72083a042c01100aa05fc25f805b0282130c2438365087a11140278be10fda02141d483b30fee3214638861f0b72025a008c05b088a013c5f087ed00220ea41d98bbd0fee311a04bc549009e2f843f683a907661e743cd86dd0f460ccc76c8c8480b701540bf805b012e425c0278683002219d431e80f517c20ea41d982c50fda0a4430f8bed08721fdc642405b80aa013c02d80f5030a2f84221843b022e0bbc0ed8c7503c62f0c638850912e9078e0278be107520ecc28387f10fee1cbc5318bc883b7013c5f083a907662c1c57985070fed045e22180f5009e2f8488e805500b606141d483b3022e1fc439687371dea1bfc87a8493179231d4579411797862c1c284811f18ea1bdc8de8c6681eb0ea41d9804f17c2004407a8c470a0e1fdc5de40f580aa05fc0278011075219d425f84c30d060cf407a4055809e0154214804f022d01560278be100aa14241d483b303b6078c09d8b3b08961fdc3f441e3809e016c0278be100aa078c0ed8683002219d431e850907520ecc3fb8c850c3e0a440ac815d1255078e0ed804f17c20154284801107520ecc6238c610086413439b86ff2105076e027844500b6045e5f080550926451437e40f588863c8a02ac0f5009e2f840088bbd1786110c5f68221084e2cdc02a8ed9228a1ed207ac0f5009e2f841d483b30a0e078c0208af303d2045c22a8bc906ce0ccc7c881da822f013c5f0850707520ecc1b2811683d3013c2144117822e0cca0f1c04f17c2141c07a83a907663c5c39987a303d22bcc22a8bc906ce076c22381e283b700445de804f03b62f820f4c365009e2f8428383a907663c5c08b813b03c700445de804f17c2141c1d483b31e2e1cbc3cc87370dbe02142a4861f17da10ec190411780222ef41b2872f0f32013c5f08507010a016c2a4861f022d076e5f6861f084e0b3207ac3a903b60cf407a8bc3006e078a07ac04f0752076c19e836501ea016c01a81e303d2015c8218447190907a621b911d00b2410c64241e3809e2f840f181db06ca02141d483b304221efc1ef90410e6e187c0f441e38752076c19e8365009e2f8400883b303c6311a0edc04f01ea016c5f0801107520ecc22281db188e0db40f1c7bf006e410439b81e30ac5076e02780f500b612fc0a084c3090e0564222844703b507a662981e38d8a16f20edc04f17c20a4430f8c8517da059e1b68c328283013c00886750d06111c31e40f5809e004433a86830276078c14c80f503b610ec31e40f58276078c14c9097009e2f8400883a906ca0cf407a8c471862141c08d8f7c81eb0ea419e83650276078c14c9097006601cc0278be1076603d436086c50db61cdc3f5811b028103d6019808302ce03d20edc13b03b607a40398011034612fc26184868533076c0f480730022068c02783a90766025c6288211088631c20f1c13b03b607a403980110346108c04b8011009e447410d8242812f013c00883a90cea12fc26186830c7a40d4243404f8482013c2228011012e0a640f18b2485330d140278445012e0ea414c83e1071a0f3c5c843e1809e0904587909d091a2be41318ae6871b00441d48185079e31320f1cba7030a317204bc04f088619d433e865703b607a422280110482068c1d481e3012e24b21a2c1db03d2013c22280110482) (ReplayFast.packedGroup 6 0x2872549c6df027d2a462328fc490d318ec43448d583722352547c0a300d203ba4b7c96f00591a4609b85a714c5188e348862294cf00dc0208d049447435c20e47b783be075c0dd40e781ce1eda4f7d121149e288c4f74a63a1160b1a52fc6730a7118461ab861094b33fb477385d18ba24072520c16f05cd28ae31381f49447160c6044a19835e12821aac3550839285e7a984228c1b19e434086850c1927fe0a98f70861f0a7440a8679061d27d62b58f4493e306e434549e19eba35141e38cf889c3029c27040558ada0c1c02a81c69183230476649b59f5e1adc2d349a9936a0bb44e346258c4a1b824cbc56f0f8d2646223800692fb0a441768a1e92df05b403846138c263efa4b5c16d1ee11526051854892c7258c148414982920a2a4b1c2ed1431255606080bb02d925362148a548fb71f6c4e049498dc2204c312c3c7078a3a7a274c35b06ba13b450b4025804a13a4312494588d20d7249ec6e10cc609742e547e38fc618f2143c3d1050d24de8908ab8926725b41758a60917b0c1c32a48638c0e22f242fc85f10c523de0bc88f6884f11a42138fc492130f146a14833927a0a4219dc09b106506260c4833a91ef03ac87647718ee242ba428cbef10a21d5a467c90905e2233a461c56f07ad009673c80251a6502b60f280ac917f22fc46183c3078a3a4a461cda307823682456c29105e225022edc8ad11860f042ed48d5829a06dc008802c915b39ec74983b51d150626781818890b722b442d48c984ce39ea463c5b3048523162f285f309fd230e73b83bb1ce522fe73d8e77078e3662196c07d065917360a88317105a19e42e682cd061d19562b686549173173c45c48bd8cf218142e6481f8a56207a126c24d051522ee2cb865f01da44d245ccf8906b62a3c29982e4916f2df45fa8705016a300245ac59701da0a2a459c3d1018d22c60ed84c30c2d22be30982e0915b09841338dfe914f0434210485b90b63862427c8a7109e3862455c12f0569229e13391788eb31d6406b8ff4914b09fc86c44cd9ec61332451c5832171227609782b2913709946e54899808a08cc2de48978d26404c7ff47cf8e961f3a12fcd7104bd208e34088228267138c7ca412f825e04ca2c5c58b0a7122568908a3090030ebc2b3c5671001224e83f83ae911f0bc4148488b8086222a38dc3e30e362fc2446c30519320ad2432c03d10c9222e01d803f1acd194e5cf865318bd2226340867b0baa18223fdc7fb03b520a60cc882880d72dcc0354271871609c2442c1f31109041e04d8106910f05443b645538b2e154a253c58f094d13662e484d882e705cc7e043098ba20c220f4c21b03d122162c18990820f007c08345cd82a217321a2c0a3014e0d122d7c5a90b5e152a372d0bf0dc9220e55082f112d9220630d8a1a90ff0bc417689548f5b25041758a1e8bb70edc74444358a5214ac24385db08c610d43d641338266050243ec6a10c7904de09b82c684f3265c13c89a88b9b162441b410f821e1732306c60d03b521ce324887290f71a7432e43ab81520eaa43cc0b9017a00b243bc487087a2c323aac1790ea921d6174912090e717d478f4871888a110c885486f890e18544dc41e9802607a20f1c4ed09ea185c0f140ad83ba02b40b74867814e219a436c29d061921ae60a825917750c261848133056921a618c816f005a050409982e690cf1fdc0a04815853a2052432c0411ac518463088538843f099c10f486390c6347203fc03500fd215e42b8dfc90bb099c42e486384b234c2430c25d04d2365242fc26704c2343212fcd9704be099470646af8a2a1aba42ec2611be5216e12c8e5890af096472448558ada0942090c121146d21462b681da909f09946d1484d9b02098c70546d980221b640a0484b9026198c13186e0909309ac370402f86b60d74271802e908f3edc42382632231211e6ba825d1b19211622282c89063094412784e51061210e2e586e1108309a4409483f84a2093c27690ce907b20f44b582ed1295108e21182cd058d20f617582f114bd20ee5488962907325344b744278846109a41bc57109fd079e0ec81e7034520d60538254906702841f643a98a5a0ea20a2c185028920c600b8340905f1854297464d8c9a194400e482d862e076c407c1e3101d208e33c8822905739ec69d83691d0920a602786d6904f1b045fd48259f1a18f4305822e8eab02e43aa48238ae2184a09bc13708951fde00f87f690431174243481f80220d8240ed0930561206e17b87e10c79204e4098cff06da36c240bc0510059205617a8fcc9027369c6d6836b19f1204617e8148901f193427f460d8c1a184427f480d91960bac475441389a6121c20982088263134c2328130884f109c22547fb89da1fea309c6130c1e13fa405cd5f1a5e097468d480984aa13d415a48018ad6076a3fecf9b1c4d1fee27a86168ff3384470b83671c251fde013817c8263050425f817d0262112a230c461090d1fd6317863903b505260eb81e50292068a3f9ccf71b320da46cd47f1814603ba3f6c9f505d624da3f5c3e31e951fa61ac84868dc33d546458d4506ce3532331c6630fd21b8469647e986ce0da469747e58de218f23edc0b511bd063e0c7819702811f3e29c80cc8653027c194824e8f73027406147a99e9e1efa3cdc21b002605040b783a8828f077c0a3900a8f2b))))) (q (q (q (ReplayFast.packedGroup 6 0xbc434785ff0b0603540f88165097643a480a87230e4e1c7c371876903a21e3c0c59033012a1254091807500f2069a515c2f1145528860f8807d0d260bc48a78fb2865f035c3e9832f0d9d286e3c290a8942f35946b6825d1ac52196445886483f707ec0f9897294233e2441c4a0785d6286a339c209097d133e33984ce93df41545a449e39dde03e2230c45f08c103be02f80ee936b29fc4f4892d1fd2240a4cbcf6507ad252e122825e910f2c948c6402b805604340ff828d110d02060408f6d169500ae01582ff14c524de3389190923b02e414989ef05cf07ec0f98940805700ac173810d051a097c2b788bd888a0f5a173c23f05cd194e0a8815a872b094c127856d18090b9e32980b9060604340158231020a0a34089825f0d22212c1ca8253049e15b418881dd05ce40244d948879096097a440c56d04a5194e015815d0ca5212e7708f670919194e003884b051a00ac086837f056e0ba412f86530f8e104449b484b800e044c14681050056043415b82e91096097c32984450f8e24da425c44507fe272412f88430db2029c12984ed08ca0d6a410c66b1de1202628c83408fef448451b420384063b32230c06d02f900be232802e8057044c086828d020a00ac17f825f14c629942468a65058900ae086802b08c11f0638a8bf28d230b643484713a13e05ec348c103028111860e18a6280570a3417482f3021a0b1c08981050f82097c389802b06fe119c12f856f0d2100ae532825f058e02e41498461000e1a9c57c857b139227a405c8a6b052600ac3fb47c1821a0b1c089810504be1c4c1ff812f01720a4c2688a17056a0c1c3e04807a13e121a3fdcaa51ffe281a3fbd12113c500ae2a1802a8f9f45dc55e47c188ca1fdc45287fb04a519de5648fff1421193e3fa88208c530b3445e81da8c37195c7bf87ce82d729744b2816b1295182629182228a9720d414544c38c92196a24ec4c306c1118e1ad90e30a66095a228c1510a3a18a220bc50f0a09095e053854b0ada095a185c54b06162142101ce3d04ba39a20f3ceb119be18220e3c0a9075905663958d8f06da21320aac0a7025e0c14404414b825e0c140e34103814e0c145e2889c81e7183423140b9822202e205fd0092326001a05cc10d017202fc0a9820314ca44ba05cc0bf02a6080c3e080bf02a602e40288203110e02fc0c9810509820a34029801f049e02e4078849c81c309641338e5e81bf186c51040bf821a03cc0a880bf03ca037c070814b02063e1a05fc11101e6193c0ac81e7040619dc0aa848108f611fc0a880b902fe0a4c14688070d4e02fc20b8c630876179c2fb860908a210dc15f805504bd114620b89c908a215bc1f1884a88a31f1c2508abd13a2025c2a18ecd1d8a37ac6e284511d51201e892864f851a080c33b8155090203cc05c80bf0c9d19de0798f7702b2111c531464f909e097c4cb888083371cac6c78369036504d6797828b116a438a079c19b01e504860908dad1b960f046e2412182423ab41e18ecc82430f1c1e28ea881e70bf407940bd826a02f2079ca63087611fc101847b017e08fc0c980b905f20a34079820302fe193c33b867f164e128c32e809714bd03ce174812103c2077c079412184be194c053849f0f8e247409046e9a242273a327c293100e105a24ecd8f109a30dc39540bf81720a3405f40f3825e136205fc9b507ad02f6054849d01e502e65a08b57017202fc05e81530c9e080c23f8e0502121ba25abc2030c9e2d04088815314ca11140d14b5188862cea5a7c84d0e560dac0d94b499e5e090a5a0c64f0886111459dc007166f0b244d94ac19d2234dc1b58e808c9f043440c8ac08a0b140c721850b1c89140e28485050a06391a24fd0391eca0954327849e9657150c3134ac185fa110c531c007136521861358d80909b440c426886122051c4e0a0812f0e25297e5eb8c3d17322cec6684413800e104a433c25104bd104e23b841310cd26d62b7825e90cf0ba452f441385fa11f4233840505e626d40ae80070192104c14785b504be26fc18b81e304a63e3c43349b585e6119c20283f9058e16d42d68ac1015e313c16781c7136a298a560c25f0d6e1a42551c1ef037a29aa50fca1f1f9e29122eccaa30bb127c6064804b13e1297e8908a52949b026c077487d90fa294a4d5c4b7097612f4560422f83d208ba48ec9ab135922363388a5e90fb28f42548a4c812f025c4f2481b923a0a421a2c34502950a1614287f08e371bc443e45a58b4a206a1cec3bb0739180e178860281eb078407a4713814e2232308c3790e35164e2c98610849b0394126455381da154a144c569051119d610b8674886b13cc21a45e18b9217820a3c1510e25040608081469037182c40d479b84261e6a07ac1d301e9131618c84c48fb302843ec4b25914a2be258dcc3903ca406a58ac38b21f12c3e11285bc960f08c445a8294872b005c1ca4b01835607020adc15b029a00b23b3c561218d17463b38294855b04ac65585d105592bfe32f829495fb313c064885305692be602a81da8cb71a7c32d4753844a0a52144c2890ea52bd62de829495e70be48984aed844a3e22497c92f05211836338860c95cf1a042de4ae1845a0b92497c2f1125d2476178891c9357269c25489aa95a7134435346898d120fb2563c0191ee92a8e18b82ac95331ddc2594a1d8c02) (q (ReplayFast.packedGroup 6 0xa622aac881146513f634f84fc86e701241b9455184821e3a262c33110c90a160338284849b164412644bf8096030c230c1b9052e157a209c5170bc10f7e02588d48203039408040558cf601521d4c54904a50e462aa8550868f18343788486861b3d1c13942d980920e1c04742c38d261a6454d42bd83f23f7415e402985d600a215bc8f11f9e23aa150c97d0513412426541ef821a049a0adc15b1bbd05de02b80370a1a0d1c1b685230e5a462460b84dd07be3bd42cf81f10b821bca0afc36918921f2c3d9415b84ce37c209ac91111a23e9448641319e5e22d4386813481cf111c222843d052e012c09380e702b6027c04d809d031e04c423b838906ea057c0ae80bb03de05da0afc13108ee119c14b815b013a026c0c78027003e012c064815f0ce610143a982f31629083e73682591c8507be05d815d0372026c0a882970826288c28e87b9083904c6025812701ce0a5c0ad809d0136063c098848703de0ba404f8027088e02bc107815f000e0adc18689b51391083e14b81b902ba10a40bd830282630a5c0f7815b013a026c0c7801f088e11142698131013e0a5c04e842905b20c3404d820f02ba02fc516420f809613120f7c29702b6027404d818f0096049c21e802701ce09c4223844503de057c0648127013a026c04f820f0582001c04e809b003e0a541448131053a26fa144c027090e107c1048aed0cbe1184214420f88120fcc463848704121b64564828f0752216c49e883c83df0a5c0ad809d0136063c04f804b024e039c222815d017605de42d80e122fd056e0bb8a550096031c2018409052e05440ad81b9088e001c807815302ba235409380e704e20a54242863b052228d452b894711f20b0c5124177852e054452a815b036e06e42db815302ba012c46a80c7024e039c1388177080a231c43b830282ef012c14b8271024e039c52a815302a2056c0db81b90b6e05dc46a8b1502a605740a885d1168105de24388f7083d049e05088b281cf11a423c847d09020a5c1388447087a054402580e70c5a05dc2d98c870512049c00f80db11aa2bfa093c151009641541f6865f0cf6163c0f7812702fa00b405d815f054200720f7d0bd0e9615ec29d8297041e02ec21481ef1392217c496807d13ce43ec48b428982a20a5c0eb81e5013603ac0ad894c82ef0a5c4f887ef084246140f290550b520fb2073c48107221d9c0dc900f036e0a5c1388447088a0544025851d097e05dc3c9878d05122ce42b880e715d10a260a8809f154a00b20bbc391097e111c2408007087a1d9c50c81b9201e06dc14b8151009618bc31c8703013e00b40bb8887051e197c64341778b6e05dc5208141051218a2381c39109021d9c22382fb16961c0a3dcc88907d91c0e0038a2c897f12043b381b9036e11a423c847d052e09c40a8804b11aa00447978a47013602ec25f865905f6231a1c8c46908f211f42408297088e1114025815d0f721c0c52a80db013614745ab878d167204d41c8849c96af0bdc3394b3982a21e4c3c683ed0ae22ba638d8c86939b05dc16f48258d422092435c38908351a1605c8384852f2ce42d98293088e2ba43428013043602bc121886b139a0a5c27383d5214521ae22382c1033221aa574cbef0b36111c057823d088a424410e8ae918aa140c00985230df21e642a3836d10bd21ae5f78319127621aa309c4ff045a184a5a5c1ad055a0c325a4c1b306ce363a342c685069e0e122ccc27f0b312b1613382651b15112615f84490581296680e82b484932644124829d0d0219ec8644a238852027c16c8a589323009c00b82490b7902b6056882305c9262628b8c76920b00d410c40338066320241bc3750b9d0dce0328373011d1f761ba8aee81eb013c02f801501ea06e410847d987a638123b6c3d120dd1966511842087ef033441b43ab9f023a8215ec48f01f502fe23c800709a626441fb829308121db43ec900508f617d41d5917f057a06f453281e1091a02fc1818846857b0fdc149840f081211942eb85f508f60eac8bf87d9057a134c4c8876d088640141fe87ef20c21f7446b835d017e0c0c2d9802487570fdc1fe84091322134c21d8ac5075617d423d82930eda110c3ec90050f8e41843ee80bf0606262205fc3f707fa10244c884d308762b141d585f302a219642fa90050d3e208c0ed80cd234608b405f47d9851e0fda3b6c15100320084627876c8dcf313c15943f793220fdc0e142bd920a2a0c15e8a8a87ef264426981bf03be402434f86e707ee133c8b783f10fb20fb4232830b026a0ffc14a4af584520a2a373c4770dcd262649d85da81c32624070837704b2099c1da8e64955712ec25c8aaa8dcf1b9c34f899109a606fc8048b490836070c267830b0352030457a4b498836264426981bf02a2070c0608715044f089c14a46e793221b9a5a0c63b06050a061408242964f134c08582110fc711ec46b46438cae1f8c322864300391f764c887dc8ca7219478b41c1a22a3c5a0d5c1c10356194a592c54314551d560a887551dc12b2645c8b0c954b16dc12143ab9e9a0eac0de4a7f822200aa531c1f91dd1297e45d82948a97077c0d6854a8f1f08fc3c74a5d965610623c7c235118d19361878ee3048a086c13945a59dc6400c328822d0cde125632685a483a30bcc61c41a78f0a07347d6412383e617fc1788c6c812b) (ReplayFast.packedGroup 6 0x1cec815905f1ff1203e407889291ef224c1df84bd167a1d243bb84ab11e309a45ec48eb897a12ec47d48d18e720d7c82f8c8e8dd7024c25e84b90dd5224e4688c7d088a2e9401c88ea8dd70ef4375889291d711145d282cd0872332446acbbf22ad004622d83e306ba26ac05e84d30021234666b82cd097212dc8b483c322ca1cca459c3c709550d261a4837f116331f4407c26917810d26458837506ca0b3401e83490fa2327a1a4c03d078a203c39687330e721ddc1a484ab192922c61ba803d06ca0e241c58c9b19c62c7c4078f1d069522ae60c916318d122760888ae4863f011c18f4893897212dc1de84ac8f5f455c2dc875b0f5e3b62443c37508b60e123e8c3670fa1216678e834890970d9c1a442cd859a33b2413c7390e5a40ba410c3d10c210b361668bea901f143458842cd904e212c6418821101e1bdc39c8f1110ee32ec1e8810d0696328c3b383e30ad621641b2836d070a106c674845d059921664258c8310b2203a1a5c4bd097601641b4834a90ef0edc803480f821a143c407804b023e056a425c26916ca0134086880e90432ca4410882784d22d92410c0450216203a40fc045024d203e25e84b9096e09740938c2f19762ff42ae83b319ba459c1cb418780fa13a47f28186891b15b42464805984e295a400c2c50cfd1fd605c8293220e43ec3d647d983ee44ca18dc65f06351f2e0a88089010e0e721f5c15107d601941ce418b80fa07c43c187850dc61b4c0c581cd09d11e8e0088c1287bb2ddc02c83dc8f332b146b7457189a6178229cd0090a720332141c283052907a60f4822f09fe17f42b847558886001a38bca1704c609a46e845958b2a2bd2389c29505e62c6a009c01311551c4600988268a93004c2a446fb80262c9a37ac0130ea91b66009884a893b004c24e469180261a42360c0130e25052e009814a82ab004c0aa41038026040a327c0130c9d18a60098628868b004c1a2468b80262be21efc01307bd109e00984268d13004c345405580260152342c013116119fe009889c8cfb004c40f461d80262002097c013025d159e0098566821f004c08744238026108a2f0c0130db1063e009818e8b6f004c36045a580261fd225ac0130b6d0046009801085c7004c171448d802612d20cfc013033d1156009848c886f004c22a4429802610da1f0c01308510cf600983e08667004c19e42cd80260cca110c01305990846009822083db004c10841db802607b2001c013000505ae00981da8283004c0a0402982d62a2452d802912c1164683088c28a7b1d5c4cb44e983e23faa200c679101d0f6e4a8854310410f4e1798aec8753004c53f439d802607f433e438587c613a2192d1850b820fb218dcc5f0d110c667ce85908057004c01543178be2439214bc1510c16169210cc3f5080107860f0826504d6391a0f0cd8504ce373a0ecc013075106ee37f85de830716a4721407f8b523ab2009c01303b2110c22282c9062e28b40ec84431611004e4438317063617840098ceb04d209745b190611859004e2f081bb163a08f42f081e100261f2c571401383c2178400988eb03b2422437d87a307b601fc1348439198d01fe0ec843916a5004e0f085e1006a004c02b88eb0306086409d807f14e6235413488b320b908660c1861d03c20a5c2a1836b0bc200d4009805711d60ba418c821922461a144a9898b00fe14f439187691f9e11944c042198bc207642228b2d04d223520c1c61d0bc200d400988eb05d2086437b8ef50de6058c0c1829b947620120c1c03504321bdc388829b0306004c01a82190dee3bd4379861d05a61c5c80842978bc200d4009805711d6086479486f901e21e6466c859b070907862f088eb11a2004c291820d03c20a5c66a8b17195a4224192855d0dee23dc37a85b9197d0a5e18b831b052e418457b429783c20a5c47b839d198e2e8c65a85b9211242142c241e190ee076433f81e101421f641e984e511250e7614b80130a4623dc1ce8ca700662e321cec013041a0e7447848f788720762478c1d907aa04345fe825d18411786478887703b22f8c0dd8bdd0026148c5f4820d17ae10e48408bd1073a2f2c05085e091e32ccc1358be291d706ec284908691ab166c0dd81d9002608345ae8ce116422e8c675850300ae177c37b86f90f3233641b58c9d06be32d419280930d52046c08e8c3f20ca331a468c1d9009a005c18b831b049e097a0ddc23f0376221e22181d88377221c0dd844503b122ce08d811d167e41945a94889864a024c85548879dfa0762301c603129e25ea43bc37f03b117863ec83d30bc12196043808900591f2e1348b208f73141c525444187162b1a167c1110485087649d80b921dd07660ec826b04ca2f8a0ecc21d059e0a5c22041bb862e07640f081bb0592268a3c7c28b116a445a355c6ab04ce09646f046ab8d563772339c67322011d9e1f18f448e5f0db48c4470d87ae0fcc84d47038a0e330a040c36b00b20202378c2671bb519ce1338f1a8c7733cc1358d1c8bc313941d740cd819a19722e8c2671b0116a62d483bf076e0eec7548dc5021a1cbc10145c18b5a10822d4c2671c6103d67f78b9302ba03d22cfc50b0b723b943ad8ca08b3315a42cc40f5852e03d22c8c50721d500be1b8802e8abf0a5c4f840558cde0152062c297018909c614b8270820f0a5c0834299852e))) (q (q (ReplayFast.packedGroup 6 0x11ec1f5918484770dbc362412586f2019446b4011810a12e425d87bf0e5a3bd43ad842d024a04545bc84d905960b5c008400f800a003425e84b909760ecc1e885c50e5a3c443ad842d001e04541cc802d00ca3222002c08508760a1c0e48005097212dc637836706d23314589823b19922ffc475873d0eee33041e084ac850f00140e4814318de0a1c6548cc917a60b361db88770e862aca143c0050286003405083d1050e3c2c5894287800a07240a18c6f17a6209c1a54239801a0ecc1e88c7d200e31a20a1c43b0109027604d809d0e2100160e48005010a050c0bbc4471705050e002811d1da61d7478288eb17ee050c11d8239160a31f462281851782143c82e414391d62fdc25e8c7916ee08cc58240118de62dba002c0050e5a1ce43ad8ed30285001625c84bb00223b4c216800502ed07062238aea82ef0b345d2859d173500463ae8f050022050e42588eb010a050c0bb823b088e2dba0bbc233180d050e1a582cd15d500463ae8f0506961d9437f80111646143408f8af0802301040e0875d1e0a1d9437f801117be145408f401191d608ec606859d08b500361438349007a12e425b82ef078600340a184ad0ee61ddc3ad87331da61cd419a8365072e327c0088cc882870f141cb82cd069202142eb8b8907c60dd457784a316de2e945758177174211948b5400d850e0d241e182cd077200345d08ba50e6a115c396400d850e0d241e1803d097a12e425d84b7095a1dcc3bd87770e721b7c3998b0b09aa0d44006814289470e2c1e2839707c611947f1445b869623ac58c823b1805115e39c834b11d62bac11d8b6e87730d242838287007a0d9c42c8336872f0a1c1dc84571ebe3c4439683490b8a0e5a22bc3b9069212e425b8caf095a1ddc39985c517990f1625c84b7078a115c4ef43c586920cc41e2845b08ae12f425b89d8878b12dc1e28457139d116e1d083d688af0b340e143b986920a1c1dc83c3195d0f161a48287078a0f0c66b439797b21bac5e64349839222c414342ef850e2f641348cd6859b111c04241258b8604945a24287810a0a1c2238b2e850f0214143872d0eb63b4c21d8b54850f07245a3804116b216745af41c9888602120e0c36710b216fa042c1c9050e02140e0843916a907060e4828703822cbc16684b91dca1d9437f85df16690a1e0428efd097610e41778397069233146648cc117a60a1c8448ca911a21bda1a4c2cd22ae1d9437f834917ca4224671434986920b321cbc2ef010a10e40e08efd059a12e425d8ba517422e545cd85b9050e2ecc5c7835f17110bbe042843903820b3425c84b705de2e5422b8b9a85df0bbc1cb808508720b3425c84b717a62f6422bd1570ebe1dd42574397810a10e4166845719920e5c6604457807e23521cbc10b010a10e402682cd050e0d240938ca8869312e42cf42ef810a0b3425c915f0b3e2c8a0e0c445010b021425182cd08ae00dc1a4839708b60bbc2538cb7076a0702253c04b024d116e22b8085006e0d2425183970096335c0e78127195d0706166851103810e5e22b8085006e0b3425584db0ab23c443ad856322ae0e5c1d984a71dee1cdc37f85df17c90e5e1a482cd097a12e42d782ef1992221c22d8cb7076a458c1cb8aab1852156c8b045af99ae33040e78887195d136e22b8085006e0b3437b85df09b5158e1668c9505de327a26dc2cd17b20bbc5f244ab859a2e6c1778ba488af12e425b8c7308ae1dcc257445798e612e425b84af0ef21ed4166875b22ae31bc39c81c9168e31f4639828718d20f440428457110e319222bc4bd097601641a884db0f99021625181c9010a2d1c63e8c73160a0a1c40f8c68850f0eec22b414d80c2017c23040858ac6128c0a8808519ae2c642558b9b17b2010c0e78caf01420a1c0db81b9029a0842255ccd7094601040e7881f195d02162b182cd095601041778b23059a010417784a30b5e338c11d8c0d027614440428c9f11d61d0437f811f17c90216042844a8b5f0114166804105de05443e88c9f07160194047817f032206840ce83e118b600b43d7811519921b2400885ae8957128c2b1860d17ca2dac57884ab0dae018c3b98065175e1ce44758bc68c1b0b3402182ef174a09c459145af876a32da2b1c1c90692010c59a44a3894604340e4889c89470724251856285df144417744a3806e128a255c3c10955158e0868b468ab30da41a58f1d0ac5129e16685111e2e1ccc3bb81cf095633046578c9506ea0042251c10d06930b3428881c916be2d64177c3c10383070425542d996320f0459142138142027c45541bb83761d920e7c8770e863f7a0e4c1c9059a224c01e850b078a3c5c399877705b10726407843911ee224c16681c91952455c3af8775116632ba0e4c80f11260d2416684b9097612dc1e7835f039e07241778213155a0f1c660859f22b9084e8c284a70426455c3af877505b322cc478421388d611a464788eb17fe084c16c8cc50a3214b4306864b0ab216bc25142d9897a12ec290905f06a22c4c029811105b10bbe23284fd097a12ec561835f015e129c17784bb13b90bbe1e78edf040211140de41c9879e12f425c84bb096e07245558acf157e0ff42bb8ad083930f3c1af8465161a12e425b8ab114d20f1c2348ad908d6261c64a81c9039f1cf43b0826922ae2f4a0e4c2ef0392073c33384bb11d6) (ReplayFast.packedGroup 6 0x2472092c3ff024908de1fa8597021a0ffc2c7823f052613dc089867b017208d40a8874b024a29ec5ba8237003a0a9415489a7055a2c0486c423785ca213a0a3c57b0d0214ec14887f5145a3b5c00e4125876604348c2859707ca097c86c801710121f1a077c46b010b3cbc463406d93c642a2027c47d0526013c036809b010a0324077828f0b661a842d681250cf2051c11b8a3505fe0c5a11bc28f0d4216cc077829300da02142d6804f01360494189893c828f16cc35085e9069e1144118808a824b0e342d2822f048503be03682930fdd026e026837f024e031c23c809b064902161c582ee80db021403680ee810b18d4042406d824a08dc0364125809e16cc04285ad024a022c35085e907a217c42f685cd14590496147831305c503be03688c6810b013c1ea85b30b5a0214077823100d903be28e86a102a2022c30d88c705fe147435081510c5e0492042c3d50b660fcc1e884050a3a0a3c2d686a1052608f431e860b10c60274138859105ae03bc0a382c9035a00842ec918c80cf019c526406d8b6616b42da804f07aa0f442028151051e08cc03685e90be217b431582e309020c4c042822d024b20b4516408590b624f4828406d85261e340428015003e008406180e71f72109a034c6930fb1013e008829301cd004602782930fde11f4027847908d23cbc14985c1066a1a8424e88c7189e449c00882930192231c31a82c7051e0c4c8dd8a2c809f12041f98405128a007c0a8806900da0f7c027406d88d201a4092863507aa0fcc1e88405128a0084350833d21c6109c32385a7145901a6092863507aa0fcc1e88405128a01a40368021003e1a8417b846921c60e4421385a7026d0e4614984be824b10141f985cf0526231c09284751fc50dbe2d6816a86d3159c1e8876686c734041338cf286771a0419d80bb2309017e02f83ec86af2fec0a18fef00be12fa1aac2c922fe213a07ac16b0c961872062c0c501e900d601a8d0686a3360c6e78cf11902370a1a5cc811c650d264d9901d14590b7616e814085df0114177432b9e0e235a172ca11090d073e0e78437004e033409742d9909e216c16bc09f20150b362a98f650cbd0ae608682b8857b217442b42b981720ae42f4830304be044c08286908577071424342b3916a0862157c4d3041108e60c785b700a1085e2a884288383117434240cd84fa093a00cc5f300321a7406681c084071f2c86841c19fee0aec0e140cd80321a747fb80cd224a2eb2066c0190d3a3fdc15d87952346172410b9009019a147c0ed887b0b3617a42eb86b90cfe0acc0fe811515c20ba411e828f047e215462783d5080a0ecc0e0910510be19cc1b6821f170237ba0e0d10512ae217c3398a77006e0ce466d873304060eac54c40198032042e22381c28033006414a80c10176402410b83d1047209f413d810b03723c8409581b704220f7c434410b80320a541e8823904f609f480484cf0382030405d85c9042e042c125870109fe17a405f85c9055e107c32f8357090d0abe10b839106ea2232085d1a3201200641e88239052a09f406085e9017e172410b85d7224a0acc1578021021630e41748291057a119c44a912311e6297452742bda24225040918a4484730a5426785c9042e214c15d87950b2a0fda00cd009017e172410b823910a63fdc5fe801900960a548d1827b049613fc89282b1187208fc4468355084108e680485c90576468c11c809f17fa093c00c827b056a426415c82e48473133c80485c904721b9a143c0d5057908e62e4871315f9084e13780230bf9073e13f90cc83933dcc8d187950f9507067fb8850800b00143774177800a1ad20b3c1fd037a29940ef87cb1eed051634d8642828701847f7410b82e20e72042c28f1049004617f82fb0bb1003e22e8384800b003c002837b010a003628b852b0c660e4a002c005178e001464a8005010a042c002800f193e003477e8c65078202142e2872d0eb63b4c11c400f800a00340428011001e1984632400f800a004464d800f02ce2f1a008c1770286004400780850382072462b8cc5028a111c5d041c98382050c0b3800e838305dc0a1800f010a2f7c5e982d7088e2daa0bbc011001e01cc1958242828702140e48143087631ba0a1c1c918f2003c5e085090022311408f8085039205da08fc18506c5004600780850022072463c8bc1088e2e0c0a18c6f1da61d94047c6ff2111004604284470022334c5d0808f08763312047c00f006e3b4c3b087330b3a338a008c085088e003c0a1808f05ae0042047c00f06da00345e98cc9059a0974654876d1845003e109808f0a0e003c578811f0dfa1b7416c85c4823f021408f81c0801f023c1098005010a003c0e78239888e2e220e7c08f000a084c0078bc7010a124c37b875b1da6042e21d8c8e801f00341c5810b013a0544022808500ca08e409282870e8a00b40bf81150876003c0208349179a073c5f2400f801a05440228b6b001e2e521a4c50720b9023e1098005001a326c58f8bdf06ea019408580450a2a1d140478151013a2e840bf802d022a4172109c005001a02141a4844318ca2f041c5806504261d143a68b830dfe124c63c4349810a110c5824335813a0a1a177c09d018d0b5e79687be850f042c0a8812506f20114143423981422082109c00d021605440928045042608e4143c16d204e)) (q (ReplayFast.packedGroup 6 0x3d649d8303117e3d342ed40eb89da13941c940b79eb60cca00dc5b3016e11e405b854f0702108409291850a320d0400d8017002a03ac1b091cb0c6e18b407a40eb88d202da063c717142e377412d8de0816f0e0428c8efd22ea02dc1a08017051a094c12f40b7981614641c08341002e108420d83930a5614a485d9175059a197c1d784d11e6502961d7849b093e029204dcd9f1b4a174c6ba40919c8e0eec71a402f805e3a3a047c6390d4d01de2d48ecc80930dfc22287c523460134008810d01361a24063820103fa0cec4dc40339d663b241b58d58805f0c3c6f3401186e2110c0198445009238142808011066a00bc03b8ddd027a342203bc9750db63472017c0771c8d00461b88049087200cc00884651e5e39441978ec9069e356471d84431d9611146f485df0dee3bd437982cb005e3814271836101d611e477584e706be0fa426883ff09a61a14839800714320b147ac401186e201244538371009200cc21c8e3b065e3b2414983551ab20eac2228de921121bf42d88e0509d614040268011011e027c12c8e66811f113c09f811502fe1fa40164049888a10e401980910092370c1af8ebb077a015e0e181fa8093024421c803306e2110c22280491e5e0d3c6788351011e377468e8e471bfa16e41068057021e047419380930d621612047c371088a00cc221809100920d3c21c832f06a233c418a80b7064a0eac1ec835f0696024c245808f073102de0198443077a0d7c1a54049888a10e4019844300920d442218371006610e40488445089a0124678846b08ca082c1af834b01260ef4245837702b606ec08e8a19025a2a144b886c700fa02da1bbc48b077a024c2dc842b0ebe1d1c1cc83d923090d2e1a58ec2841734246b0811d0b7210bc3b286df0b55043e1af8e3280930dc422f844d065e111404880330886418c024806506aa13ac3e081bb021e360c6ee803903f60ef41af834a8377373c0fd83bd06be3b0a087c5d30b7237bc6b6803b03761bdc3ad842f08560454245802d069602a408741bb80761df2048c43900660dc42218dc71c7e3b3c76385b9088a37b408e8091089a06ec2174091823a0c9c71f803b04163cbc1a78e531aba015c2ef86f70eb602443548ee51cd6024c2448b9f1d7d00ce019833582220d52019c443087200cc133838306ee39041af83ab1c6a0f6419a4377806601341c8810d17fa0dda1c8c35f087200cc133838306e23814280844507560f6419a8d150db6375a1c1c04d021a2ff41308e06866b0eec1cb407792ea056a019c33507060dc42228cf1065e10e4221835f07560f6401983910736056c08e81fb14320edc049848b025a22a454282690d8e222468f8077016d0ede1348e3487370e5c134850b0da2375a1c8c391072e35ea1c8c3911b7a340c6e690a5011f023c3a64391872e174c1c84397891642943a48777096100ce6788033064e09a42828e3d1bb234647208e2f023a16e42ae8093167a1d243b0842f089a3cbc6fc820d0fad0cd621c83351b7e09a471b433588720e5c19a835f04d238b219ac371088610e42228383065e0cd41cb80930aba140c67883ab07b20e6c3a687491e221b343bb879f016e12cc07884c70842166c2bc43ab86e200bc8c2439784ce35f21c1c43907060e5c1dd83c706be36d21cbcdbf077e0d7c75c4383888611141c183bb078e0e441cb85d306be35ea1cbc35f1b790e461af8d688707110c2228033077e09a41af8e2e806733f46b58dc9006635fa1aac37106e611ac1a7d06309c641aa19ace3904d23702197c3710a3214ac4048393002a11a482a43259da2174c6f743159ab234242e98d6085ef1afc07f8fab0c050bbe18a82f71aea04441ea838305dd0bde088838305ee0f5417742f788720ab418a8d9f0ba6110c17b43158872110c18a82f7055a2d341348e14862b0ab47478443061f0bdc2e98e1885ef386c1338e9885d70c1c12a42e586ce4622156cde704ce374a154c0a107aa0134793429982120bba14bc5b3131100f601e8037008633ca138c37b131107fe0a885e70bee162208bc1170bd20ba40d5c1510289045e0d5811705d209c414a84cf2012275c0ff427182a21a7432e80072012191400c88c5045a0b820ffcc39163607540f28ee10532468a0d5c11705d206ac80489d6835707fc807815110f206ac0e1411785d2045c49d423792621fb211ac16503e201f419741fb846e1ba40fd847b124507ee11a81fb13963e9423b89c0846f0ba411a82ed05e226dc49189a7046e11ec4e742378172238411b89d1229626f43bf8ee3061e3d1c11282451eae266a11bc23501722384349828f13360354212877f137a3d1c32641fb846a08dc17881fb124508de11a82372246273a11bc235046e2704238892304e20a4c51088e084e308d4238892305e21a4c0f9831d046e270459589d0846f08d423689cf08e6016c4914235846e0ba48908234846f08dc491823504e226dc175912084e3274c4de8297134d08de11a82370172131c23f8420846f08d443a85b313a6275418a89a6846b274c23c89ce83f711d44e982ed136e269c30a88151379051e4a58ffe803b123400e412585260494086859904bd049611f829309ee04342c783ff0b2e0fd411a8237024a02e40fd857b0a760a4c0a390c3146e43ec51c4147817207ec149815106aa0b2430c8147100a) (ReplayFast.packedGroup 6 0x4ce13f868a81eb160c3b840f3989e1fbc0be855e816f043412f40a59a22099c6a2400d871216cc079800d02660fc414b852d014a145c31990bb01d610ec22184d109a6085c07a80b7132240e41d8847b07ae111c2328f2501b615840be81391f1e0e640a04139847e18cc07980b709a6111c792847b01ea247c42d40b7827203cc2688133052e14b42d985170c6642ec075843b0886003429e828b03be17d405b84a102eb0f4412f41398a2e18cc07984d1042e16cc27785f9017e0f1207ac5170c6616cc0068133052e14a485d80eb088603d411f853d163503d614b852d0c6616cc27780eb02a2145c07a88af206e0bcc0ee8f6f0bf103d607985b30c6613bc14e90050bf103ce3198517052e10ec2d98271088e02940a880eb047e090407990bb088604e409e8051086a25ac07a82910bea27a209cc5170c6602940a885b304e210ec0758447047e090407990bb001a0eac20f40f383ca171c079848681eb03d405782410b6602940a8800d0876110c1eb841f04e20f9c28b8633217604f414b8529088e14b411f80510dca10d40b68f77027103d621d85b304e218cc05281510a2e03ac07a80cf048208e40eb848701e605e40ba841f0b6609c4319844702a2145c85d8443001a0eac1d28816847303d4067823f0b6602940eb841f0b6618cc00682710876110c28b90bb052e14b42238f7701d613bc19a8151074a0eac11c816d027325bc09c884f0c6616cc13880a50bae14ec09982cd05460a8207ac69301e90a8687780df228e25f207ac1d70b660294099841f052e14a421d85b304e218cc223852d088602940a8800d074a0b3407680f5047e09041e880510dca10d40b6896f1eee04e415182a083af10ec2d982710c66111c05281510a2e42ec075841f07da075c0f280f3225e1f9a099c5b3014a0a5207ac00d052e16cc138852d08860ecc1e88241047e08346ba8d891b321fcc3ec86ae807f00fc6ea40a587120434006829304e2145c31983f5051a45ec075823f017214ec20587e70faa10ec221844701e60f5c0ee856f15460bdc423400d847e0e2405282930c660a5c05c852d0a52110c1f48133001a0ffc05f84fb200a104c17080f503f500363198389001a0a5c29384f301d6029414983e9026610ec05c84430a2e47343f387d501e624ec0ee83330e0e3cfc45f81fa87d34494052810d05260e2431982970a4e0a34075852915a6111c1f48f3310cd0fa615f85270a5218a412f40a58b6621ac1c48633052e145c29380eb0a5a003421084d1042e0fa460582cd132202921f4c389001a197c60541dba012076a106c20d1a1d069e0fc8e27034e1ff21f2c69b0bd6190a109ccdf04250f7e032849c878b268c32489b2878722ec20f416782a6059a0f1c13b015e070a055c0a301560fb20ecc45503c607621e0c19d0a92219216bc10905ad0eee29e841a815329945f98edf01521fac0d484f90f490ee63f787e2876f0b240ae43ab87a20fb21d3c6050ba90e8e02d8a9c829f05440c8819d0112021c22a814f0fe216da1cdd18110710e662b684e0872f15bc86c805e8727143c8844391937e21b44d94387940a0c947d28a0a870702e449d43818172247a1bdc5d11b9508b6771829d218a08b476a865109290dde2fa865a8603054c18081c886e3110c0f0419593c20652073c0e7088e0424015419599fa24246ae4143832a050c12e82691b250d8e11b86bf119a1a6414342a1854243ba1afc3d50091080e17e8202801f0dd400743558cde10021a8c0370e5d0cd63ef833486670754199414b83be052a013c017004d00e62628038819b028c06642718a5609c201ac043006905560ef81548207077c081434f8662194a1a5c38b0df50d16340864e8677006c7e5433585f2184a199c1e50de9052e0e9814a82ab074c0aa410383a6040a10ac21506890b7e14e82de865f42a47778a62810b41ac0424325864a25da193c0bf03f50c960fd80bf022e44844b940578092111402b4315888600aa187c09f21b50c361b182650c75009e013809f0b790bae36786651f69053644789468007011416b814d0005096e447894283cf0c34367415d940e24fa0a1cdc704b639aa059c6070a9a162a04bc03d13d634440188d76807709041758097022220a40cc838b22b2449c11e8063028615042238445007610f423c81510a3a1e4c3c6805f152a05743f2868d146a213c3d6880d128e02cc5ad415d874621f204bc11102a208f4175838b22b2018c032824103ce017c0458445231e00ec18783150ad60e8c171914908f2057404b431584820bac1c5811122b205440f38445231e0194031808b047a1f8438d84ff0fca297c152843d126d0c3e0a883a707421f8438d84210d461f9201dc30f1b5600ec710430f8086155a0c6c18d02850bae262803919e20bac187848108861e342348479070e0aec16481c313650c3e1208cf085d708f46784039911635dc01c8dd4841b099c69d420b8c161b920ddc36d006e14343828ef50dba1e5c19b857719b1062e0c58424836f030402841458ada0baa016c5e90289000e0a88f79013e06dc0dc8675005a0ca413e800282b7056c44d8e4282b7099c430413f8de237ba02fc06500bd04f620f8421074a0fb2087c52b021d04b63ca8800824b28fc2418a4e822b0434073410f86f63baa020c04314cd00fe020803f199d)))) (q (q (ReplayFast.packedGroup 6 0x196c089401781e20894174828d020a092400b829f161e093457682e9021a2fec121800d059104365fd801f00ba0ba44f780ab088a0eea082c225053e05c461582050d02041400b8549161d04166158681044a05c416f829f10ca04340a440fd906611ec51840e5804603f408289a5020a03c4419822505d23e0c0b880e5054e289a082c0f105d208940828111022e044e7718a78822303c411282e90d050416078822505d2131c0b88c2b05be1a0407b8149020a043612a80eb048504160788c2b0d020ba426380f7102201741468aed003e041409e40f785d203c4112829f00ba30ac340828d15da022407b8865090a04f2072c9ff0f96039443240fd8d6627b4310899880bb03c4174805d0222048c086828f13da0a3c0fc817109e21e1408986d300e603f4067820313310436091810d051e27f2091c111021a017417481f7024601cc77486d30f0a04940cac1530391049627889c282470ba402e80f102e227fc4d2811382e227fc85a89c920e226ea088c29301e223bc47f890b082a237a086c47b00bb04347a8828f0d660a4c467805d0586259c05a828680bb0a4c46781f7021a3d44078828f0d660b2c17483fd1076161c06a85b30526166c05a8ff30d9e3d1c3a88f6b04ea3f5410d805d0a4a088c1228ef50f2e090c1dc866d20962132086c409090e11ac086811107e63d42088c46b021a0ff44b382c301e20ba457686b30526233c143846b052602d4467410d88d60a4c46780f105d22bb43598f89043620ec79a870f0f0e1b542788afb12ce102405a8f50820b3cbc1b085331f7d03c64b1883d0c4226a205cc0d501ae27ea04dc37d106e231a028cac7036216da017c37d02d611741ef402b945a0d5418840258a260e4a00dc01b000e03c200dc0f10bd200ac0288025020a1fdc2eb809b02220a4c08280f100a2006c01280b913162b6c0918ad5021a00bc45f409b8222041404d83fb00a2009405c82930aee0b9c0924111a24204160788051017202a608b881a81370444015802501720a4c89080a901360c945438105156d044605c8051060603c415c80250462201a015c0f1017200ac08b8051224e206a015d12101e204440ca811307ea101c0788051004a044405c802b06060ae4243909f106e1f520cac0f107ea101c028801b004a02e40ca819b090e04341eb8847038e10cc7b241c787ae426c423419ba24e03c20cac7ad115a103401641138bd200aa078c0511366044c08680511ece28b2071c9b3035a28b205bc037067102a600d80a88137448455a4051a24a0142040c57709990146012805113ca014405c802514d6020404d828d1146267a04dc05103ad020602881d70aee020434c828d00a202e44968e270efe09847a381fb133e0fd47ff89da810300944f28051821a42c2017c0b907520c0c15c8231213d006e2228443005e006c1ea81c31675006e1bf801b005f044418a401b804a461407183d90036044405c80f100920044221844519e200bc243879307da090c2dd8b4f03661cac1ee884c805f0a34024805108d210e4017838121620e0a017c049022211146788443002200948c283d9003603c401782ad013602041e381fb108e2fcc0d6883081033a447408ac107ba34da028c011004a02e40bd846910dd00962328195016e02040868411081604440128949070a1f1a012c4790816104422284430336009405b808100a20a34086811101722d3c41882c90c82206a0cdc411016e01441ff85cf059d00960ca8051021a10441ff840b004a0e141ad835d09c600541a08d9c804b02040888051016e009422280810222014405b8025032a2b04086844308720ab404d83c7005d065623c80b90816065419282f103f602fc55e41958172102c192808100a20a3408683ff0526211c122819b032a07d20cdca09154e2aec0f98896832b1c7c5958f4714163ffc5544105965607d205bc051051a043420883ff081602e423c80eb016e22e4789801f04a6041441c8846820b104423c80eb08160ffc10380b70f46071c00d91b6816f102c00d8081021a0ffc08880b70f8e1adc0cd40b78816006c0408051021a044405b8ce50fe609a441540b7882211e4006840b01d6006c0408051051a043408880b922fe20e40cd91ab04a10206205841100a20a3404089f907fe2a042c380dd016e0a4c1938530816f0a4c544869701720c940f98891110a09dc6048a5b04363d445178ee307ca29ea054c10d117d0206040810d07fe102c3e386b7016d0206054810d0222102c208801b08f2014405c8243010221c44194081888a0ab42218293010102a62058411088a110c23c8051021a02e4149883d055a020621c802f01360efc29883c704e23a22028c28d08220a8408681110056102c22183ff0bae18d414b8231020a1f1c0ca823f0242111c17480f1220a025c02880a90546119414582d102460202151c0b9052625a449091390f750a5e17480b905260c944fc8a8115120a5c54581f303ea113463687270e3e180438e8f471faa1e4479a42a188ca04440868411005608fc221815909a20a3410383ff1086041423185e0852f02e41928a8302462a2c17f8a2e85171adc1c281b284e31a7c27e83ff081644ac32b41a780fa069a11cc153022d000e0848002842f0e9c7bd41d78526279a0bec5b50d4d05e66af83c71ab504e6043821504bd) (q (ReplayFast.packedGroup 6 0x24c79d82fd02a607f439180131e32068c38c824314c2058410d82d481272a841d1896c8113385c6668e78810b11e4042912713920c5c51a4087a24e17c451a408585d2449c8908a9c80e70ba408b82391ee5018e00d8a9f138a29d402fd0170032001a029c01b084100ee00682428073099c1328dae803f007c419402d821200b2017c093023a2944581402b8716004e0098233005600540a8803902e23efc04c8f830ce2097c017819d0076073c0b983c08077097c0b88ee3007603347b2831b230900ee12f8ee3132d00e600985b504be00ac14780390322067423581d88073004c015828f0b66097c149803b07e6053a017c02b002604e400981c316a1004e1af8013005e0a4c0a8823300563efc02285b3024e208c0b8860f1f0603f40ce809d01863f9c09640138526004c016c09d2015004e14980af005a00540398013009e25f4877806d0521004e01581fd005e0a4c07e82bf0592172401c8679203a004c0ef81be80730a4c07e82c9057e00ac0fe81ff0b6a05ac18481be805f01141498bfd07e600e2016c02b005a0a4c07e81c905b100b6423828f005a0fcc0158293029d00b6015819d002a46142c6802f00560544029802d0112211c05582ef02da017c1f38d9d03f5017e1f68141108e06d45cf40538056211c029808509da017c0ee81e50b6d017e2a4919a80a711ac015403980560a4c147814e805f2064015402d852603f40158087042a211a015c293005603f412f8293005603f47f7828f17f600542b78397117a4612015c293005600e4039801517f62b1c119802d005e0b24147805304be093c2b790c1088610ec81c87c70e1a0e6a029c293005600e4039801517f62b1c119802d005e0a3c0a880af008a0d8c4178486807300b41498073002a2fec5638233005600bc16485c9090e3e2415a887300560a4c5fd885b109e3c2c1d985b3158e455400a84870bae123c221843b065617ec6368aa10ff21a1c464402f851e0a4401784871f12216c15884f5233500be149802e805b00ac149828f002a01cc15f8291005a00be49788ad065e43c2016c293051e2fec16c839510b500ae02782930b6600ec1d986a10c320a3c5fd802b232a0dcc032915b005e220410c8bf10a3e00e4882859b1b1e21342a28c590f3900ae1498233016616cc01d828f158e2fec0a8802d0b5a017c02980f7088611141e7833f0c0a218c12782c913660ac40d6802a80bf1a840a8838d237e1e342f885ed06aa10da029c28f0b6600ec1d982330b36230c6c78169109a06cc1b387028077005414991850b8200ec85180f709ca146c2348679088a120421c82bb1e1a2fec02f83af152a2cda01dc481002a1a840279185052600ec882828f04662fec2e086190b36014c03180ad0dae02f46c78169109a148c2a2879d0dba0d3a05ec88105c60e341db40ad8b360e5c0328d8f036605a4172884c80c7014c00a804f230a0a4c1478233158e2fec039806322b20e5c12f406380c617c416440638d42013c14985c1015a18ac171888100c615048df912903ba075484c8f670721018e3d6829300c502b631e860b0f5a018e40680630da61e1422c4063816a03e2029c04f109d005623d80630526103c029840907fa0ee400a87c70d6e097a00ac4090526103c1dc8015051e134c23c83251ea20e6c1c3813501aa07c422384e90d9e02b40c08177034a06f40fd40ad864a3d4409a81f101aa061c1788165155d005600a80638526103c20483b9109d0056149840f0b662fec0298409002a0ee405e80ad0f1a20e403186110f8d02b6149840f0d4a005405e8409077216b42d98053005e02b205ec3fd08121adc05e80150526103c02983b905921f1c0ae40bd802a1a94149840f051e2fec22084d30812054406282110b5a02f40a586d9058220a205ec293081e16cc8ac80650812031400a8053015b11e4031c05d10722d2409040158526103c1478bfb0882134c2048151002a45640c680c500c608444e6825f01230c1422a40158d4a0a4c207828f17f6014c20483fd002a235c04886b70f8e16b4440838d059245fa048c293081e005446b825e802b0a4c20785b300a614741478bfb0882134c20483fd02a20054115806103da0aac7c486891522112c2aa80bd0159014e207840907fa0a4c22285b32146015c221804905de1404272847b08f23c345fd823300a60eb48cd81050596166c4268169018e050c29186091dea1bdc3cb84930a8a187c0484105859224ea07ec35702a60634083900a8007000c073824281ef1a8482c402384f607aa00bc01701f9007e00d801700ba0a5200bc0230482008c07580f104de03941748017003e259c08680f1044a0ba4771401f844a05c4615881105be1a0412a901a802f03c411282e900460a34576826f00ba007c124801720aa0f0a011c0f1044a0ba412182e901e20444112829f04de039401180f710ca259c7718255020903de146826f00462fec00b80f6822303c411282e9048603c4112824d05d20a7c13780e5004621944b381110c8a0dda082c2e901e209bc0118105022604442fa90748227089414f828d04863fbc0238ae713ad043617480f104de005c011822501d6003412a82c904be043402586790a5d044607882e904de008c0828882802f0ba4078802301ca03f4082828d044a2fec00b867b04860034086c0f105d2) (ReplayFast.packedGroup 6 0xca024c5790f3e3c4458184391c71009600785b30092390c21880248093009402482670b6608f468d8037051e003c1d9859b043e12442ad8188804b16cc0124049801e0f5c1478048801f16cc019800f009a114c10f820e801f16cc00780259d5a099c711400f806616cc882802501ce08f401a800f051e0fe41b2806f1866390a037c59b043e099c35b84910306156c2b98336806716cc0ad400f8b66003c14780330f8a01bc03b407fa24e26ca03bc1fb00670094019800f0b36018c2d9821500ee0c940ad807304ce346c03e80bc80ef0a3c00785b30b5215bc10f406f8b5201262b780ee806708f4012400f804a08f42d9800f1c86110c2228ed1009237ba007c00f0b6600946af859b00c60ba437091210066044c03e832505fa28da019c5b307fa11941ae818702b5003e2d9859b00c600cc03786e107c6003c09091850d4a0da2037c5b3088611146f785b31c863b44024c5d308723b22019c5b30b36018c01986e1009201da019c5b31d8200440e68eac804b16cc2cd806f0056231c0448063004a00cc6e580491d5a1b843ee88c0806700942cd808900c600ac463806f0b6616a40198aef00fe204a019c0250b660aa41bd40258b6600ac0bc806f0112166c031809b1abe02bc09080110886111421c8e43006637bc012811e82f300ac03785b302f2166c04488c70b522bbc312806282f3068c03785b30056022404d8f31078e05e4221833b1c7a37ac20b81a08347140403783c70b6600ac04d81a3088a05e419d8e3d034237aa0d1c5b300de16a4044802b118e2bbc2cd80630b66189204dce95078e3a42044c37f01120fe4037809b00fd03be2d9884c811301bc2d9812080df00ac0448365118e015c2d9806f07fa173c0bd406f81120d948c285b3051e022402b80ef00de05ee37082670b9501be1928365118e081c037853706c218540bd821902b6068c18986ab10b6061440540ef851e022407781d78b1a16cc02b86e10b96075c0a985c707da09742b7866283af1f1442040ef81120d9407740898112015c2d981d903ae36046668dac83b316cc7568ccd1c85075e147808900ae16cc0eb82691c45075e04b85b3220a166c13483370e62098c3d08e0b0ade38c42ae8578811301cc3e2805d00ae16cc0278abd0112075c17880850649075e23f883880ff166c03f806300560a3c2d980490dc216a42b7893c80ff16cc0158243051e012403f85b507f2061c03989f50d6e07bc10c822f00960b6c15f834880ff01fc2d488c0839b0ed476641c7809a114a03bc5a906f601dc1de8ec0832317fc08c81cd0421032e22980ca812307740484151832205420e0c2fb03fd06fe0a98f72836f0194101416b838205aa0d4c3750ae106860c2905c832719e41a2405f82a6075a01fc365007e449c10a81a103260bf4174847b03fa054c148869310320f843aa805302d206fc00381b70f2a06a417c82310bae05cc0fa83590686287402f87c30f0e1dac0e38425143d00fe10a815303b200fc1ea81c2807f0d9401f41d986ca085423d805304620be423d8365042a120435381a102a606dc10a8093032611ec0b482b301da165c0cf84c103b2152c1cc88bb06b213d4342421582a6070c0398214843316d41b7421585fa038c1e54211a34e132a0dec7c9022d029e05381bc84130bd40424207851e41ea01fc47b00a500d60208035007d017e77d8623149d006e00d805e840b006c2ee405180360142079c01b01e505460a883c08407006c8ad41ff82a208b20fac15112dd07ae00d830e81fb006c07e40678036019a00cc01b003107a600d82ae803b054400e41e582a207a20c6c01b0319077e00d8282813b006c04e41db80362a3a0ecc1510739075e0a8896a839f05441a341c980361d4a0e3c01b056d06f600d8710836b006c32c41b38036089a0d8c01b160d068e00d855e833b006c142419b82a225520c3c01b0fdd036e00d80da80d7006c03541818036240a0bbc1510fc105ce0a8871482e3006c466416f82a208420b6c15102dd05a600d841e82bb006c104414f803623b20a5c01b11f1052600d88ee8287006c47941418036232a09fc01b120104f60a884fe8273006c46d4135803623a2096c01b1229049e00d88d8824b006c48541238036241a089c01b121d044600d88f4821b006c46e4109803623f2083c01b1235041600d88e481ef006c48c40cd8036238a064c01b11cd031e00d841a818b006c20e40c38036245a05ec01b122502e64d983c50cb902ce3ab856910a102b67c48541090d024e00d829480c70174031407390f6191c04981db1e7e1924003869d099e0a4c0a885b3051e324c064801900e608f411880e7015a146c11d8538815b16cc2cd91050ce6217c15e80e106a204fc10f8b81023639ba039c293012603240ed887b0c920a3c649802b00e6216a049c4050b660fcc14783b307aa21ec18980930b9e02b40098242815b01742d9823d0ce6217c1b6821f0d0e390a049c87b051e16cc189900903b6001c02e8151012608cc2c588c4815708f40094099847a00aa049c5b3127902160b8802b13fd017602e8a351d36289a02ec08500ba0a4c04983fd051e026420487db11be02e43ec8693138d026614783fd010a017414980bf0812242c5508a8d01721a4c05a87d88127024c4e1808500ba4482049d125010a01742d98aa1153a))) (q (q (ReplayFast.packedGroup 6 0x3e2d9828f006600f4008840f0812004c02e800f00620094409802309a61114418863f200a267a012c011081e01740098409007a00cc2d980b500ae2122011c031048a204c01784d30886111441882e90db2130c59b400f8022102423d804f00e602bc207805d002600cc147800f0b6600ac011802f142a288449c40238b66003c0088013081e0174204802b015e00cc14782e9118e086c01180d503ce2bea011c04f00e628545108040802300cc008828f0046101402f804d015e01cc02780250132231c10d80671426285402d804080cf2bec36786d31e8e1e1479a84f115950136026825e80bf01340198011051e0ba4012825e809b01341c58022809b008c202803300220a3c2da804d062641843e28187043206b401282e9118e08bc16d8328804b44845078024809b008c1bf828f0ade10140198011009a035c06a87c714050136011837f012e0a3c2b78245080a0d9401981f700221f1c02680fb007a003c2cd826504d638ac3658e24809b1b3c3698f470f0a13c43fd402f81aa2bec17587d8804700f400885b300ba02ac8c28023127a0f545a740238156017401e803300220a3c2d982450046033c0ce88c705d24484012804d109211143db805e80470914055805d007a00cc008828f0b5a16d400785b30046074c0ee809104ae1154162805f05d2231c10d802f08b21dfc7a38279057e112408a8842805f07dc507802f01f61b3c7a382732012284a017ca0f015e00ba02fc0ab00ba00cc008828f001e44845078025005f0c344ce89d906d600ba011c2450156017401e803300220a3c00785b300ce08640119121009a212403785b3001e0a3c0088033007a01740558067004601ac8908a0f00be0d3456e405f801e0a3c008803300ba008c1229121141e009403e836b00bd01ae019912100220a3c5078025043218bc427404d941e07dc07d80690fb21b3c3328f4704ea19dc8938a12804b02bc039804f00d22b72011c011006600f402e80ab230a0ecc012802300fa353468982690d0e33ec1af8d3c804b003c02e80ab06d60c3402e800f06ce0dac055804c804702ac02e803d0b66008c1af817a8047004414785b3001e00cc01e805d0156019c00885b5051e086405582e9118e00940ea853500ba00f42d6800f0b66210c43d806b05c6181430580230622211440e406b85d201ac30f837080d726544ff89e880cf09141898855060e0c34421807d06d6110c0f0805f05d2187c3c684490521017e4279121033e283c035403d8066004414785ad0b6a0d0c01e8375106e017446382e92242017c12281db00ce06a40cf8a0f03260864189830d00fa01ae4bc802f1269019e231845d04ad017e12f803d002220dc46382e9068600cc0fb828f00e6013c02f86cf0da61d443928c1f159a3f5450a405f86be02bc1ba805d0066003c07c836d0ce500f61bc80aa8067004414785ad0b6a16cc0338033081e1024009805d0f8a00c402f806b107e0c84324803c80d701ac02f85b300661024009840f00ba019c3e28031051e16b44a48831064201be2218f7e80d700cc204806703f500ce03380330209019e019805f1d3602fc09f405f813200cc008828f001e16cc061812d026a103c20480dd00ba00ac017836b06ce0c34026c35f014900ae1308259005500ce008828f09e21dfc3c58f470e523cec174804d0132231c10d8033025a3cd409a403380e600ca026c0c9019a04e40398146807b117419e402f8b0e3f5488f8274802300bc1fc805d07fa0a3c01e804d00be284c4f280b501aa00440278add144201a44c782e905da02145364011809a00f41fe805f07f202ac02e801115ba12044c7807d0619004602681f7007a0ff402f802f016a0a3c50980d51fe601a436782e91e8e004202fc28f1d3601cc12f885510f5013601e83fd018644940a1403d807a0fcc89084f10efe1e2c7a38729009a01cc02787c5020e450c176814b024e0824084404d85d20fe402e83f3001e16cc02680ab002209ac132802a80230fe402e83f3051e16b400780ab061a097c463836d048a15bc10d8273019e0042026c3f9051e04d409c80ab006500f634c802f07f201741f9828f0b5a003c05a8b5b007a0db48908289019e0354020825f0ade00461f68011009300e46bb404185d201cc02787c5142a24e4176808513ed00f634c904901f100ce1748239037900c60ac8011169d00be1f981fb051e0fe41fe83f300ba00c40178215010a231c83d81d680630c94018912103f6045c05e832d141900c60898ab9224e288455b402f87f202aa015cf0f1a3a00446654025833a12d416e822e802b00f4020806b0005004e11e8014801f003c202800f07e600bc2cd80630056009400785b30026231c2e78d8107aa172a009c025002500be01780250026231a017c5cf046600cc2cd80630056003c1d985b31c52346c2e5832300b200c41e78e311c7a15740248e3d09ae111421c8ddb005e38e2019c02b0b66390a015c5b302b616cc1338033004a16cc133802b00e6003c1d989b3137e07ac16b86ad057e0a7475688c7051e41ec3708ccc805701cc05785b304ce009474a800f005602ec0608409118e0a3c6af805f04b239b48308395035a01340dc83f31bde06144a3804f053a05c435f86031fb608da026c0c1017604a4276879b07e6019a019c2591cd90096007802507aa) (ReplayFast.packedGroup 6 0xa40aa851d042e0f5a03fc07304de148c264406b80360004035824305fe01fa035c00d047e06ac4e4401b80ea271c00d8a7680b301ac06e40018002097c13d8072800308c40004009857e00fa000c35f011a00340408073015608cc140827b0002002c004847b0131002e42f867306da087c73682591e1d0026039827b011a0d7c119885f001a441433983b3000205fc26e8059199a0044040800b0f661cb4788870904de024c0048b6907b220da049ce331c1a1594123400180e609ec046800d04660a04055835f0102217c0008673006e216c04c8093076600348828673088e1aac78b8a930e6d024e0c281150d550006119807304f6217c42d809b06be02040498001030a1aac07980e108de20e2049c0b100e609ec11482330136025c1af808d001a02041f884030b9e24f482880f10bde178c0bb86a303ca194453c408d8462020e08a8056810302042dd8174810308cc11885bb10be097c42d80a11e4e1f1402586ab030a0654000406b80de0e84019400180020c92033c59701da0eaa016c38b005901762c9806e80af0b2401f404fa24a00fa000c001006300c402b801b00cd0006000805d009e02c4493404f925a000602d80b50aee01ac040801b00e609bc347861900b6013c39287a70b4616842be85430001013e20c82e9012a013c0a6400183ee1c9c39086d50e1603e407d800101a2034c04186bb0d7a1c2437c82470efa09b2040c05d12be02c44ac406b80ba01ac8938479131d01ae4ca80b11319017602d80b500b9017e858803e80bb01cc26383b3007a0ecc02e846701a9017602e805b03f2017c4c2811700d6449c4b283db130501ae401857700b6055c02e81f90d2a0d9406f897f09521bb40408eab094a30943bf87810396034406980010cd215fc2be876f0e9e126424b83cd0a0e036202fc3b301aa016c2bb805d00d60e3c049808d08fa26548a587810f0a1d3c02f83c8811b016c0fc819108fa2652035c0ed0b2e131c1d9809880bb15dc02e83b300b61f1405a83b3098e00cc492892d0c8e0714495806b06fe36ba035c3b3098e016c01e83310f8e0f8c6d98a1b00bf07e434a86d30f4e03ec07c85a1000214fc3d4405d8aee016c05a84a9076603ba02dc03f224a049a027c09b1dc500fe01f8477009e016c148404f809e00fc0588075144211ec4a3405b88f200fa027c03f08f200fc05c829100be013c5928148809f11dc01fc0cd007e017402d8291224e013a02ec03f00d600fc02e80cd0602023403c8062811b07f40a9808d15e6030c890403f807e03d489380cd01524482036c38b0466121c11e8f88807f03d48938291007e033407f826b00da03fc066803f04d6084406980f702fe15dc2ba84dd007e09ac06680ff22961e14369810501ee05fc01f8577042226c4068800101061aec35e8f110df22da487e81091aee0f3c6bd410986be0f4470f4105807e15dc07b847f145d03fe07b847f029103de07b810d01ee03d400d814e81ef033407a91270522150c8a385d7000d03d601f80cd136603d451a8079146a052c34a894704d62d6a07ac03f184e0fbc52180f50296035c10880cc81eb09ac01fc03f08fe033407a814b22961e143d385a10da61e043a781f9235e290c85c866b0ffe27cc4a3803f0d2a119c524816502320d0c1f7865f147a0e3c05a83c901f603e428380010f5103d600385d720120334893829101ea01cc02d9121028230ac10e40f5a24e0a440fc90a921721e0c33587bd0c460ba4893829100e60bb40548c2b032a268201fc0cd007e449c00382910bae03d40a481f921521ffc85c87830cd61ef4072862281eb449c14885430b421eac3c384f0807f26cc03a80cd0d2a052c07a82e9007e062c4a340f5829606544a38b5b03c6069a077c7c51b8d037e0498ff081b30364806839e81bb06bc0e184a1087e0f5a066c9ad14a6006c51440bf876600ca05cc47b028102c600380bf0bea1a7c05c409590fe29c2049c47f012a02fc05883d1007a024c08b809510b502c612f809580363d9203cc03f032901d606e8a9d00ea11ec4b6407580ea05fc06e8a9d08f2220a03ac075024a018c34b80cc80eb01d409288a1113e018c03c8aa10162025454b40b181ba119454e407581ba2a7403a8479154101e606e8479153901d609280630d2e02c451a812500c6106439187190ed21a5c500807500f2228444f80df05362d0c08d811d05a640cc53083d3152d02c605880d10fb1037e0b0816302ca298454b861503a1037689080df01ba24cc51a89c9038229e206fc48101bb049455090a90f161ca479d812500c61ffc07240d5898e00ca017c107005e2b7434a818a819f041c03e81f1046a1f4c56b86cf15da3e247a38d49142903360f9831d0e461b8c3d88fb2818f160407a400f801e0812047c00f011d0316007825a8187003c06f40bd801e1f3a055c00f03bd00a600780288137003c0e44099801e06d204bc00f0365024e00781b08123003c2774089801e2b4a042c00f01fd01de0078b3080e7003c049406f801e05a2035c00f135d019e007895a80bf003c088405d801e250a02bc00f1251014e00780f6809f003c52b404d801e29ba020c00f018d00f600780c48067003c0294031801e264a017c00f15bd00ae2fa82c6804b003c233859308ca05a2011c2011e49004e30a8629213d004670182611c55)) (q (ReplayFast.packedGroup 6 0x99c6898d0b1a360c6462485771739000e1c4838b00120d7c8828001000e01cc13783650016099c130910d001a000c6fa8df70a42003c3c487390e5a1e5c3d985770a8d003e1c4800906be4414000838b04860ba400383d9001e11dc01e400f8a4200dc1b283b3182e003c3dc4003a20a000412182e900e609bc1b2807f16fa1c140dd873f1c0238745bb8003006a137c007c0d700d1003688280011c52087c7118dfb02be1dc41d987630305002e882807304de00040058ead1c86395475b80431f25002e8828001001639346198dfc80170004727807304de01fc5be807b0d1e1c14361800b1c5638948c180c7006e2fd41a988d280172df477a86f712090026003807304de00041c58365061a19b43cc815b16fa1c1436e837f016e00ba003c265000209ac6fe838b015e0c34039826f06fe0e2471288b702b500160398005007e001c11f800d022a0b22002c03f000e0034002861901d6024411f825f004e09f413f80090a56003c0088055001619c40b5401180020a747c48fbb04a9003e087823f001a009c164884f04be001430c80eb0002003c14e8f89015a20d40cb867c8013001c11f800d0592111412f827d004e213c004800f847e00341648027000a18640aa818f0026247a004c29d0011002e058802701121a2a004c0071eca0b340074007800e097c00b8007003e002c0048017000e007c005800100360a6433983b302021e3c3438dba801708f4005400984ce005c0028021003e000400388b50c32007401680fd008a216c339800900ae0d9c00c801100c2017a00ec261002e00140108543003e000400388b50c32198c03788b9026211c4058801d010a0832010c007043e001c107401f800e0d7c12f4017802e00840374017800a186400b801f0a7600140318627224228ac20c805b08f6048a00fc001000e22d200bc26f01ca005a003c007003e0bf401f401f803e006a00ec03100fa014a009c619022e0252003c01d02b6007c186827d003609fc00286190002008c2438033000e05f401483030d82004c02c815c800f007400f830d02b6008c01980050c32121c0008007088617942f983d7004a3dea014c075000a150c018807d21620322011c005016200fc0118543006201f426980c91ece0602011c0b12162272200ec01f003600a400e824b06be007c00d827f000a186400083030046121c7f381cf005642dc02e813c8057039c182830b0056023a011c01f0036007407380b106be119401187c501b627240bd83f106b9007604f80050c32095427684f500720074232861709a202ca00ec0050c32007c00d803906060d7c0738137000a186400f801b00720c0c04f82550ada13d413f80010bea05f40b5801c8073007c00d802985e600fa00fc23d005200e407e8199003d00e613e802900a208f40048307060a16dc00f804522aa00e4065401f800a1864000884f02b6007c2a180851dc6031201cc27d005208f400483050b6e015c01c803b0082426c21d849e808308f4002861907e2019c036884f02b603c42a180848077110c32f83d7069601ba014c039047a09f4002861900023d9412a84ed09ea00ec00480570052110c2db8cb3056a3e24036906b117601048b682d707ad00ee00080fd088a06dc1eb88bb008100a60e9823d04fa00140048057020604bc0a885f514f20604510895e803b22ec037401b8002090a002c005003a006c12f823d0072229401d8047005211e4019403b8012015c0a282e28053007400d825f00720004002823d0052082c01d8027088e002201dc25f114a01540aa82e300ae066409581e902dd00e605180a68053007411e801b02ce419c032810b000a000400d825f003a08f4039827f0482022c014851d004e0f5c7b28f7b054a00fa014c4430051006e00e804501fa001400d8001047a00b404e800900ae082c2e486310c5601cc03c81331966226410982b0803b000400e80390076020a01cc03900090076002800104be0074121803985fe00fa00ec00d047e18dc039802704fe088400e402f807201241358e248053111402b4027858200fa002c005005200fc892803f05fa06fc4f4400580360014027899500fa041a002c04f005201cc002859701da27a4017820d00e60004186803b004e015c230804b00ed00be01480730002001445a801b047e0c3401783f1009a02f40e386e0805f0ba400d802f132901364f4830d01ce01cc00088b50b2e08048b7803f09a23c9417984230caa05aa002c02900e6000403589e9008201bc040885f061a09f407380af018245b48d181a501c605cc0d682f300e229f44ae8181068607c406b8759000a058c0264081808200a4035830d041a27a403980010176030442f803b04fa015c230807782da0252035c0b100dd018623d806f0066165c07683ab03360faa02fc8b9012900a6014805f005a01e400d405f847a00a407e800900ae17240228073000241a4659918701b6017c44c86810cf61b9452c405f80e608f401480fd00ae002483480db0032061c032806701d2018400d806f00ee45b4162815514fa033c4ae402980be00fc89289e88037006c010c0b100e9006e00d912700420bfc51a40218036008418b803e8043006c043806b047a090400d805700e600b43c9878d017e000409d81b7063e011c0cc818d087a022c010815d0a8211a42de81ed088a) (ReplayFast.packedGroup 1 0x28375071200241af910500e609bc000838b06ca000c42f80a504fa00540038d1d1a9a3e4c69240078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26895 : (runProg 6 (evenMask 217) (s26895,get4 s26895 0) p26895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u22 Z1502 22) 30) 32)
  have u26 := (R u32 (R u30 (R u22 Z1511 22) 30) 32)
  have u14 := (R u32 (R u30 (R u22 Z1514 22) 30) 32)
  have u62 := (R u32 (R u30 (R u22 Z1515 22) 30) 32)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4092,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),(R Z5472 u62 62),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2066 104),Z6272,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),(R Z7192 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4494 u29 29),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1161 88),Z5753,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6566,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3257 127),(R Z7656 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4845 u29 29),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u84 Z1440 84),Z5984,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2541,(R Z6729 u118 118),Z2541,Z2541⟩,Z3498⟩,⟨⟨Z568,Z5044,Z568,Z568⟩,⟨(R u104 Z1856 104),Z6130,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2814 63),(R Z6914 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4180 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z5518 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2082 104),Z6326,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z3092 u44 44),(R (R Z7253 u82 82) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4587 u62 62),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1265,(R Z5788 u62 62),Z1265,Z1265⟩,⟨(R Z2343 u110 110),Z6598,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3295 127),(R Z7739 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4911 u14 14),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6022 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6769,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R u108 Z611 108),(R (R Z5102 u14 14) u26 26),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1899,Z6159,Z1899,Z1899⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6978 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4374 u26 26) u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5564 u26 26),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2172 106),Z6448,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3138 63),(R (R Z7289 u82 82) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z291,(R Z4708 u62 62),Z291,Z291⟩,⟨(R (R Z1336 u82 82) u94 94),Z5824,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6659 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3355,(R Z7815 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4975 u26 26),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨Z2661,Z6842,Z2661,Z2661⟩,Z3651⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z5148 u14 14),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1941,(R Z6195 u82 82),Z1941,Z1941⟩,⟨(R u49 Z2930 49),Z7024,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4432,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z5616 u62 62),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R u108 Z2225 108),Z6492,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),Z7458,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4759 u14 14),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R Z5887 u82 82),Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R Z6702 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨Z512,Z5012,Z512,Z512⟩,⟨Z1815,(R Z6096 u118 118),Z1815,Z1815⟩,⟨(R u49 Z2712 49),(R Z6883 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3703⟩,⟨⟨(R u79 Z749 79),(R (R Z5186 u14 14) u62 62),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R Z6224 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u62 62),(R Z7080 u118 118),(R (R (R Z2991 u26 26) u42 42) u62 62),(R (R (R Z2991 u26 26) u42 42) u62 62)⟩,(R Z4002 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z810 u96 96),Z5478,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 Z2070 104),Z6284,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z3050 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4504 u29 29),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1171,Z5758,Z1171,Z1171⟩,⟨Z2295,Z6571,Z2295,Z2295⟩,⟨(R u127 Z3261 127),(R Z7663 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4866,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1492,Z5994,Z1492,Z1492⟩,⟨(R u49 Z2545 49),(R Z6746 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3517⟩,⟨⟨(R Z588 u44 44),(R Z5050 u62 62),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6135,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z2834 127),Z6920,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4316 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R (R Z5528 u26 26) u29 29),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2102,(R Z6343 u118 118),Z2102,Z2102⟩,⟨(R Z3097 u44 44),(R Z7262 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),Z4601,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,Z5794,Z1274,Z1274⟩,⟨Z2350,Z6607,Z2350,Z2350⟩,⟨Z3317,(R Z7763 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z437 65),(R Z4918 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6027,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6781,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3619⟩,⟨⟨(R u79 Z645 79),(R (R Z5107 u14 14) u26 26),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1918,Z6166,Z1918,Z1918⟩,⟨(R u104 Z2891 104),Z6993,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4392 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,(R (R Z5576 u26 26) u62 62),Z1063,Z1063⟩,⟨(R u106 Z2182 106),Z6458,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3154 127),(R Z7305 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4732 u62 62),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5833,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2470,(R Z6667 u118 118),Z2470,Z2470⟩,⟨Z3375,(R Z7840 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z488,(R Z4979 u29 29),Z488,Z488⟩,⟨Z1786,Z6064,Z1786,Z1786⟩,⟨(R Z2671 u20 20),Z6848,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3666⟩,⟨⟨(R u15 Z730 15),(R (R Z5156 u14 14) u62 62),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1947 u40 40),(R Z6200 u82 82),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2947 113),(R Z7033 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1095 22),Z5643,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6539,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3238 63),(R Z7483 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4812 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6707,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3439⟩,⟨⟨(R u15 Z525 15),Z5018,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1822,(R Z6102 u82 82),Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6893,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩,⟨⟨(R u79 Z753 79),(R (R Z5192 u14 14) u62 62),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),(R Z6230 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3003 106),(R Z7161 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4120 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5504,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2074 104),Z6292,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3061 127),(R Z7228 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4554,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),Z5766,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2304,Z6580,Z2304,Z2304⟩,⟨(R u63 Z3270 63),(R Z7682 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4874,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1496 u94 94),Z6006,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6754 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3553⟩,⟨⟨(R u108 Z600 108),Z5054,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1873,Z6140,Z1873,Z1873⟩,⟨(R u127 Z2847 127),Z6937,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5547 u26 26),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2108 u42 42),Z6404,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3109 108),(R Z7269 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u22 Z250 22),Z4636,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1285,Z5807,Z1285,Z1285⟩,⟨(R (R (R Z2373 u14 14) u42 42) u62 62),(R Z6616 u110 110),(R (R (R Z2373 u14 14) u42 42) u62 62),(R (R (R Z2373 u14 14) u42 42) u62 62)⟩,⟨Z3323,Z7773,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z447 65),Z4953,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6791 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R u79 Z656 79),(R (R Z5113 u14 14) u26 26),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z6172 u82 82),Z1923,Z1923⟩,⟨(R u88 Z2903 88),Z7006,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3843⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4412 u26 26),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1071 u86 86),(R Z5582 u26 26),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2204,Z6472,Z2204,Z2204⟩,⟨(R u127 Z3165 127),(R Z7386 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4742,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,Z5854,Z1356,Z1356⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6690 u110 110),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3394,(R Z7852 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z497,Z4987,Z497,Z497⟩,⟨Z1791,Z6072,Z1791,Z1791⟩,⟨(R u84 Z2683 84),(R Z6859 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3680⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5162 u14 14),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 Z1954 104),(R Z6210 u82 82),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2956 113),(R Z7038 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3883⟩⟩,⟨⟨⟨Z139,(R Z4468 u62 62),Z139,Z139⟩,⟨Z1141,(R Z5652 u62 62),Z1141,Z1141⟩,⟨(R u108 Z2275 108),Z6548,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3249 127),Z7643,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z353,(R Z4820 u26 26),Z353,Z353⟩,⟨(R u32 Z1413 32),(R Z5963 u82 82),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2532 113),Z6713,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3464⟩,⟨⟨(R u79 Z544 79),Z5024,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u108 Z1846 108),Z6108,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2750 u118 118),(R Z6902 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3735⟩,⟨⟨(R u15 Z763 15),(R Z5429 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2058 104),Z6236,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u106 Z3007 106),(R Z7172 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R Z4052 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4144 u14 14) u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5511 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2078 104),Z6311,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,(R (R Z7236 u82 82) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z213 1),Z4572,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R Z5782 u62 62),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,Z6590,Z2319,Z2319⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7687 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4902 u62 62),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6015 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3575⟩,⟨⟨(R u108 Z606 108),(R Z5092 u14 14),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1893,(R Z6154 u110 110),Z1893,Z1893⟩,⟨Z2855,Z6972,Z2855,Z2855⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4360,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1005 84),(R Z5556 u26 26),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6416,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3116 108),(R Z7280 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z275,Z4680,Z275,Z275⟩,⟨Z1318,(R Z5813 u62 62),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z7804 u110 110),Z3328,Z3328⟩⟩,⟨⟨Z455,(R Z4965 u62 62),Z455,Z455⟩,⟨(R Z1736 u42 42),Z6038,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6826,Z2645,Z2645⟩,Z3642⟩,⟨⟨Z708,(R Z5125 u14 14),Z708,Z708⟩,⟨Z1931,(R Z6184 u82 82),Z1931,Z1931⟩,⟨(R u49 Z2920 49),Z7013,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4416 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R (R Z5586 u26 26) u62 62),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z2215,(R Z6486 u118 118),Z2215,Z2215⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7432 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4750 u62 62),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1370,Z5864,Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R (R Z6696 u110 110) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412⟩,⟨⟨(R u106 Z501 106),(R Z4998 u29 29),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1809,(R Z6087 u110 110),Z1809,Z1809⟩,⟨Z2694,(R Z6872 u118 118),Z2694,Z2694⟩,Z3688⟩,⟨⟨(R u79 Z745 79),(R Z5168 u14 14),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R (R Z6219 u82 82) u110 110),Z1977,Z1977⟩,⟨(R (R Z2986 u42 42) u62 62),(R (R Z7049 u82 82) u110 110),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩,Z3976⟩⟩,⟨⟨⟨Z152,(R Z4482 u29 29),Z152,Z152⟩,⟨(R Z1155 u31 31),(R (R Z5671 u29 29) u62 62),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6559,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3253 127),Z7649,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4825 u26 26) u62 62),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u84 Z1428 84),Z5972,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2536 113),Z6721,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩,⟨⟨(R u79 Z556 79),Z5032,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z1851 104),Z6119,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2774 u62 62),(R Z6908 u82 82),(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3747⟩,⟨⟨(R u15 Z767 15),Z5464,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2062 104),Z6256,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3013,(R (R Z7184 u82 82) u110 110),Z3013,Z3013⟩,(R Z4076 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4097,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z789 79),Z5473,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2067 104),(R Z6279 u110 110),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 Z3037 63),(R Z7193 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4498 u29 29),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1162 88),Z5755,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2285 108),Z6567,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3258 127),Z7657,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4848 u29 29) u62 62),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1443 u96 96),Z5990,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2542 49),Z6730,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3500⟩,⟨⟨Z576,Z5045,Z576,Z576⟩,⟨(R u104 Z1857 104),Z6131,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2815 63),(R (R Z6915 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4184 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5519 u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,Z6327,Z2083,Z2083⟩,⟨(R Z3094 u44 44),(R Z7254 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4588 u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1267,Z5791,Z1267,Z1267⟩,⟨(R Z2344 u110 110),Z6599,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3296 127),(R Z7744 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4912 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6023 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6773,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨Z612,(R (R (R Z5103 u14 14) u26 26) u29 29),Z612,Z612⟩,⟨Z1900,(R Z6162 u118 118),Z1900,Z1900⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6980 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4376 u26 26) u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5565 u26 26) u62 62),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6454,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3151 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4712,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1337 u94 94),(R Z5827 u62 62),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6662,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R Z7817 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R Z4976 u26 26),(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨Z2664,(R Z6844 u110 110),Z2664,Z2664⟩,Z3661⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z5153 u14 14),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1942,(R Z6196 u82 82),Z1942,Z1942⟩,⟨(R u49 Z2932 49),(R Z7025 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4436,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1086 22),Z5619,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2241,Z6534,Z2241,Z2241⟩,⟨(R u63 Z3233 63),(R Z7459 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4760 u14 14),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨(R u113 Z2525 113),(R Z6703 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u15 Z518 15),Z5013,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,Z6098,Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R Z6884 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3704⟩,⟨⟨(R u79 Z750 79),(R Z5187 u14 14),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),(R (R Z6226 u82 82) u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2995,Z7108,Z2995,Z2995⟩,(R Z4004 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4108,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5479,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2071 104),(R Z6286 u118 118),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3051 127),(R Z7199 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4506 u29 29),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1181,Z5759,Z1181,Z1181⟩,⟨Z2300,Z6572,Z2300,Z2300⟩,⟨(R u127 Z3263 127),(R Z7665 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4867 u62 62),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1493,Z5996,Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R Z6748 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3528⟩,⟨⟨(R Z590 u44 44),Z5051,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6136,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z2837 127),(R Z6930 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z951 84),(R (R Z5530 u26 26) u29 29),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2104 u42 42),(R Z6344 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u108 Z3100 108),(R (R Z7263 u82 82) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4608,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z5802,Z1277,Z1277⟩,⟨(R (R Z2369 u42 42) u62 62),Z6608,(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨Z3318,(R (R Z7764 u110 110) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z440 65),(R Z4919 u14 14),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6028,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6783,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨(R u79 Z646 79),(R (R Z5110 u14 14) u26 26),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1919,Z6168,Z1919,Z1919⟩,⟨(R u88 Z2892 88),(R Z6997 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4400 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R Z5579 u26 26),Z1064,Z1064⟩,⟨(R (R u106 Z2187 106) u110 110),Z6460,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3162 127),Z7333,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4737 u26 26),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1341,(R Z5834 u62 62),Z1341,Z1341⟩,⟨(R Z2477 u44 44),(R Z6668 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3378,(R Z7842 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u106 Z489 106),Z4981,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1787,Z6066,Z1787,Z1787⟩,⟨(R Z2672 u20 20),Z6850,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3668⟩,⟨⟨(R u15 Z732 15),(R Z5159 u14 14),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1948 u40 40),(R Z6202 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7034 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4456,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),Z5648,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6540,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3241 63),(R (R Z7484 u110 110) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4813 u26 26),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1400 32),Z5959,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2529 113),(R Z6710 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3445⟩,⟨⟨(R u15 Z531 15),Z5019,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1828,(R Z6103 u82 82),Z1828,Z1828⟩,⟨(R u113 Z2743 113),(R Z6897 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3722⟩,⟨⟨(R u79 Z754 79),(R (R Z5419 u26 26) u29 29),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2010 104),(R Z6231 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3004,(R Z7167 u110 110),Z3004,Z3004⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4136 u14 14) u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5505 u62 62),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2075 104),Z6298,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3062 127),(R Z7229 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4556,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5774,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2313,(R Z6586 u110 110),Z2313,Z2313⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7683 u110 110) u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4875 u62 62),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1497 u94 94),Z6007,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2550 49),(R Z6755 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3555⟩,⟨⟨(R u108 Z601 108),(R Z5055 u62 62),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1879,Z6146,Z1879,Z1879⟩,⟨(R u127 Z2849 127),(R Z6942 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4340,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5549 u26 26),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2110 106),Z6410,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3111 108),(R (R Z7270 u82 82) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u22 Z259 22),Z4640,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1286,Z5809,Z1286,Z1286⟩,⟨(R (R (R Z2374 u14 14) u42 42) u62 62),Z6618,(R (R (R Z2374 u14 14) u42 42) u62 62),(R (R (R Z2374 u14 14) u42 42) u62 62)⟩,⟨Z3324,(R Z7785 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),Z4956,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1733 u42 42),(R Z6034 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2634 113),Z6819,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5114 u14 14) u26 26) u62 62),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1924,(R Z6174 u82 82),Z1924,Z1924⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7007 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3847⟩⟩,⟨⟨⟨Z88,(R Z4413 u26 26),Z88,Z88⟩,⟨(R Z1072 u86 86),(R (R Z5583 u26 26) u62 62),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2210 u44 44),(R Z6480 u110 110),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z7393 u110 110) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4746,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1364 u31 31),(R Z5856 u62 62),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6691 u110 110),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3395⟩,⟨⟨(R u106 Z498 106),Z4988,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1796,Z6078,Z1796,Z1796⟩,⟨(R u84 Z2688 84),Z6860,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3683⟩,⟨⟨(R u79 Z742 79),(R Z5163 u14 14),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1957,(R Z6211 u82 82),Z1957,Z1957⟩,⟨(R u113 Z2958 113),(R Z7041 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3884⟩⟩,⟨⟨⟨Z141,(R Z4474 u29 29),Z141,Z141⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5663 u29 29),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u108 Z2277 108),(R Z6555 u110 110),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3250 127),Z7644,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z354,(R Z4822 u26 26),Z354,Z354⟩,⟨(R u84 Z1422 84),(R Z5964 u82 82),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2533 113),(R Z6714 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨(R u79 Z550 79),Z5025,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1848,Z6110,Z1848,Z1848⟩,⟨Z2756,(R Z6904 u82 82),Z2756,Z2756⟩,Z3742⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5430 u26 26) u62 62),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 Z2059 104),Z6244,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u106 Z3008 106),(R Z7173 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4068 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4152 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5512 u26 26),Z917,Z917⟩,⟨(R u104 Z2079 104),Z6314,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3073,(R Z7237 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z221 65),Z4576,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1260 u26 26) u29 29),Z5784,(R (R Z1260 u26 26) u29 29),(R (R Z1260 u26 26) u29 29)⟩,⟨Z2338,Z6591,Z2338,Z2338⟩,⟨(R u127 Z3291 127),Z7733,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4903 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6016 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6761 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩,⟨⟨(R u108 Z607 108),(R Z5093 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1894,(R Z6155 u110 110),Z1894,Z1894⟩,⟨Z2859,Z6973,Z2859,Z2859⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4366 u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1006 84),(R Z5557 u26 26),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6426,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3117 108),(R (R Z7281 u82 82) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z282,Z4684,Z282,Z282⟩,⟨Z1324,Z5814,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6627,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R Z7806 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z459,(R Z4966 u26 26),Z459,Z459⟩,⟨(R Z1737 u42 42),Z6040,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2647,(R Z6827 u118 118),Z2647,Z2647⟩,Z3644⟩,⟨⟨(R Z718 u94 94),(R (R Z5128 u14 14) u29 29),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1932,(R Z6186 u82 82),Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R Z7014 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4420 u26 26) u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1082 22),Z5608,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2217 108),(R Z6487 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3226 u94 94) u110 110),Z7444,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4753 u14 14),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1382,Z5869,Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R Z6698 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨(R u106 Z503 106),(R Z4999 u29 29),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1812,Z6090,Z1812,Z1812⟩,⟨Z2700,(R Z6878 u110 110),Z2700,Z2700⟩,Z3697⟩,⟨⟨(R u79 Z746 79),(R (R Z5171 u14 14) u62 62),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,(R (R Z6220 u82 82) u110 110),Z1989,Z1989⟩,⟨(R (R Z2987 u26 26) u62 62),(R Z7050 u82 82),(R (R Z2987 u26 26) u62 62),(R (R Z2987 u26 26) u62 62)⟩,(R Z3980 u14 14)⟩⟩,⟨⟨⟨Z154,(R Z4484 u29 29),Z154,Z154⟩,⟨(R u88 Z1156 88),(R (R Z5679 u29 29) u62 62),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6562 u118 118),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3254 127),(R Z7650 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4836,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u84 Z1429 84),Z5978,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2537 113),Z6722,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3493⟩,⟨⟨(R u79 Z557 79),Z5034,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u108 Z1852 108),Z6120,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2806,(R Z6909 u82 82),Z2806,Z2806⟩,Z3749⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5465,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z2063 104),Z6260,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3018,(R Z7185 u82 82),Z3018,Z3018⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4098,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z791 79),Z5475,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2068 104),(R Z6280 u110 110),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3045 127),(R Z7194 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4500 u29 29),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1167,Z5756,Z1167,Z1167⟩,⟨(R u108 Z2287 108),Z6568,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3259 127),(R Z7658 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4859,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1490,Z5991,Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z6731 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3505⟩,⟨⟨Z579,(R Z5046 u62 62),Z579,Z579⟩,⟨(R u108 Z1858 108),Z6132,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2820 63),(R Z6916 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4186 u14 14) u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R (R Z5520 u26 26) u62 62),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2095,Z6338,Z2095,Z2095⟩,⟨(R Z3095 u44 44),(R (R Z7255 u82 82) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z4592,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1268,Z5792,Z1268,Z1268⟩,⟨(R Z2345 u110 110),Z6600,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3298 127),Z7745,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4916 u14 14),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6024 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6777 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩,⟨⟨Z618,(R (R Z5105 u14 14) u26 26),Z618,Z618⟩,⟨Z1901,(R Z6163 u118 118),Z1901,Z1901⟩,⟨(R (R Z2884 u24 24) u40 40),Z6981,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4384 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5573 u26 26),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6455,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7291 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z295,(R Z4720 u62 62),Z295,Z295⟩,⟨(R Z1338 u82 82),Z5828,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6663,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R Z7837 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),(R Z4977 u26 26),(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1770,Z6062,Z1770,Z1770⟩,⟨(R Z2669 u20 20),(R Z6846 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3663⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z5154 u14 14),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1943,(R Z6198 u82 82),Z1943,Z1943⟩,⟨(R u113 Z2940 113),(R Z7031 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4440,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),Z5623,(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6535,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3234 63),(R Z7466 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4764 u14 14),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z5955,Z1392,Z1392⟩,⟨(R u113 Z2526 113),(R Z6704 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3436⟩,⟨⟨(R u15 Z519 15),Z5015,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1818,Z6099,Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6886,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩,⟨⟨(R u79 Z751 79),(R (R Z5189 u14 14) u62 62),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2006 104),(R (R Z6227 u82 82) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z2997 106),Z7115,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5480 u62 62),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2072 104),(R Z6287 u118 118),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z3056 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4510 u29 29) u62 62),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5760 u62 62),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2302,Z6578,Z2302,Z2302⟩,⟨Z3264,Z7675,Z3264,Z3264⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4870,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1494 u94 94),Z5998,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6749 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨Z593,Z5052,Z593,Z593⟩,⟨(R u108 Z1864 108),Z6138,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2840 127),Z6934,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4322 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5531 u26 26) u29 29) u62 62),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2105 u42 42),Z6346,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3105 108),(R Z7266 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z244,(R Z4620 u62 62),Z244,Z244⟩,⟨Z1282,Z5803,Z1282,Z1282⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6614 u110 110),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3320,(R Z7766 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4920 u14 14) u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6030,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6784,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨(R u79 Z647 79),(R (R Z5111 u14 14) u26 26),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1920,(R Z6170 u82 82),Z1920,Z1920⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6998,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4404 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R (R Z5580 u26 26) u62 62),Z1065,Z1065⟩,⟨Z2189,Z6464,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z7360 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4738,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1343,(R Z5837 u62 62),Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z6670,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3380,(R (R Z7849 u110 110) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u106 Z492 106),Z4982,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨Z2678,(R Z6854 u118 118),Z2678,Z2678⟩,Z3670⟩,⟨⟨(R u15 Z735 15),(R Z5160 u14 14),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1950 u40 40),(R Z6203 u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2953 113),Z7035,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4460,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5649 u62 62),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u108 Z2273 108),Z6546,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7486 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4814 u26 26) u29 29),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1401 32),Z5960,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2530 113),(R Z6711 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R u79 Z539 79),(R Z5020 u62 62),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1834,(R Z6104 u82 82),Z1834,Z1834⟩,⟨(R u113 Z2744 113),(R Z6899 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3724⟩,⟨⟨(R u79 Z757 79),(R Z5421 u26 26),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z6232 u82 82),Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R (R Z7168 u110 110) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4140 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5508 u62 62),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2076 104),Z6302,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3063 127),(R Z7232 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4560,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5775,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2314,(R Z6587 u110 110),Z2314,Z2314⟩,⟨(R u63 Z3272 63),(R Z7685 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z406,(R Z4882 u62 62),Z406,Z406⟩,⟨Z1499,Z6008,Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R Z6756 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3561⟩,⟨⟨Z602,(R Z5056 u62 62),Z602,Z602⟩,⟨Z1885,Z6147,Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z6943,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4348,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5550 u26 26) u62 62),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2113 106),Z6412,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u108 Z3113 108),(R Z7271 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4648 u62 62),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1287,Z5811,Z1287,Z1287⟩,⟨Z2401,(R Z6622 u118 118),Z2401,Z2401⟩,⟨Z3325,(R Z7791 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),Z4962,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1734 u42 42),(R Z6035 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2635 113),Z6820,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),(R Z5117 u14 14),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1929,(R Z6176 u82 82),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7010,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4414 u26 26),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1074 u86 86),(R Z5584 u26 26),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2212 u44 44),Z6482,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R Z7395 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z308 15),Z4747,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1366 u31 31),Z5857,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2509 49),(R (R Z6694 u110 110) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3397⟩,⟨⟨Z499,(R Z4990 u62 62),Z499,Z499⟩,⟨Z1797,Z6079,Z1797,Z1797⟩,⟨(R u84 Z2689 84),(R Z6861 u118 118),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3684⟩,⟨⟨(R u79 Z743 79),(R (R Z5164 u14 14) u62 62),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1963 104),(R Z6212 u82 82),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2961,(R Z7043 u82 82),Z2961,Z2961⟩,Z3885⟩⟩,⟨⟨⟨Z146,(R Z4476 u29 29),Z146,Z146⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5669 u29 29),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 Z2278 108),(R Z6556 u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3251 127),Z7646,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z364,(R Z4823 u26 26),Z364,Z364⟩,⟨Z1423,Z5968,Z1423,Z1423⟩,⟨(R u113 Z2534 113),Z6716,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u79 Z551 79),Z5027,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6112,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u22 Z2766 22),(R Z6905 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3745⟩,⟨⟨(R u15 Z765 15),Z5441,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2060 104),Z6248,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u106 Z3010 106),(R Z7178 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4168 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z5515 u26 26),Z935,Z935⟩,⟨(R u104 Z2080 104),Z6316,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3082,(R Z7248 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z225 65),Z4580,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,(R Z5785 u62 62),Z1262,Z1262⟩,⟨Z2339,(R Z6594 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3292 127),Z7735,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4907 u14 14) u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z6018,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6762 u82 82) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3613⟩,⟨⟨(R u108 Z609 108),(R Z5098 u14 14),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1896,(R Z6156 u110 110),Z1896,Z1896⟩,⟨Z2860,Z6974,Z2860,Z2860⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4368 u62 62),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5558 u26 26) u62 62),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6434 u110 110),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3119,(R (R Z7287 u82 82) u110 110),Z3119,Z3119⟩⟩,⟨⟨Z284,Z4688,Z284,Z284⟩,⟨Z1330,(R Z5816 u62 62),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6628,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z7812 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z4969 u26 26),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨(R u106 Z1749 106),Z6042,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2655,Z6839,Z2655,Z2655⟩,Z3647⟩,⟨⟨(R Z719 u110 110),(R (R Z5129 u14 14) u29 29),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1933,(R Z6188 u82 82),Z1933,Z1933⟩,⟨(R u49 Z2927 49),Z7015,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4422 u29 29),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1083 22),Z5611,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2223 108),(R Z6488 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z7450,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4754 u14 14) u26 26),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1387,(R Z5871 u62 62),Z1387,Z1387⟩,⟨(R u49 Z2518 49),(R Z6699 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3418⟩,⟨⟨(R u106 Z504 106),(R Z5000 u29 29),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1813,(R Z6094 u118 118),Z1813,Z1813⟩,⟨(R u49 Z2706 49),(R (R Z6879 u110 110) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3699⟩,⟨⟨(R u79 Z747 79),(R (R Z5182 u14 14) u62 62),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1990,(R Z6222 u82 82),Z1990,Z1990⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7051 u82 82) u118 118),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z3996 u26 26)⟩⟩,⟨⟨⟨Z159,(R Z4490 u29 29),Z159,Z159⟩,⟨(R u88 Z1158 88),(R (R Z5686 u29 29) u62 62),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6563 u118 118),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3255 127),Z7651,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4837 u62 62),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u84 Z1434 84),Z5980,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2538 113),(R Z6727 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3495⟩,⟨⟨Z562,(R Z5035 u62 62),Z562,Z562⟩,⟨(R u108 Z1853 108),Z6122,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2808 63),(R Z6911 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3756⟩,⟨⟨(R u79 Z785 79),Z5469,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2064 104),Z6264,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3019 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),Z5477,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2069 104),Z6283,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3049 127),(R Z7196 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4502 u29 29),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1168,Z5757,Z1168,Z1168⟩,⟨(R u108 Z2293 108),Z6570,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3260 127),Z7659,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z390,Z4864,Z390,Z390⟩,⟨Z1491,Z5992,Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6738,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3506⟩,⟨⟨(R Z587 u44 44),Z5047,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u108 Z1859 108),Z6134,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2826 63),Z6917,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4188 u14 14) u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z949 84),(R (R Z5522 u26 26) u29 29),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2096,(R Z6342 u118 118),Z2096,Z2096⟩,⟨(R Z3096 u44 44),(R Z7256 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),Z4600,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,Z5793,Z1273,Z1273⟩,⟨Z2347,Z6606,Z2347,Z2347⟩,⟨(R Z3316 u96 96),(R Z7746 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4917 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6026,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6778,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3618⟩,⟨⟨(R (R Z643 u14 14) u29 29),(R (R Z5106 u14 14) u26 26),(R (R Z643 u14 14) u29 29),(R (R Z643 u14 14) u29 29)⟩,⟨Z1911,(R Z6164 u118 118),Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),Z6992,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4388 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u29 29),(R Z5575 u26 26),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6456,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3153 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4728 u62 62),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5831 u62 62),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2454,(R Z6666 u118 118),Z2454,Z2454⟩,⟨Z3372,(R (R Z7838 u110 110) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z486,(R (R Z4978 u26 26) u62 62),Z486,Z486⟩,⟨Z1783,Z6063,Z1783,Z1783⟩,⟨(R Z2670 u20 20),Z6847,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3665⟩,⟨⟨(R u15 Z728 15),(R Z5155 u14 14),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1944,(R Z6199 u82 82),Z1944,Z1944⟩,⟨(R u113 Z2943 113),(R (R Z7032 u110 110) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4448,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),Z5630,(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6536,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3235 63),(R Z7477 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4767 u14 14) u62 62),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z5956,Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z6706,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3437⟩,⟨⟨(R u15 Z524 15),Z5017,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1821,Z6100,Z1821,Z1821⟩,⟨(R u113 Z2738 113),Z6891,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3716⟩,⟨⟨(R u79 Z752 79),(R (R Z5191 u14 14) u62 62),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2007 104),(R (R Z6228 u82 82) u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3001 106),(R Z7116 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5484,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2073 104),(R Z6288 u118 118),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3057 127),(R Z7217 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z189,(R (R Z4512 u29 29) u62 62),Z189,Z189⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5763,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2303,Z6579,Z2303,Z2303⟩,⟨(R u63 Z3269 63),(R Z7676 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4872,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1495 u94 94),Z6000,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6752 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨(R u108 Z595 108),(R Z5053 u62 62),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1871,Z6139,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6936,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3769⟩⟩,⟨⟨⟨Z35,(R Z4324 u29 29),Z35,Z35⟩,⟨Z969,(R Z5542 u26 26),Z969,Z969⟩,⟨(R Z2107 u42 42),Z6347,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3107 108),(R (R Z7268 u82 82) u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z247,Z4628,Z247,Z247⟩,⟨Z1283,Z5805,Z1283,Z1283⟩,⟨(R (R (R Z2371 u14 14) u42 42) u62 62),(R Z6615 u110 110),(R (R (R Z2371 u14 14) u42 42) u62 62),(R (R (R Z2371 u14 14) u42 42) u62 62)⟩,⟨Z3321,(R Z7772 u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z446 65),(R Z4952 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6031,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6790,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨(R u79 Z648 79),(R (R Z5112 u14 14) u26 26),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1922,(R Z6171 u82 82),Z1922,Z1922⟩,⟨(R u104 Z2902 104),(R Z6999 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),(R Z5581 u26 26),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2203,Z6470,Z2203,Z2203⟩,⟨(R u127 Z3164 127),(R Z7368 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z300,Z4741,Z300,Z300⟩,⟨Z1355,Z5853,Z1355,Z1355⟩,⟨(R (R Z2479 u40 40) u44 44),Z6672,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3392,(R (R Z7851 u110 110) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z496,Z4983,Z496,Z496⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R u84 Z2682 84),Z6855,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3672⟩,⟨⟨(R u15 Z737 15),(R Z5161 u14 14),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1951 104),(R Z6204 u82 82),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2955 113),(R Z7036 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨(R u108 Z2274 108),Z6547,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3248 127),(R Z7630 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z349,(R Z4816 u26 26),Z349,Z349⟩,⟨Z1404,(R Z5962 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R Z6712 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨(R u79 Z543 79),Z5023,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 Z1845 104),Z6107,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),(R Z6901 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨Z758,(R Z5427 u26 26),Z758,Z758⟩,⟨(R u104 Z2057 104),Z6234,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3006,(R Z7170 u118 118),Z3006,Z3006⟩,(R Z4048 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4142 u14 14) u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5509 u26 26) u29 29),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2077 104),Z6310,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3068,(R Z7235 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z212 1),Z4568,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1235,(R Z5778 u62 62),Z1235,Z1235⟩,⟨Z2318,(R Z6588 u110 110),Z2318,Z2318⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7686,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4900 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6014 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6758 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3572⟩,⟨⟨(R u108 Z604 108),(R (R Z5088 u14 14) u26 26),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1892,Z6148,Z1892,Z1892⟩,⟨(R u127 Z2852 127),(R Z6944 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4356,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z5555 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2135,Z6414,Z2135,Z2135⟩,⟨(R u108 Z3114 108),(R (R Z7279 u82 82) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z269 u14 14),Z4676,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1317,Z5812,Z1317,Z1317⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,(R Z7794 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),Z4964,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1735,(R Z6036 u82 82),Z1735,Z1735⟩,⟨(R u113 Z2636 113),(R Z6825 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨Z702,(R Z5118 u14 14),Z702,Z702⟩,⟨Z1930,(R Z6182 u82 82),Z1930,Z1930⟩,⟨Z2912,(R Z7012 u110 110),Z2912,Z2912⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4415 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,(R (R Z5585 u26 26) u62 62),Z1075,Z1075⟩,⟨(R Z2214 u44 44),Z6483,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3224 u110 110) u118 118),Z7424,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4749,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,(R Z5862 u62 62),Z1369,Z1369⟩,⟨(R u49 Z2513 49),(R (R Z6695 u110 110) u118 118),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3399⟩,⟨⟨(R u106 Z500 106),(R Z4992 u29 29),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1808,Z6080,Z1808,Z1808⟩,⟨(R u84 Z2691 84),Z6871,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3686⟩,⟨⟨(R u79 Z744 79),(R Z5166 u14 14),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6218 u82 82) u110 110),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2965,(R Z7045 u82 82),Z2965,Z2965⟩,Z3886⟩⟩,⟨⟨⟨Z148,(R Z4478 u29 29),Z148,Z148⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5670 u29 29),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6558,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3252 127),(R Z7648 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4824 u26 26),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1424,Z5970,Z1424,Z1424⟩,⟨(R u113 Z2535 113),Z6719,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩,⟨⟨(R u79 Z555 79),(R Z5028 u62 62),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 Z1850 104),Z6118,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u22 Z2769 22),(R Z6907 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3746⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5442 u62 62),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 Z2061 104),Z6255,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3011 106),(R Z7179 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4074 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4176 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),(R Z5517 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2081 104),Z6318,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3086,(R Z7249 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z226 65),(R Z4585 u62 62),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1264,(R Z5787 u62 62),Z1264,Z1264⟩,⟨(R Z2342 u110 110),(R Z6595 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3293 127),(R Z7737 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4908 u14 14),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1659,Z6019,Z1659,Z1659⟩,⟨Z2594,(R Z6763 u82 82),Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u108 Z610 108),(R (R Z5101 u14 14) u62 62),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1897,Z6158,Z1897,Z1897⟩,⟨Z2870,Z6976,Z2870,Z2870⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4372 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5562 u26 26),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u106 Z2171 106),(R Z6442 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3136 63),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z288,(R Z4692 u62 62),Z288,Z288⟩,⟨(R (R Z1335 u82 82) u94 94),Z5823,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6658 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R (R Z7813 u110 110) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),(R Z4970 u26 26),(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z482 u14 14) u26 26) u42 42)⟩,⟨(R u106 Z1755 106),Z6050,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z6840,Z2658,Z2658⟩,Z3649⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R (R Z5137 u14 14) u29 29) u62 62),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1934,(R Z6194 u82 82),Z1934,Z1934⟩,⟨(R u49 Z2929 49),(R Z7023 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4424 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z5615,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R u108 Z2224 108),Z6490,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z7451 u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4758 u14 14),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R Z5872 u62 62),Z1388,Z1388⟩,⟨(R u49 Z2520 49),(R Z6700 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3420⟩,⟨⟨Z506,(R (R Z5001 u29 29) u62 62),Z506,Z506⟩,⟨Z1814,(R Z6095 u118 118),Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6881 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3701⟩,⟨⟨(R u79 Z748 79),(R Z5183 u14 14),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R Z6223 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z2990 u26 26) u42 42) u62 62),(R Z7052 u82 82),(R (R (R Z2990 u26 26) u42 42) u62 62),(R (R (R Z2990 u26 26) u42 42) u62 62)⟩,Z4000⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4492 u29 29),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5704 u29 29) u62 62),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6564 u118 118),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3256 127),Z7654,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4839 u29 29),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u84 Z1435 84),Z5982,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2540 113),Z6728,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3496⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6124,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u63 Z2811 63),(R (R Z6913 u82 82) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3758⟩,⟨⟨(R u79 Z786 79),Z5471,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2065 104),Z6271,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3024 63),(R Z7190 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26895 ok26895)
