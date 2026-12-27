import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 15839232108) (lf 57349)) (node (lf 6936696433977169445004) (lf 1008913530995081268) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118210990497927) (lf 963856087936237596) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960523) (lf 882796792805621798) (lf 7449960523) (lf 7449960523))) (node (node (lf 1188963496839159812) (lf 3277139) (lf 891810588660383794) (lf 1188963496839159812)) (node (lf 1515657) (lf 1117005970372755534) (lf 1515657) (lf 1515657)) (node (lf 114912858300615) (lf 1135006070465986612) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528306159669) (lf 6567671468958578475016) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1812111379) (lf 3359103) (lf 936856480538820676) (lf 1812111379)) (node (lf 1387172460663054356) (lf 1116992771199516688) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 47834326425623) (lf 1008926169741606988) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185273) (lf 127552744914956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 819738700165857304) (lf 1531963) (lf 1531963)) (node (lf 942115) (lf 1004393986301149204) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 846777894947979284) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1138823) (lf 3424567) (lf 134153707094086) (lf 1138823)) (node (lf 1269903) (lf 1116999922186387510) (lf 1269903) (lf 1269903)) (node (lf 114912455598217) (lf 981883680853491758) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 127556168155240) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033517067) (lf 3318163) (lf 882808893406216248) (lf 5033517067)) (node (lf 1548459) (lf 1135026965952036954) (lf 1548459) (lf 1548459)) (node (lf 44535523155985) (lf 1117002670965456950) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028069) (lf 115457848393736) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 107212584452112) (lf 1098992666073038928) (lf 7748434236364146507923)) (node (lf 1098981675520925844) (lf 123151745384464) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1549304248956297302) (lf 9298140915524447191126) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599019) (lf 936852085981970444) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 963859940924637212) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107381) (lf 1135017067461705752) (lf 12685107381) (lf 12685107381)) (node (lf 8929278100447367282850) (lf 1004418175557320724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 101166210285606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 15838576728) (lf 4630683653)) (node (lf 270353) (lf 13422395427) (lf 270353) (lf 270353)) (node (lf 99740291233316286277107722) (lf 117653516156974) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1062958370959122502) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 3260777) (lf 8560226100085774745656) (lf 42333143965709)) (node (lf 32439150206995) (lf 1116976278524854288) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 981886979388571706) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 9002812823478508863496) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876947) (lf 117658683621392) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 1135043453861691408) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843419) (lf 828737104602660872) (lf 1843419) (lf 1843419)) (node (lf 139105067245805) (lf 7674755338759085572108) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127827) (lf 13423108142) (lf 6107127827) (lf 6107127827)) (node (lf 1597507) (lf 9150593950447406153752) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 12819300408) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 11409227818) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 909830490230964266) (lf 10134560903)) (node (lf 56628540203047) (lf 117653516156963) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 900819993112264756) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896979) (lf 115455096979538) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 3277173) (lf 1098989372370223178) (lf 13892706443)) (node (lf 133603213631667) (lf 119852807602192) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007251) (lf 1135024767264325718) (lf 2007251) (lf 2007251)) (node (lf 66528440295513) (lf 6789068428839538032652) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1677910035) (lf 109961363611672) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 963853888912736280) (lf 3825639449) (lf 3825639449)) (node (lf 1827023) (lf 1098983321566609416) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 12617678868) (lf 974959) (lf 974959))) (node (node (lf 1279039888305635348) (lf 138546786975779) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13490495621) (lf 7600869292068403839004) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 14966980688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 107764488110136) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548869) (lf 3440943) (lf 114362363281476) (lf 548869)) (node (lf 221207) (lf 878304194132918326) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 1134992876326453276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 1004417078058942514) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778629) (lf 3490135) (lf 7748542335944778924082) (lf 10268778629)) (node (lf 127555698213000) (lf 981902379597906006) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912858267791) (lf 8043744285419708792884) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329300533) (lf 846758102933078024) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422773267) (lf 3506559) (lf 8707809066472044118084) (lf 3422773267)) (node (lf 103915996995733) (lf 1116994970222805008) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116164807) (lf 1135043453861691468) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933496) (lf 6789203536828359393292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48929945346069) (lf 810737553593761820) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414197357163462682) (lf 8264961083723387158552) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1990885) (lf 828743701672427540) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 891816090245054484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3178809) (lf 127556905664586) (lf 1204363)) (node (lf 1564823) (lf 102265520750650) (lf 1564823) (lf 1564823)) (node (lf 936859236700815496) (lf 109963377033262) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8389501005) (lf 936856481008582724) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 3473761) (lf 945859288189517880) (lf 13624254603)) (node (lf 1941693) (lf 1135030264486920288) (lf 1941693) (lf 1941693)) (node (lf 6510223437) (lf 1008906378532192310) (lf 6510223437) (lf 6510223437)) (node (lf 136905641205941) (lf 134149546344456) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004465171) (lf 13086605328) (lf 1099005860212703320) (lf 29139004465171)) (node (lf 65424767508531) (lf 981897974504865808) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549304248956297240) (lf 9150593986731289870426) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250203) (lf 1062952875548573708) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094446217) (lf 1008892084880695324) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021021) (lf 1008889885857775640) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 1044940126843371540) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 114360350015526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 134156257230956) (lf 10000375941)) (node (lf 15100813469) (lf 117661167542358) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 138546787221550) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449976913) (lf 111057050468426) (lf 7449976913) (lf 7449976913))) (node (node (lf 10537246859) (lf 3244397) (lf 891820490975920196) (lf 10537246859)) (node (lf 63225878437907) (lf 109961631989776) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470404365078690807826) (lf 8265105217603160948794) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 7674674271766769500168) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657349) (lf 123156241842192) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 900805697581842456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072801) (lf 891787499385962504) (lf 2072801) (lf 2072801)) (node (lf 141304224719085) (lf 8560226075896518934540) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 13086851118) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 837755296490569756) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1827004) (lf 7986798663) (lf 7986798663)) (node (lf 3178773) (lf 101167015591986) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 7453313365971596410930) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 119859854393420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 9150404814656219037748) (lf 59928551661581) (lf 59928551661581)) (node (lf 7718199347) (lf 1099000918718709842) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898509) (lf 3408249) (lf 1098992670905106512) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 819754091852234768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400341) (lf 1117015866312949856) (lf 16443400341) (lf 16443400341)) (node (lf 66527500640313) (lf 8707529812508821061644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691175955) (lf 83567984271384) (lf 3691175955) (lf 3691175955)) (node (lf 11511308765289750364184) (lf 1134990677302951960) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1585320401457250336) (lf 14966423564) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2105591) (lf 114359142055956) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 837768497676632116) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 9297969746852769595420) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361843598311524) (lf 1564760) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408159) (lf 115461069619256) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 129755526299716) (lf 155659)) (node (lf 778263) (lf 927841589735833654) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 8043744272225569259548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 945857083193573432) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 3277145) (lf 7748569357542543196210) (lf 900803497552822404)) (node (lf 10994736874783047434250) (lf 1117010368419266646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297862) (lf 9150593965840568942644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936101522781798452) (lf 93467615510536) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10134659219) (lf 107214463729699) (lf 8707773038774536716358) (lf 10134659219)) (node (lf 134702859493557) (lf 117661166649360) (lf 134702859493557) (lf 134702859493557)) (node (lf 999917328870719638) (lf 8265123242996786741326) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615731) (lf 7453313345080875483148) (lf 8389615731) (lf 8389615731))) (node (node (lf 48929945329673) (lf 837759151358033948) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 837753098675372056) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 891794096455729172) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 7453367392674450538516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3440955) (lf 127557308317776) (lf 1597587)) (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 102259682132014) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 1044942872669577284) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 3162467) (lf 1098981675520393272) (lf 13624369291)) (node (lf 25841409253391) (lf 810731499300257808) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502292496) (lf 8265105215404137693238) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980549813) (lf 846774595607740424) (lf 16980549813) (lf 16980549813))) (node (node (lf 29139004465157) (lf 107214597963792) (lf 29139004465157) (lf 29139004465157)) (node (lf 30239992635415) (lf 981902372551442448) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 630578720997998600) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072701) (lf 7674728317161321299980) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 1116999920441557020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1135011022429913244) (lf 8043708241229526974488) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906709733) (lf 1098983322371915796) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 134151559610406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3342661) (lf 945859286981558310) (lf 1105927)) (node (lf 319523) (lf 136352864952440) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 1008923970718318638) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317522370640) (lf 1062960569982378058) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1140973579) (lf 3408241) (lf 1062957276816310340) (lf 1140973579)) (node (lf 92487031319406406267060242) (lf 1134992876326060048) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16309215443) (lf 119860189937740) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 945859284968292360) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876933) (lf 734172511369134104) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 8264843990133075312664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1004418174752014344) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 1062926485121859596) (lf 16980549869) (lf 16980549869))) (node (node (lf 12550627467) (lf 119857706909742) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 963856087935991836) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 13289119814) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 111062620389426) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 1044938479589195826) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 136352529055820) (lf 15503515783) (lf 15503515783)) (node (lf 44535523139655) (lf 963880283500363828) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 129757338239064) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 1099005865044639848) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 963869282075574288) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443285653) (lf 981897974504865868) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543862660726840) (lf 101164465455116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 7600869289869380583448) (lf 12416639129) (lf 12416639129)) (node (lf 141302345375905) (lf 76972190007308) (lf 141302345375905) (lf 141302345375905)) (node (lf 2056439) (lf 129752305074196) (lf 2056439) (lf 2056439))) (node (node (lf 12684861595) (lf 107214463926324) (lf 12684861595) (lf 12684861595)) (node (lf 12027664488512300269574) (lf 837755297698627612) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 15570108511) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 134152767569976) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 115462009143366) (lf 1138821)) (node (lf 1319055) (lf 981891933365026870) (lf 1319055) (lf 1319055)) (node (lf 128107132035271) (lf 819754091852234798) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 1062950674377728056) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3391835) (lf 945853784188928050) (lf 2885787659)) (node (lf 15772115115) (lf 1008926176385433690) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 9150422830154240180278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 107761266884616) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 119857706909763) (lf 8707809069770579001418) (lf 14161207443)) (node (lf 1098981675520925874) (lf 138551887888400) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526963769431) (lf 9298167932724164952142) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332443) (lf 8707691942095406694412) (lf 8255332443) (lf 8255332443))) (node (node (lf 48932092846089) (lf 85767007789084) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029098) (lf 963880281621315608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 936830092729516052) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 8707773011286746021908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 127557442535506) (lf 1409359877)) (node (lf 6509830173) (lf 1008913531397734458) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 123158724870190) (lf 50033081278475) (lf 50033081278475)) (node (lf 909391) (lf 945864779774967878) (lf 909391) (lf 909391))) (node (node (lf 15944059559947) (lf 3309923) (lf 8707746009480191049784) (lf 15944059559947)) (node (lf 1466419) (lf 927825091356721168) (lf 1466419) (lf 1466419)) (node (lf 14027440328) (lf 109963645648954) (lf 14027440328) (lf 14027440328)) (node (lf 8121147507) (lf 7748434226463977652232) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836931262867980292) (lf 10939367440) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512781245968695318) (lf 1008926169741606928) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16846119115) (lf 9127583752) (lf 16846119115) (lf 16846119115)) (node (lf 208915598884980) (lf 8707745985290935238668) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1946378259) (lf 107214463729710) (lf 1946378259) (lf 1946378259)) (node (lf 2621496) (lf 9150548914451132366872) (lf 2621496) (lf 2621496)) (node (lf 15906676933) (lf 12819185706) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 107763548586026) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 1044926379995103270) (lf 4764803079)) (node (lf 1400995) (lf 113254932774947) (lf 1400995) (lf 1400995)) (node (lf 59928820162635) (lf 1117012562409111598) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986913395) (lf 122609505861712) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723147) (lf 3506545) (lf 936859785784590410) (lf 5301723147)) (node (lf 102816485367955) (lf 13422149648) (lf 102816485367955) (lf 102816485367955)) (node (lf 16309182611) (lf 963883583377424462) (lf 16309182611) (lf 16309182611)) (node (lf 9150697582724241866934) (lf 936823495189987336) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147990677) (lf 878300893584719896) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136309) (lf 837753097467314200) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1044940126038065160) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 91269397528596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15944730714125) (lf 123151745310766) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 1134992876326207516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 13556768842) (lf 16040911015) (lf 16040911015)) (node (lf 3244315) (lf 127555295051826) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9739988966106397196292) (lf 3342673) (lf 7748515314347014651954) (lf 9739988966106397196292)) (node (lf 1908903) (lf 981897979403911246) (lf 1908903) (lf 1908903)) (node (lf 61028197556239) (lf 963869282075770932) (lf 61028197556239) (lf 61028197556239)) (node (lf 16309182643) (lf 1099005865245966440) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728584) (lf 3416479) (lf 7674755369545411149892) (lf 10035389081661512728584)) (node (lf 1387139475112869908) (lf 1135006070465789968) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 65426915254355) (lf 981902372551442508) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775456441) (lf 111060070252556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 981891931351760920) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 9150395792063801491480) (lf 16711622837) (lf 16711622837)) (node (lf 942181) (lf 12819005460) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 846774596413046804) (lf 2023647) (lf 2023647))) (node (node (lf 12684894365) (lf 981883685752750132) (lf 12684894365) (lf 12684894365)) (node (lf 118211393167559) (lf 1008916278163537948) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 15839518828) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309863) (lf 13960183888) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 16376103028) (lf 90117)) (node (lf 270363) (lf 1135006073083625524) (lf 270363) (lf 270363)) (node (lf 127007083520135) (lf 981870486714155036) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960491) (lf 945847187588923430) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268778631) (lf 3293523) (lf 8560181060790966075442) (lf 10268778631)) (node (lf 1908921) (lf 1135020366734786638) (lf 1908921) (lf 1908921)) (node (lf 131405666967755) (lf 7896134304032744914996) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329415221) (lf 6789032397843495747592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422724115) (lf 3383707) (lf 8560226106682844512324) (lf 3422724115)) (node (lf 103916265447603) (lf 1135007169977434128) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 1117012562409111628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284712) (lf 129751768203276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7896026202252887867526) (lf 1134996726496591896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 7600878297068635340824) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1004396185324437524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 7674674278363839266836) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204359) (lf 3473719) (lf 114362765934666) (lf 1204359)) (node (lf 1564827) (lf 1135007172595253302) (lf 1564827) (lf 1564827)) (node (lf 128106595131529) (lf 1008905279020367918) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 134153237921908) (lf 7315742797) (lf 7315742797))) (node (node (lf 9597722763) (lf 3375457) (lf 891816092660973624) (lf 9597722763)) (node (lf 1400973) (lf 1117015863829921888) (lf 1400973) (lf 1400973)) (node (lf 6510223439) (lf 1135017069474971702) (lf 6510223439) (lf 6510223439)) (node (lf 16980582645) (lf 9127526408) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 89620666875920) (lf 8707908152260916215888) (lf 1220629)) (node (lf 1499191) (lf 136347495530512) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977304) (lf 9150593984532266614870) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980598971) (lf 945859285236727820) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094462613) (lf 963877533110681628) (lf 101715094462613) (lf 101715094462613)) (node (lf 139100906021045) (lf 927825091357147160) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 105013293285396) (lf 1876069) (lf 1876069)) (node (lf 3408135) (lf 12617826342) (lf 3408135) (lf 3408135)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 16375513176) (lf 9463472261)) (node (lf 6509830161) (lf 13423108172) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 119852807847982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1099000917913403462) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 8707800052675719594040) (lf 9887580933094851559428)) (node (lf 63225475784723) (lf 1134990677302771728) (lf 63225475784723) (lf 63225475784723)) (node (lf 50033618214931) (lf 1008908577555447866) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 846777894142672904) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 117660831105040) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 702645107840745496) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386011) (lf 1004403881100640264) (lf 16980386011) (lf 16980386011)) (node (lf 16980599029) (lf 7748542315054057996300) (lf 16980599029) (lf 16980599029))) (node (node (lf 6107389979) (lf 13423370286) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 14966784056) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 127554758180906) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 846777896961245234) (lf 11208302727)) (node (lf 56628003266567) (lf 117658683621452) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928820162629) (lf 819754093328646196) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986896947) (lf 122609640079442) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 3309941) (lf 114361826476112) (lf 13892706439)) (node (lf 133603213598867) (lf 123151745138704) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728661) (lf 1008926176720978010) (lf 1728661) (lf 1728661)) (node (lf 66528306077785) (lf 7231790286609372577804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910023) (lf 109962102767640) (lf 1677910023) (lf 1677910023)) (node (lf 8120639541) (lf 981868287690653720) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 666609717040283660) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 107762072190996) (lf 974943) (lf 974943))) (node (node (lf 1279039888305635340) (lf 138549404860462) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369543813) (lf 7896017197248293535772) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 14094426194) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 108863999754296) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 115461874925636) (lf 90119)) (node (lf 221199) (lf 109963377926198) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 8043708243428550230044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 1004418177570586674) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 3178841) (lf 909824987169898546) (lf 110511187370117)) (node (lf 1400875) (lf 1008923975214694486) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 8265105214304626065460) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 7231790284410349322248) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570256915) (lf 3539327) (lf 1062957271447437380) (lf 5570256915)) (node (lf 134702859460787) (lf 1135009369000722448) (lf 134702859460787) (lf 134702859460787)) (node (lf 118211661586583) (lf 8043744299713359953998) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 846774595876175884) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31337759301641) (lf 878300893853155356) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414197357163397146) (lf 9150404799263056248856) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1876163) (lf 105015978131476) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 945859285773598740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3326265) (lf 129755928952906) (lf 1335435)) (node (lf 1826967) (lf 107214866579514) (lf 1826967) (lf 1826967)) (node (lf 1044945627757707400) (lf 963870381587218478) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944845590604) (lf 1004417079266902084) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 3490145) (lf 103366441762872) (lf 11476787339)) (node (lf 1941645) (lf 1135043456478969976) (lf 1941645) (lf 1941645)) (node (lf 53331750395921) (lf 1116992771199696950) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114357) (lf 6567806576947399835656) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944596496389) (lf 98966985670672) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772698647) (lf 1008919572671741968) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 9298167939321234718810) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 1098981672567603212) (lf 16846250171) (lf 16846250171))) (node (node (lf 6789122479188201341064) (lf 1008895937198424092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685058205) (lf 1116976278525280280) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 1044916484390510612) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 11140792358) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 846777896155938854) (lf 13221601413)) (node (lf 15100813465) (lf 119860189937731) (lf 15100813465) (lf 15100813465)) (node (lf 129207314768011) (lf 1008919572671741998) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449944145) (lf 122609103208522) (lf 7449944145) (lf 7449944145))) (node (node (lf 10537246853) (lf 3309933) (lf 909834889485434948) (lf 10537246853)) (node (lf 92487031319406406334308386) (lf 85767007469584) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512451469747699730) (lf 9150566947541339553850) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 8707691939896383438856) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339658901) (lf 123158389325840) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 702645109854011416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843357) (lf 909801897895477256) (lf 1843357) (lf 1843357)) (node (lf 17249050869) (lf 8707800028486463782924) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550643867) (lf 113262784528430) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 109961632137244) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 13154902084) (lf 7986798631) (lf 7986798631)) (node (lf 3195157) (lf 12617924658) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 7748461271151486107698) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 123156241842252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12248998395249496195084) (lf 9297978767246163886132) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577896691) (lf 127556167467096) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 3424633) (lf 1098993770416734290) (lf 44531361898505)) (node (lf 8929061900174174208146) (lf 109963242799120) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2007237) (lf 1135030264822464608) (lf 2007237) (lf 2007237)) (node (lf 13872496543863466164312) (lf 91268860657676) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3691175943) (lf 89620398833688) (lf 3691175943) (lf 3691175943)) (node (lf 12416639157) (lf 6715425574329711493144) (lf 12416639157) (lf 12416639157)) (node (lf 12986944728738332016672) (lf 882782499154460684) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2105583) (lf 115458653700116) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 98961147199523) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630151012359) (lf 900819991501651996) (lf 56630151012359) (lf 56630151012359)) (node (lf 136904835915977) (lf 778328) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473695) (lf 12348751928) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286739) (lf 3195187) (lf 134153572876356) (lf 286739)) (node (lf 10551960966120767406094) (lf 963870386754863158) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 114912455614661) (lf 8265105201110486532124) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 105015709204536) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3293529) (lf 936846584934170674) (lf 1138699)) (node (lf 10994736881380117200906) (lf 1135024764781297750) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191291231262545068174) (lf 9298167918430513791028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250566708) (lf 97865662087176) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10403094675) (lf 100066497421366) (lf 1044943972181147718) (lf 10403094675)) (node (lf 134702591025301) (lf 119860189937680) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 9150566958536455831630) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615723) (lf 7674674273965792755724) (lf 8389615723) (lf 8389615723))) (node (node (lf 48932092846101) (lf 109962102800412) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 9150422813661565763608) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 1004411578487455764) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 7748515297854340235284) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 129756331606096) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 981886984287633466) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 1008908577555300398) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1062957271447494724) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3195235) (lf 7453367412465659838520) (lf 13624500363)) (node (lf 61026049810471) (lf 819738698689216528) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573321) (lf 8265123229802647207990) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443547829) (lf 7305712368694143107080) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182728842672787832836) (lf 102265520603152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 1008923970718318608) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844702937114) (lf 860268901815189512) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 68727732084845) (lf 7748515293456293724172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302635278472) (lf 1134996726765027356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564859) (lf 8265069170114444247064) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 1099000914557960212) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 97867943788586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 103365233803302) (lf 1006706695)) (node (lf 352291) (lf 136352865214584) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 1117010363385823278) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317522337872) (lf 945870277333106768) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1140973575) (lf 3441009) (lf 1098986073835339844) (lf 1140973575)) (node (lf 102816619602099) (lf 98959536537616) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134419) (lf 123158724870220) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 103363220537352) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147957909) (lf 878287699444989976) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 9150287705672744402968) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 105012487979016) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 8707908114877520871436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 119859854393390) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 981870486713909276) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 13288333382) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 114361155321906) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1062952878098710578) (lf 1122313)) (node (lf 1035927981061849222) (lf 138549404860492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806795) (lf 1008916279774150708) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 134153237332056) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 3219847) (lf 7453376426261984362564) (lf 82209907356971112272592904)) (node (lf 64325255864371) (lf 981883680853491728) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 1008919572671742028) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872496542763149099064) (lf 12617613324) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10268893319) (lf 963859940656201752) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 7896017195049270280216) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564843680) (lf 122604942458892) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056431) (lf 134150351650836) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 927840490224205876) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 109961632383004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 15571083368) (lf 16712016101) (lf 16712016101)) (node (lf 3211559) (lf 13154877508) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 13288276038) (lf 1204357)) (node (lf 1564833) (lf 1008906383028650038) (lf 1564833) (lf 1564833)) (node (lf 114912455614601) (lf 109963242799150) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 1098983324787834936) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3473755) (lf 8560235103986494619698) (lf 5033271307)) (node (lf 15771984011) (lf 1117012565295038554) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 109963377213494) (lf 1712209) (lf 1712209)) (node (lf 16980549875) (lf 108860778528776) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 123156241842243) (lf 9003074068540780544074) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 113254932774928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 9298276019115222040654) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255332411) (lf 882808890453426188) (lf 8255332411) (lf 8255332411))) (node (node (lf 84626873552489231146975240) (lf 107212853313564) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 981894680130830360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 1004417076045676564) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 129756465823826) (lf 4630585349)) (node (lf 2214797329) (lf 1116994973108994106) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385855918146) (lf 136352864600110) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 909359) (lf 108858027212870) (lf 909359) (lf 909359))) (node (node (lf 42332338626571) (lf 3342691) (lf 7674755362948341383224) (lf 42332338626571)) (node (lf 32439284441139) (lf 963853888912556048) (lf 32439284441139) (lf 32439284441139)) (node (lf 15034097870) (lf 1008916280176803898) (lf 15034097870) (lf 15034097870)) (node (lf 8121147479) (lf 801715506368626696) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931263069331460) (lf 13086851088) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11437512781245968597014) (lf 1135026961187029008) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14698504347) (lf 14966390792) (lf 14698504347) (lf 14698504347)) (node (lf 208915598884972) (lf 9002893890470824935436) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3959660571) (lf 100066497314862) (lf 3959660571) (lf 3959660571)) (node (lf 21475295264) (lf 9298122867041077215256) (lf 21475295264) (lf 21475295264)) (node (lf 16443547845) (lf 14966669354) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 108863060230186) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 6789203553321033809962) (lf 4765048839)) (node (lf 1466531) (lf 113260637044812) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 1117015860944044078) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255348851) (lf 1062963868517261392) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239495) (lf 3539313) (lf 945866985039347786) (lf 3154239495)) (node (lf 133603213615283) (lf 5100650512) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361377491) (lf 1008919579651211342) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 9003056017858387312648) (lf 2039929) (lf 2039929))) (node (node (lf 12147925125) (lf 819744752580083736) (lf 12147925125) (lf 12147925125)) (node (lf 3825655833) (lf 109961363701784) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 1044909887320743944) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 93468420816916) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 123158389325870) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 6715425576528734748700) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 14966931530) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 129754318340146) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188959098322862084) (lf 3162451) (lf 7453376416366379712562) (lf 1188959098322862084)) (node (lf 12416508041) (lf 981897981551394894) (lf 12416508041) (lf 12416508041)) (node (lf 100949364644900102929465414) (lf 981883680853688372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 1099008066416705644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512712200) (lf 3441021) (lf 7748542345840383574084) (lf 10035389081661512712200)) (node (lf 1387172460663054386) (lf 109963377033232) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 48934106587159) (lf 1008923970718318668) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283625) (lf 114358605185036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 1008895936929988632) (lf 14429642899) (lf 14429642899)) (node (lf 136901614280857) (lf 9297969744653746339864) (lf 136901614280857) (lf 136901614280857)) (node (lf 876647) (lf 9932890132) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 7231925398996240449556) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 981891933230809140) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 1117002669220626460) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 16376127604) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 14094401618) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 108864805060676) (lf 155653)) (node (lf 270351) (lf 1135014320561684532) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 1008892084881031196) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 1044926379995160614) (lf 8255266891) (lf 8255266891))) (node (node (lf 110511187370119) (lf 3342675) (lf 9002902918560800620594) (lf 110511187370119)) (node (lf 1908873) (lf 1135020368882270286) (lf 1908873) (lf 1908873)) (node (lf 114912858300559) (lf 8265069185507607035956) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 630578720528236552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 3408255) (lf 8707800059272789360708) (lf 5570207763)) (node (lf 101716973740181) (lf 981886979388424208) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 1117015860944044108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360888) (lf 134149814779916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 7896026202248525037592) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 801722103908155412) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 828743701202665492) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335431) (lf 3506487) (lf 115462277578826) (lf 1335431)) (node (lf 1826971) (lf 1135014320695902262) (lf 1826971) (lf 1826971)) (node (lf 128107132035209) (lf 1116991671687872558) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501029) (lf 134153036005471) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 3408225) (lf 909830491170488376) (lf 10403029131)) (node (lf 1941675) (lf 1117015865977405536) (lf 1941675) (lf 1941675)) (node (lf 53331750412305) (lf 927841584031563830) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028021) (lf 127552476479496) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944596496403) (lf 107212852920336) (lf 9003056057440805912656) (lf 15944596496403)) (node (lf 31339772796967) (lf 138546787221520) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449987498008) (lf 9298167937122211463254) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846315739) (lf 103363488972812) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 981874339434151964) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107357) (lf 963853888912982040) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 81370236518420) (lf 7315726437) (lf 7315726437)) (node (lf 3490055) (lf 107763280150566) (lf 3490055) (lf 3490055)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 129757942218856) (lf 10000343173)) (node (lf 794657) (lf 13423370316) (lf 794657) (lf 794657)) (node (lf 129207314800843) (lf 123151745384494) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 1004417079669555274) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9887797105876965343236) (lf 3178861) (lf 9002947957855609290808) (lf 9887797105876965343236)) (node (lf 32439284424723) (lf 85764994203664) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026183699) (lf 8265069188806141919290) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 7231952413996934955016) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 119857706909712) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 6641530511643681980440) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072795) (lf 105015978033160) (lf 2072795) (lf 2072795)) (node (lf 16980599021) (lf 8707773006888699510796) (lf 16980599021) (lf 16980599021))) (node (node (lf 85232590957988797898440714) (lf 5100650531) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 581699) (lf 9298275989428408090648) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1564860) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 129753781469226) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 7231952437086679138354) (lf 13355786375)) (node (lf 56628540137479) (lf 117660831105100) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535388872717) (lf 8043600170231632674868) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255332435) (lf 1044950569250971730) (lf 8255332435) (lf 8255332435))) (node (node (lf 113259295359110) (lf 3252619) (lf 1044949475376562256) (lf 113259295359110)) (node (lf 6863008549520194945170) (lf 136347495284752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443400389) (lf 1117012567778066522) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077753) (lf 7453151215494289850380) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 109961363873816) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 1008889885857529880) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585320401457315920) (lf 12818939916) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1720442135784570974) (lf 108861583835156) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 1279038238836817932) (lf 138551552344110) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026930679425286276) (lf 8264952078723155656732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032807) (lf 14093639762) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 111063023042616) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 13154058308) (lf 155655)) (node (lf 778267) (lf 100066497495094) (lf 778267) (lf 778267)) (node (lf 8486430125394151096454) (lf 8265069172313467502620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 105015978426424) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004101) (lf 3211609) (lf 8560199075189475590194) (lf 13490004101)) (node (lf 32438747488267) (lf 1008923977362178134) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813078204559) (lf 9298122882434240004148) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681396) (lf 7674512142180183867400) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570453523) (lf 10939293712) (lf 8707908145663846449220) (lf 5570453523)) (node (lf 134702322573461) (lf 13422395408) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 8265105228598277226574) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180968632) (lf 846777894411108364) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48929945346057) (lf 819744752848519196) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399648939) (lf 9297978751853001097240) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 103364025843732) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3359035) (lf 115462680232016) (lf 1597579)) (node (lf 1564815) (lf 927843788759089210) (lf 1564815) (lf 1564815)) (node (lf 1044949476249747592) (lf 1008906378532012078) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484331) (lf 945863680263340100) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3514795) (lf 1044938479991849016) (lf 13624270987)) (node (lf 15906349197) (lf 702645106632753168) (lf 15906349197) (lf 15906349197)) (node (lf 5436448785) (lf 8265069186607118663734) (lf 5436448785) (lf 5436448785)) (node (lf 16980549861) (lf 7305676339897124077576) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 107214463729680) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 1117005965339246608) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072694811) (lf 9298276029010826690656) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846119099) (lf 7305793435686459179020) (lf 16846119099) (lf 16846119099))) (node (node (lf 720660063086346376) (lf 1008913529384468508) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091061) (lf 1134990677303197720) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 127554489745446) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 7231952430489609371686) (lf 13221666949)) (node (lf 123156108116120) (lf 123158725419104) (lf 123156108116120) (lf 123156108116120)) (node (lf 1053962173398212802) (lf 1117005965339246638) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315726417) (lf 1044946171204460618) (lf 7315726417) (lf 7315726417))) (node (node (lf 85771370446980) (lf 3285391) (lf 936856487249707076) (lf 85771370446980)) (node (lf 92487031301390908245950482) (lf 1008892084880637968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 113263120072780) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 882808890184990728) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537345173) (lf 136350381572112) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 7600761203478323494936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072733) (lf 945860934235734024) (lf 2072733) (lf 2072733)) (node (lf 17249050861) (lf 9002947933666353479692) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550627475) (lf 117658683621422) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 85767007617052) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 13154115652) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 107764085456946) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 828760193877082162) (lf 13355901063)) (node (lf 12282290311) (lf 123158389325900) (lf 12282290311) (lf 12282290311)) (node (lf 12249124497688531337228) (lf 109963242995764) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16846332147) (lf 127550328922200) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143082815497) (lf 3449251) (lf 127555966140504) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 98961147199504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1613973) (lf 1135043458961997944) (lf 1613973) (lf 1613973)) (node (lf 13872496543863466164280) (lf 93467883945996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838659591) (lf 83567984533528) (lf 5838659591) (lf 5838659591)) (node (lf 101717107974297) (lf 900818891721572376) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821457) (lf 1004417075508805644) (lf 17248821457) (lf 17248821457)) (node (lf 2105567) (lf 9932832788) (lf 2105567) (lf 2105567))) (node (node (lf 10537361557) (lf 98966985867316) (lf 10537361557) (lf 10537361557)) (node (lf 56630687883271) (lf 819740899189112860) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016103) (lf 1826904) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 127555697705016) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 111063962566726) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 963877534855512118) (lf 1319067) (lf 1319067)) (node (lf 128106595147973) (lf 9150548916650155622428) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1044940129259290680) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3342681) (lf 8560226096787239862322) (lf 1006739467)) (node (lf 90068884532267569981440010) (lf 1135024766928781398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297806) (lf 9298276004821570879540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028083) (lf 101164197019656) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 13423108163) (lf 936859779073704010) (lf 12013707411)) (node (lf 134702859460757) (lf 123158724870160) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553853078) (lf 9298140911126400680014) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 828739303156154380) (lf 8389615707) (lf 8389615707))) (node (node (lf 31338296188937) (lf 85767007526940) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001260109995) (lf 109961363947544) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 909808494965243924) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 8560172037099036901396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3522875) (lf 134154378182736) (lf 1089541)) (node (lf 2214830097) (lf 981891933633462330) (lf 2214830097) (lf 2214830097)) (node (lf 58829174317131) (lf 1116994970222805038) (lf 58829174317131) (lf 58829174317131)) (node (lf 909419) (lf 909835982755938374) (lf 909419) (lf 909419))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7674728341350577111096) (lf 7453250302387237781643)) (node (lf 1360147563759878158) (lf 109961363521552) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 123159329751240) (lf 9150593966940080570422) (lf 123159329751240) (lf 123159329751240)) (node (lf 9298276040563618513076) (lf 7453286321284087955464) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836931263069331474) (lf 13423108112) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 65424633159703) (lf 1117010363385823248) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569931) (lf 666607518017028104) (lf 14698569931) (lf 14698569931)) (node (lf 1711436586065756268) (lf 882782498684698636) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 828750302635262088) (lf 1135014318951071772) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564855) (lf 9150512885654113337368) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 12819152934) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 101166478721066) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1098981674312433702) (lf 1543577607)) (node (lf 417827) (lf 138551887888419) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 1135024762163740718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317388120144) (lf 1004418179583852624) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 3154255887) (lf 3457393) (lf 909835988997062726) (lf 3154255887)) (node (lf 100617462112403) (lf 100059182383120) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309248211) (lf 136352864600140) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 1098981672299167752) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 89620398587928) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 810731499300438040) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 74773166751752) (lf 778331) (lf 778331)) (node (lf 16980549821) (lf 9003056020057410568204) (lf 16980549821) (lf 16980549821))) (node (node (lf 14698373275) (lf 123151745138723) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259950268482) (lf 1008892084880785436) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15638257831) (lf 14966898758) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 115460666966066) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 1098981675117740082) (lf 13745036271623)) (node (lf 1515687) (lf 138551552344140) (lf 1515687) (lf 1515687)) (node (lf 44535523139599) (lf 1135017069340753972) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880243) (lf 134155384815704) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389073414974177288) (lf 3375485) (lf 891820484265033796) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 1008905279020367888) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1117005965339246668) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 107761535320076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 963877532842246168) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 8043591147639215128600) (lf 136901614297241) (lf 136901614297241)) (node (lf 843877) (lf 1044912086343999500) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 7231871355800711905300) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638229) (lf 963869287243235380) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504384708614) (lf 963880281889751068) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241481) (lf 15839256684) (lf 15638241481) (lf 15638241481)) (node (lf 3227943) (lf 13289095238) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 127556637229126) (lf 1335429)) (node (lf 1826977) (lf 1008913531129298998) (lf 1826977) (lf 1826977)) (node (lf 128106595147913) (lf 98961147199534) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 108864470483014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3490139) (lf 1044932977064869938) (lf 2885804043)) (node (lf 129205167022219) (lf 1117012567442522202) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412365) (lf 963880283634581558) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 111059801817096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161240211) (lf 138549404860483) (lf 1044949469739286608) (lf 14161240211)) (node (lf 1098979476296319124) (lf 117653516156944) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882073) (lf 8265123247394833252438) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 891816089708183564) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 927831143905607708) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 1008916277895102488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 945860935041040404) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 93469628776486) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 134154512400466) (lf 1409392645)) (node (lf 270361) (lf 1116999922454822970) (lf 270361) (lf 270361)) (node (lf 99739700883462732043010058) (lf 138551887888430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 122608834773062) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559941) (lf 3178857) (lf 8707773031077955321912) (lf 15944059559941)) (node (lf 30240126951443) (lf 981868287690473488) (lf 30240126951443) (lf 30240126951443)) (node (lf 123159329751240) (lf 1117002671233892410) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147447) (lf 8560090965708674318344) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 113260637044752) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 1117015860944044048) (lf 101717107957927) (lf 101717107957927)) (node (lf 16846119067) (lf 747672311309844488) (lf 16846119067) (lf 16846119067)) (node (lf 1711436586065756268) (lf 7453376395475658784780) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6107144219) (lf 107214597963822) (lf 6107144219) (lf 6107144219)) (node (lf 2621472) (lf 8265123213309972791320) (lf 2621472) (lf 2621472)) (node (lf 1099008067021611204) (lf 12819251250) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 114360618450986) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79187223900077411688054791) (lf 3342663) (lf 7674647268860702900266) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 113254932774979) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1135030259721961518) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679251) (lf 1062972121565462608) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 3178869) (lf 1044946176841678922) (lf 5301723143)) (node (lf 133602810945683) (lf 113254932529168) (lf 133602810945683) (lf 133602810945683)) (node (lf 8929206034056095482002) (lf 1008923977697722454) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 9003074032256896827400) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6641530511650192507012) (lf 878301993096364056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639543) (lf 83567984361496) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 1062954524547579912) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 97866467393556) (lf 1007727) (lf 1007727))) (node (node (lf 10477894764999764770828) (lf 136350381572142) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940561512599404548) (lf 900818891990007836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 13960208464) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 134152364916786) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188963496369373188) (lf 3195219) (lf 7674737345251296985138) (lf 1188963496369373188)) (node (lf 15637880999) (lf 1008919577168183374) (lf 15637880999) (lf 15637880999)) (node (lf 100949364644900102929465358) (lf 1008905279020564532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 3506557) (lf 909834882774548548) (lf 1204243)) (node (lf 11363716797751741530132) (lf 100060658843664) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106488855) (lf 1117010363385823308) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283577) (lf 115458116829196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 1008913529116033048) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 6863008534118911098904) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 14966489108) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 7305712375291212873748) (lf 1958079) (lf 1958079))) (node (node (lf 10537312397) (lf 1008905279020367907) (lf 10537312397) (lf 10537312397)) (node (lf 113812943986823) (lf 1135017067730141212) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 16375513183) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 1540184) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 111063828348996) (lf 286725)) (node (lf 778273) (lf 837769597188259894) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 1116978477548535836) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 1062940778773078054) (lf 8255266859) (lf 8255266859))) (node (node (lf 13490004103) (lf 3424599) (lf 7674755359649806499890) (lf 13490004103)) (node (lf 15637880969) (lf 981902377450422358) (lf 15637880969) (lf 15637880969)) (node (lf 131405666967751) (lf 9298086853637220974644) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306044981) (lf 81372987424776) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5570224147) (lf 3441023) (lf 9002947964452679057476) (lf 5570224147)) (node (lf 134702591025331) (lf 1008908577555300368) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 1135030259721961548) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284664) (lf 846767998806310924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13745439023113) (lf 89620667023388) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924883483) (lf 8043600154838469885976) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925349) (lf 1004400583371014164) (lf 1925349) (lf 1925349)) (node (lf 141304157634784) (lf 882808890990297108) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1597575) (lf 3522871) (lf 13556711498) (lf 1597575)) (node (lf 1237135) (lf 109963646361658) (lf 1237135) (lf 1237135)) (node (lf 1044949476249747652) (lf 1135006070465789998) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693645) (lf 909834883244310596) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 3440993) (lf 936852088934760504) (lf 11476770955)) (node (lf 1548429) (lf 1135030262339436640) (lf 1548429) (lf 1548429)) (node (lf 5436465169) (lf 963870381587398710) (lf 5436465169) (lf 5436465169)) (node (lf 16712114405) (lf 129751499767816) (lf 16712114405) (lf 16712114405))) (node (node (lf 29138736029715) (lf 10939121680) (lf 9003074071839315427408) (lf 29138736029715)) (node (lf 31339772796951) (lf 963883575726948368) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248486510616) (lf 9298276023513268551766) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846315707) (lf 1044938477039058956) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349909) (lf 981891931620196380) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980091067) (lf 981868287690899480) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 122605479329812) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 108862791794726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 134155988795496) (lf 13221568645)) (node (lf 10805813401) (lf 113263121031246) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 136347495530542) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976937) (lf 945866978798223434) (lf 7449976937) (lf 7449976937))) (node (node (lf 9887797112474035109892) (lf 3195245) (lf 1098979471933505592) (lf 9887797112474035109892)) (node (lf 63225878470707) (lf 810733698323546128) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668972421186) (lf 9150512904345811009594) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 7453313342881852227592) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925139) (lf 119859854393360) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418967) (lf 6715317487938654404632) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794205) (lf 882780300131205128) (lf 1794205) (lf 1794205)) (node (lf 16980598973) (lf 936825694213242892) (lf 16980598973) (lf 16980598973))) (node (node (lf 10537361555) (lf 10939367470) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 810733698323693596) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1540191) (lf 7047274535) (lf 7047274535)) (node (lf 3391763) (lf 134151828045866) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 7305739413381651562546) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 119857706909772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255332403) (lf 1062964968028889170) (lf 8255332403) (lf 8255332403))) (node (node (lf 9346855575561) (lf 3375481) (lf 1062963873886077008) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 138546786975760) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14161584277) (lf 1135026966287581274) (lf 14161584277) (lf 14161584277)) (node (lf 66528305946681) (lf 666609716570521612) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838675991) (lf 109964250251288) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1116976278525034520) (lf 8120639513) (lf 8120639513)) (node (lf 1585320401457315872) (lf 9396019212) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2105595) (lf 111060607123476) (lf 2105595) (lf 2105595))) (node (node (lf 1279039888305586188) (lf 819754099167117364) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1630279) (lf 9150395794262824747036) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 14966997074) (lf 8121032805) (lf 8121032805)) (node (lf 3359007) (lf 114361557975096) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3522863) (lf 127556503011396) (lf 286727)) (node (lf 188431) (lf 107214598144054) (lf 188431) (lf 188431)) (node (lf 8486466154191170060422) (lf 9150512887853136592924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 891813887665029176) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490135177) (lf 3227993) (lf 9002920932959310135346) (lf 13490135177)) (node (lf 58827831894059) (lf 1117010366271782998) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532684431) (lf 8265123228703135580212) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316468) (lf 91268592222216) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 82814444134824463330082835) (lf 10939293742) (lf 9003074065242245660740) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 113263120072720) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951430) (lf 9150548944137946316878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 7231952416195958210572) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 900822190256504856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1098981673104474132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3391803) (lf 13959364688) (lf 1335443)) (node (lf 8191210140627507527822) (lf 963872585778118714) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044949476249731208) (lf 1116992771199516718) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484325) (lf 107758515585092) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3539297) (lf 1062952878501363768) (lf 11476885643)) (node (lf 129754989936780) (lf 83565970915344) (lf 129754989936780) (lf 129754989936780)) (node (lf 6510223377) (lf 9150512902146787754038) (lf 6510223377) (lf 6510223377)) (node (lf 139104664461493) (lf 6789203534629336137736) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29138736029701) (lf 100066497314832) (lf 29138736029701) (lf 29138736029701)) (node (lf 65424767508503) (lf 1135020364117164048) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765570287405265141786) (lf 1564767) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9298289549712696230074) (lf 7453367388276404027404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302635278484) (lf 1116982328255512604) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980091037) (lf 7896134288639582126104) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 1062972117538930708) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 129753513033766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882786900221427845) (lf 3293509) (lf 8707691956389057855526) (lf 882786900221427845)) (node (lf 1335331) (lf 123158725681248) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 1135020364117164078) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317522370664) (lf 1062960575552520266) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1171471) (lf 3375473) (lf 945863686504464452) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 1116978477548142608) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 117661166649420) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 891816089439748104) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190661) (lf 138549404860432) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 8043483061248158040088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499271324) (lf 945830694914506760) (lf 138553499271324) (lf 138553499271324)) (node (lf 17249050813) (lf 8707809035685718540300) (lf 17249050813) (lf 17249050813))) (node (node (lf 14698111123) (lf 117660831105070) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 927827290380156956) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 14966882372) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 108863597101106) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 9002839868166017318962) (lf 13356032135)) (node (lf 15503646887) (lf 136350381572172) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 927851486481334324) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 129749620613208) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 3539321) (lf 134153036005464) (lf 44531361882121)) (node (lf 1482805) (lf 927840484519739408) (lf 1482805) (lf 1482805)) (node (lf 2007189) (lf 963883575726948428) (lf 2007189) (lf 2007189)) (node (lf 13872496543863466033208) (lf 97865930522636) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5838921751) (lf 107212584878104) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 810731500911099928) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101206689) (lf 945832893937762316) (lf 15101206689) (lf 15101206689)) (node (lf 2105535) (lf 127553281785876) (lf 2105535) (lf 2105535))) (node (node (lf 10537361549) (lf 98961147322420) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504854511682) (lf 9150404801462079504412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257865) (lf 15570821224) (lf 15638257865) (lf 15638257865)) (node (lf 3522847) (lf 129754720993336) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 114362497499206) (lf 1106053)) (node (lf 1319063) (lf 981884785264377910) (lf 1319063) (lf 1319063)) (node (lf 110514274869385) (lf 8265123215508996046876) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 1044936275599810616) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3359067) (lf 9002947954557074407474) (lf 1812045835)) (node (lf 12550758539) (lf 1008926174237950042) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 900822192269770806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114419) (lf 12617580552) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013723795) (lf 113260637044803) (lf 8707800062571324244042) (lf 12013723795)) (node (lf 846777897163571348) (lf 136352864600080) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798001593970114710) (lf 9150593980134220103758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 8560117989505461846028) (lf 8389615675) (lf 8389615675))) (node (node (lf 48930482233353) (lf 89620667269148) (lf 48930482233353) (lf 48930482233353)) (node (lf 7010609527555859234970) (lf 927851484602286104) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1004413777510744084) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 8707745989688981749780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3350935) (lf 14093582418) (lf 872488965)) (node (lf 270365) (lf 1008908582051905594) (lf 270365) (lf 270365)) (node (lf 58829979639883) (lf 13422395438) (lf 58829979639883) (lf 58829979639883)) (node (lf 909415) (lf 1004417079401119814) (lf 909415) (lf 909415))) (node (node (lf 1155085) (lf 3260771) (lf 882806687940509752) (lf 1155085)) (node (lf 1360147563759845390) (lf 83567984181264) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 123159329751240) (lf 9298276005921082507318) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023543) (lf 7674647250169005228040) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 13423370256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437233557518980268054) (lf 1135024762163740688) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14698569883) (lf 12818907144) (lf 14698569883) (lf 14698569883)) (node (lf 1711436586065756268) (lf 8560172032700990390284) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 98966985670702) (lf 1269787) (lf 1269787)) (node (lf 21475295264) (lf 8265105198911463276568) (lf 21475295264) (lf 21475295264)) (node (lf 16443613413) (lf 14966636582) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 12617859114) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 891803991590617126) (lf 2617319431)) (node (lf 1368227) (lf 138551887888451) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 1008926169741606958) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990771) (lf 114355585351760) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3482023) (lf 945864786016092230) (lf 5301739535)) (node (lf 133602945179827) (lf 102258474074128) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698569875) (lf 138551887888460) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7453376393276635529224) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 107212584632344) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813337) (lf 819738698689396760) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 122604674023432) (lf 778327) (lf 778327)) (node (lf 16980484285) (lf 9003074034455920082956) (lf 16980484285) (lf 16980484285))) (node (node (lf 1286173) (lf 123156241842222) (lf 1286173) (lf 1286173)) (node (lf 1459208065340948484) (lf 1116978477548290076) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040911047) (lf 13557555274) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 11946098738) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3211601) (lf 7305793456577180106802) (lf 13745036271621)) (node (lf 1368201) (lf 963883583041880142) (lf 1368201) (lf 1368201)) (node (lf 43435743043599) (lf 927840484519936052) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 1062977062656868447) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728588) (lf 3391869) (lf 8707755023276515573828) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 1116991671687872528) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 1135020364117164108) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 108861046964236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429659287) (lf 981874339165716504) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 8264952076524132401176) (lf 12416622745) (lf 12416622745)) (node (lf 876645) (lf 1062926485121916940) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 6789203541226405904404) (lf 2023663) (lf 2023663))) (node (node (lf 10805813389) (lf 963877534721294388) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821735768159698950) (lf 981894680399265820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016073) (lf 15838576735) (lf 16712016073) (lf 16712016073)) (node (lf 3260711) (lf 13557530698) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 129755660517446) (lf 1597573)) (node (lf 1269911) (lf 1116992774085738550) (lf 1269911) (lf 1269911)) (node (lf 128107132035269) (lf 963869282075574318) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 115461540249682) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3539291) (lf 1098976173398622258) (lf 2885902347)) (node (lf 1053944578863022218) (lf 1135026963804553306) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465229) (lf 1008916279908368438) (lf 5436465229) (lf 5436465229)) (node (lf 16443662517) (lf 114358336749576) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161436819) (lf 89620398407696) (lf 1062963868517204048) (lf 14161436819)) (node (lf 1098981675319574676) (lf 119852807847952) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 909830488217698316) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210760) (lf 927848736091652124) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 1117002668952191000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 945837291984273428) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 97867675353126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 15570108504) (lf 4630618117)) (node (lf 6509830169) (lf 1135009371618508858) (lf 6509830169) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 113254932774958) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 1044943972181205062) (lf 7449731119) (lf 7449731119))) (node (node (lf 42332338626565) (lf 3211625) (lf 936849883469054008) (lf 42332338626565)) (node (lf 63225610018867) (lf 1008889885857349648) (lf 63225610018867) (lf 63225610018867)) (node (lf 15034097864) (lf 963872580610654266) (lf 15034097864) (lf 15034097864)) (node (lf 7986896983) (lf 8707664918298619166728) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516071190675) (lf 113262784528400) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1135030259721961488) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 860285394489851912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 208915598835820) (lf 8707754992490189996044) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3959644179) (lf 102265520603182) (lf 3959644179) (lf 3959644179)) (node (lf 21475295264) (lf 9150566928849641881624) (lf 21475295264) (lf 21475295264)) (node (lf 1892455) (lf 14966734898) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 115460130095146) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 846777896424374314) (lf 9597689991)) (node (lf 30239724199943) (lf 113262784528460) (lf 30239724199943) (lf 30239724199943)) (node (lf 42336231399437) (lf 1135043453861691438) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 1099000918584492112) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3195253) (lf 1062960575351193674) (lf 5301985295)) (node (lf 102816619585683) (lf 117653515911184) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728709) (lf 1117010368754810966) (lf 1728709) (lf 1728709)) (node (lf 66528440393817) (lf 81373255860236) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1237015) (lf 837759151089598488) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 927825091356901400) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1062924286098661384) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 101165002326036) (lf 1007711) (lf 1007711))) (node (node (lf 10477894764999764770828) (lf 136352529055790) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369576645) (lf 810733699934355484) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 13959422032) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 12617973816) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188963496839159814) (lf 3227987) (lf 7748524321546269409330) (lf 1188963496839159814)) (node (lf 15637733513) (lf 1008919579315667022) (lf 15637733513) (lf 15637733513)) (node (lf 100949364644900102929432590) (lf 1116991671688069172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867123) (lf 76974940848136) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1543675923) (lf 3539325) (lf 8707773037675025088580) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1008906378532012048) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 65426915254295) (lf 1135024762163740748) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641238713) (lf 9395961868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 1116982327987077144) (lf 14429642887) (lf 14429642887)) (node (lf 1116994424628740248) (lf 900819991233216536) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942187) (lf 747678908379611156) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 7748434233061047418900) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12684861589) (lf 1008905279020490804) (lf 12684861589) (lf 12684861589)) (node (lf 127008023060679) (lf 927827290380402716) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 16376389748) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 15570796648) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p35766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c634d1830f652de65c58b7906b60d9c6344b7997162de41ae8b6aa3ab1dc43b3870aa3a705dc28951d1876619b4338839ea2db0f1c304916d2395473e01f83d8a39b085410f81aca397094c05082928f1711a42d685ff0786094c04c803f0f15213e450884ea393085410f81b28fa322843e851c790a21f4e41b87d29157161c2c4872e8fbb08dc0e188a3114a22ac48188f9115a20b43ee8841232e078489582b902460d4c18d51c58c76035415a51c38e2a18a439d865111ee23e446841f38aa612bc2b44067819207cc0338032a3830f0c23183d98b5a0f628dfc099231146f639087810efd46ee1e685610abe104237cc6f90e021dfa8dcc191026d20464788810836b40442d59012836306c410b81b4a36f047c26e51b58f5221228d9c03b07b14176129825520b946c688084691e8d46be054844ea35b12bc2518b1aa35720e48d4c903100d077e2a9856903be469e45291a591f21f7288bc1770365441632990f9a2fe21b2390c7210e3e16827a5c6130c893d0605484509e633d048828f3121f13d067a0845f08ba3d2a7a0d11708d23d028d1c20b01ed46860de85329e63118422e8f30a33f02a4229519d8aa609148958569233721048ccc8ad1155465e38e81c30711465602683e4a32719e408f82e8a2fb160c8be862aa3230bd40818138a31f173402d83f48f5323cc3d4470d80860332384c70d0ed21c228c6c049231707f40665189806e119c07780c4a303214c42343d587860f528bec8c511e222c21eec3c307b945ee12381aea2e30f6431588c990961ff647288c88f2f1e5c47086908f170a4c3fe878b108e0f728b7c6d703020d328b0c0a522c1217e42f88f1108d45860108019014602448aec1a5034208ba8a1c5af00820f724e0c1050271219e36b81810a2521561e4865d020a1332400c73901f223dc47c87be8f9f23343e747e98426226447c87e88fe7217c47887b28fe31bd437d877e8f37012c1f245738ab615ca3c7c3cf0f1d1e4e3c981a702b91e4e075822f034605723c7c61b01661142236c72b073103ae0898111045d000e001916b01d60aac01c84ed1ee103ae8b5803b2301002640888f111b9001e2f4846d0fe1000e00180d501d601dc06b8039006a0024002916b000e45741e591431ed2219c15180c91eb645f43ff88010f1e1e4c3f9885510fe1e6c8bd8f591eca095c03784130bbe00cc1f2840f0b76134c27a8f731ed61974265486780720a8c7ad89c122fa219c7b2514389da4572898c3cb082612041f2858708a1219e433917a9383104c5e54007938200d4003916f22e245848a141f383d207cc064822f022244c2003c0350796001c8b783e5231240c420a9016a3134584209901ca28709e47d449c18076402480789c1228544c612b80cd006607a489849c1807600e47b18073006a001c80283cd08320a0c4e08bcb16b607cc0649187a29206ca8a1c2791f4944c60f991308ff7096c1869142892b158424a479f8f3e1fea003c009000e00042e6826907e646163fc885b9142216a8bfc903119d3f16478885e90cf204c3ff48538f16214a3cdc0070002171c134460390a611b647888bc8007035407580d70416081401d8037007200d400480070006075c8b58603019a029c0548fc522fe182414888030f36219c21f81df08da1f84435c8d710d545fe155902a9f8b0aac7e24fbd85564102301d16b03ae00d406680a700423ef48bf83cb0c060354075807701ae00e48c28f691eb63d648be87fd0ffe1e2c3c7888b10aa45ec7b284130bbe103c25f84f50ac6148c7b6518589da45fa8c1c8f10ff946061559010a2ff45748b54861902621828bec007000617fc148482b8f3e20aa440c797110145ee004800122f317141f951778bd222fe3c788bea2e717a42be868a9f7b03ac8b98fbca2eb16d48b05173807200d48b7917122c213b47b4516f807216d48b74fbd8c0600ec7d28279201d20563cb881490271e3c42a460383ae0354075803b007200d400380010c06204c2e382690fe21e2c45e916b22e603340538f5b05563f142d284f10bd203340538fc70dc63f02409c03b006a45ac40991730b6a45841518fbca2e70a8c7dc481385463f0a3d0c7f311e6204a301c0d501d6082c10280370072001c001800122e6171c13487f30f1e1ffc14885ff0c06194446887a10fba077a8b9c0d501d600d40038003000245ac8b9917122ba0f2c8b082ab206617fc14887ff0f1e1fcc13485cd202e10541f2515d807645728b9c03b22e216d48ae5171807600e4807916f89da3dba8b6c43f22b2200a8b5c03b006e00e476f84ed1de945a6315916790be23c4462516591e61fca8b1c2a71ff145861e5841f07c9457e1418fdea2bb0a9c7f9515b854e3ffa8acc79b10cd455e3f988f30ffd455647887f0a2a7239440051518b8e17a28a7c0fb229b22a43e0c8d70f8105fe0bd817f0065452e0be8179006545260b981710065451e06a80f8a28b0c1408a82e897170d8c1aa83611715450e08a867105d145065d58d050a3633f289fd13f217a11a4859513f88c2117c85c513d88d2432a89dc2570b220b8413951379fbe44dc80151398ede1d9c14b839ca26f0bcc7e5513599a612bc586513380ce44c6035822ea25f0dc40ba81b087af0f0c1eb512da25a44bc01b8edea25f3a1c896c039007a39fa895c2450775) (ReplayFast.packedGroup 6 0x491631c9244a4e70354937527180920332937c3bd249e03da936c63b24a249ae9208650a4b318a40de871508661cec92c8532a4d31cec933c7e511fd499610c82270359498e0ba834ea45b48b42b451a3a346078a930c167033d497e31c847ca4bb177c207525b8e2a14ca92cc83711f9495e1fc8492a4ab0fe424b87770a29494e11c8568a4a308dc1de524f8f862102926c78924971f2409b5249877a491e8cd8568a48b035c23e5243919a194a8d3c1e3234e15a2920c84311b548fe91d856a8faf1f5c420523d8ad248ee8cc88d8a47321b43de52378f821f8291ac8811099487643d921ca4671c54298523188be4022917c227036548b639d92279176229290cc1f3229a03e28fac84f0fb11f9e2ee87e6a3c300cc0a081aea3af1e8c45151cf80be018411751b98f321f628a7c4af229e07ca8d9c21311691f1607b86510f8a236a8d0c5af243146462718866a2f3091c913517387f214528b8c71511a945b606b80f89217060436b886709a20d4408f82ea921323343284907823e19e4175490591761cfa481c7390b561cea033c04900cd24061e791f4900b094c40248f9878645c247bc5a722e523ce12891e083bf08e40ef48f1807246e2476c469239d239601d91d691c302848b643d987860f6246bc3c3236523562aa91a0915b0f148bc48a180824642149c25305250a5612982948523094c1484443878e110a44ec241228d15a62a9856887df0f141f743f5878a0fd2135c25104d509a6128826884cf0944133443f878e10fa168c25505a10b3e12a82ce85970954165484580820f5a265c3c909950fc61e283f087e70f141f943f7878a0fda263c3c9098d13261e484c88a5f155429745338aaa14ca23ec55908f91e9642287a4908721144214835908a20d2413c845104d203e422880e8f8b21143e24213915a084a02ec8ad00b91f8e45687e290e722b44394837915a22723e1c8ad0f851f5e45687d6802b20dc00a47bb906e1eea3d8c8370f61205e41b88168f3322843cc48939142224a3dcc8a10f71220e4508882919b235c46a487191ae21c2405c8d71015206e476881a910f23b4443410f91f2043a45dc8f911ed226647c8898905f23e4417481991f22062458c90311611e8e48187a2912f240c44b486d920621b2416c90310592076481881c917323344704891919a22420e2c8e50389218e47288628f6f23943db488d91e6223243bc8f310ed1fae47887ea8f1323c43c4487b91e221ea3b2c90b0ec922de4828764916b24243b248b3920e1d92458c9010ec9160e45b85828fdf22d42c147ed9166160a3f5c8b10b051f9e45d85828fb322e42c142138fda084a3e3c7eb04251e963f782128f471f9c10941c58fb20712087c7c7021d01763d2805c8f3b1e8c02e40158f3a00523ccc79900291e563ca80148f231e4400a478d8f1a00523c4c789002914c62aa85308a07155c28145078aae141a282c5570a0911ee2ac847a88ff156423f443d878e10f2220c3c7088110ee1e3843a899b0f2426645658aa61592905c2450acd48061d99200a3a7157c8e951ef84b247ba8f4c3b323d107ce12181f2a39718248e551af879e46ba8dbc679236d467e1e7919ea2870f0c8a14f41879e3d028c7c3c5231d46561e591948f370f2c3cd446d876611b224cc56109310f961e583e488ab0f3c22a444f879e113a226c3cf0899451612d91448927158424944918ac2124224bc561092d0d2e1da834a869f0ed41a74351876a0d421cfc3b3073d0e661d98398872f0ecc1cb427384ae09ca172c25b05c90ba612d82e889bb0f4426e440f879a103a28bc55f0a2d14562af85148a27157c2894349876a0d221a6c3b506990bb612d82ec85cf096c17342eb84b60baa14fc259053d10461e68410881b0f342064409879a1022205c3cd081511461e7845088a70f3c229450f8abe143a288c55f0a2114fe2ae853ea4130f34905519386ea4822433c55f10cd45d612d9192a2df0ed48b7404b809645d2915c5b30d691f5647687d4a453082c0ee5227829a06b2912c04107b5488e8e383daa44304148fe521f8b221ad290ec8dd0d1d22264568888904323b4410400980120b3290dc1cb04014866347921787b6485642788e2a427040c8fe52118fa2238a907c24b03654836031806f0855482e03785df08211c7e12d87230e3e0bb21edc3c307b548261da86cd02ea0d322b3c5530acd46b625491aca273074489c51f782ee47da903c237240b06ec0f05203847222bc0f087e5908a1f928f8c24523e1480639183988ad7154c2b551ff876a05d41a448eb91da23aa8fec3c3008204dc8e383daa3f70f441e584f2a3f307240648200a3ef157c36983ff0a2947d6215842f090210428f9cbab01822b028f8c5530ace466c1de51ef879e186c2d0439b87660e6a8f6c215043e06aa402c5ff0132160c14888bb0bbb20dc40245d98bba17643bf42cd84aa0b328f5c247035547a6391839aa3cf171402c91e58bd201f48bfc8c30f5f22843d74807a2fe201a8f1c0d5056d47862e586630666160c135879f11750e761d9839ca3bf0ecc391839c98d31a1439c40c3813217fc0618c6923b147762d485e8a3b713dc29351d984a602641494f15885e10ac24384109dcf147428d8ce89dc33b9c0cc81911dc13b9e78a818f1dcd475e2d483daa37f17fc1298099237e)) (q (ReplayFast.packedGroup 6 0xa7a331c8bf115a0fd433486670cc601f42f486390a06222445a48bd917a0f7c6d84e4f8b8a0f147274db19b6a22f42da85bb1b6237a2727c8530fd622b430485ff08de11447274e13a5ba17a26d8ce1b0ef608a428a8dd11c261dbc3bd870319be13dc6d84e6b8bfe1faa6d8c4df1bc504766a68cfb023a2e926d4c609087d36765d5835b1955358617782e69aa700e46bc4d4d89ea450428c851d175134fe2c784509a67040c17a8da3242223c245ecdb51cd60f9413b93c1083e13b49e18d9d1a6635646a988bd09d6358245ec5c50b4e1b8c2f488bd118221ec45c8da31a7e4ea46a684f7020a19742654da38b4e0bd47394d9d9cd60f9413b93c1083e13b402c84eb279636a46d18db10b8a169c37185e9117a214c1fa84f709be36729e5cde91bde00e40c893bf1bf5384e13a8e12a7930fd42be84caa78f132c9e2c88110b14f0e6da8e1b1ba14f0670d827908592cf628e851f16652cd659a8ac10a362cf29dfc5a70dc6479a9dec2e51b794eee2ac80df04254ee6409878c9cf30d745594e6b876a005c026804707c209cc2ea8d791cd634da739c65f275539ae114876f04361dec27581ad0e0637bc6f48dfb03221b8c5cf4e1b876a38562ef806f04e5384e7098e151ce61b947354e158dd21b9c73c4e139c2638543718e1aa76f024401080cca76b4aec0f053b3833201f29d8c5c507dd467e29a919ea75f019420753ad8136031a9d5c6e30d1d4ea61d983b5274f047c33c82eca74b183c31853a388464e8602383e4a73f0a9c190480f901e1d929cec13724221a3a9cdc099018d4e662ff91d8a72f125420853958db60dfa9c9c5c5272301641fa538f8ede1dec385538d8b8a47729c5c84f07b54e262e9840ea70f19a408684caa70b064c09b538398c20d6c5b6538182a606ba9bfc63b0ca1140e28e8502a6fb1c5c458537b82de1b1415d835506724de61dd881d107149be120926ea6ef210c3b25375a6ea336c2538b14a6eb12bc2518b0ea54319dc95053738e2e1cea9b8c0c1046a078a9b7c5bb0f354db62f192ed08554dae3088630a6d3087c29f52a581be4a929b3c8810b054d960bb81aca6c7466441b8569040614ca9b0c057007601f48da83d6a6bf1e043518706a6bb1e14383524fa49e0efa9adc1bb0e2e0e229acc785097215ca9abc6c502de0cea281c1670d76140a9aac82f116d4d4e15c867d063d489e913873e9a4f147c28d8d26a6a3452c01982d506994d3e16c839aa69b1af41af86eca6970d7c0b293498d7a0cea9a3cb9d1dce33729a2c1810a2d4d0e38a922ca6834cfc66f851f17314cfe28c851b173d071e0e38200823b147c8a04119823a0464117533d89ae153a99dc4cf0a1d4ce60a38032a66f0564100533582ca059c6535333847a0d841dd53318e2a4a5289dc1cb07390d0e89d8342a65f4cbc25784a71a2d4cbe59e84a316594bd60b792f4a65b12bc674532b85de4bf489b532987164c9e417883a992332441ee5325848a0ef2990d321167a12a45915323839647a2990c4af095a341298fc35516014c7612091c5235220e41df531b8c5208e42548569121248b298cc23501824ada955c8b12555468e11a87c30fc6468a98bc16f0d8a084c4128338a62b05040a880328f8f1f1c07b5313899e144a988c5b70d694c3e02b826aa61b04b411981e0a61708e4984c4a90ad14c1e38a873aa5cb4b940f05305808a0242981c87111514c061a486d105d54bfe15d9196a5ef05bc97b52fd822a0b9297dc82d232d4be60c08514a5ef155c36282bb104f0ce44138764989b035c06a8c4ca5eb1b1419c52f3914615a28f0d1e1036606c40a89148a3c3020c044914923c14bc6011815ca5df1e9443a52ed80e603e2975c22109294ba638b871519954b9e93381e2a5cb1f8c419526983761c5c93481e2921322a43ae8908a5c7015c2e391b8a5c305dc8b952df85720d3296ec8bf0fd94b6e113834ea5b3133c43352d790261ed296ac1bf07114b4e06292d18f762142967c29300ae49fe3cc8802a4f304a493c4c918bd231fe45f884895ef49fc63f8af70952152c64852cd8e560a641ce52a387664a8a965c39d01be0a2c94f52c98faa4b1e41e83bea58b176c20752c3906e06f438a821309f614c2960c175035d4ad614b92b4a57f0fe421352bd877a078c95dc7e310814ae64708532a56f18a43e252b585be00ca959c6750db14ac68cc8568a52f06ec94b52af838e072401952ad82ca067a1a1c34305d11f1e3e087c697cf22644374af795ee152c5f352ab919e1942924c0f70f8222a40f94af799222bdc1219248a5531b3c3bf52a788664a9631f847ca5471c9c1cd92a18cea1dfa94fc63f05694a7642091990ad5325601f80c6984b1cac1ce4be7a53a2f9c2a48c9497cf2bdc5f38c7f018208d43148c250f8b035431d87c4a53b2bdc5f38c7f1922030411a81f311521f0407b80d518494a6e06a80f6a5330a2c8e252978e2e0e2a94ac3bd25271cec0a4c8bb107504f60a4813d00654a4643988b4a51f22fc3da528d829a06c2945c245249148fe91f8650a4ef090c93b527f95ee49fc5f3823524a221043e187e318fe03048d15289841649ba943d1a90f794a1638e84330a651f5e1dd87d7033d4a0e8a5834ea503037c23f527f895a31fa93ec23724ed49ee396853ea4f306e40f05277895e492293ac1750699) (q (ReplayFast.packedGroup 6 0x16fc74d825105d6174c1c0838d1d4a3a442d387e68887011c0268e87020a19741f08019002e110c75387d91106456426684cb0a5613d42298e9d1d46507427b846f28711f6602384431d4e16ac0268e87020a19741f080350032005c1e488e30d1e1a4475185251d4a298474e87d909961fbc27b85d31d351f6623085fd013621fc4408863283a11bc52087950fb20fae2df83eb28692986082865d08a614ac2a084cd110a1f4c09b851f0c52334a3cecb3d166914962d393aa896b011c0268e87020a132c3f784f70bbe3a6a221c04705523a5a1f6c05b04d1098e023804d04c604147434263808e01347439443288a163c32e83e107c6011c01a83c904c6095417a8d3b1a6e3a7404d87ef110a220443d87d3102e005446e8137059a3a8c74b81931b463a5475283ed0b5650fc75343ed8bf6160c132827d1d1d098e02383ed0f3a51142c785fb0cba0f841f1804d006a006c00b83c91d4e3a74749861101363a443f7888510fa21fc44187d30bba005444688631d2e3a8c8a984430fb2098c74a82f72709098e2cb85fb06060bac1748381067a0a541318e8e88873a8c3ab860b0c1a34dc69d858f0b4e3a94221852b096a064c74a86f90bf112d609b81330d0e075c29285630a9d110e7518d371a76163c2fd844308de50dc74f943d096a3a540d8854103262e6a3f7c3e1008e005c26591531d451e761298ea70c223a421f6d4450b2e163c1f080470036005c260879d07da3a747488e931d2e11841c682ed1d46219c8a98a6087db16ac2fd865d07921fbc1f687ea8fdf1e7401a8597008e006c3e48e911d263a5c1c682eb05de0c0c09b944b1d290fb63ce8035288a163c32e83e1008e005c1e4887b099a132c27a840f0fde511c3c483ed1d9e3ab476b8eb3071a118465c544781363a723f7d1970e3a070c41988370fde1e2404d85328fdf0fb474d479d806a16ac2fd865d0792094c3f7879d0fd51fbe04c8253006a16ac2cb85fb0cba0f84023801b002e3a4c74b87ef23b20e0417582ef0606513474a479d8132094c8c191d90f3a0a42a22c5970bf619741f08047009a00d400d80170792183c30d9447288a0ae47438ea71d2204142d5825301321fbc74b91d905220e0417583031d2a51343ce87eaa89b011c0268e87006a1f2409b944b83263a8a3cec3c910f61e2426684cb02da036c13183ed232e20bc3ce5445802e006c01a804d008e0f84a23861b0c1e163c2fd865d07923a1c7538e911d2604142d5825301321fbc1488ea322a6132c4428881102e00542c182cd04c60c8c1398e8ea2a713d427b94448fdf163c2fd83c91006454c44187990fde132c27a83ed2889511ea2394499d260bd4743544785de186c30785970b1e19741e482eb05d20e047438ea71d22041417b825301324e6474a8803067a220c3cc8e8f0996016c27a9445881e3a6aa21c0471d5151061c09398a87f1d5ca1ec6310b1e183430586f927d950ee2e9840ca873102c74d543788de11c4a1ac40d1d3550ce1c0838d1d260bd416754318dc61482a17c6290d1550b630d8452a857026c23080c4a83b026c2fe941ca8530e041c693991d21509e2e2805907e550962e3930ea84717142f45421a2ca1e32a0fc081018204caa0ec461087d506e19e82e8a8331f4c09b541788d20f72357c7710ed21abc3ac53458dae4d12a0ac5870b0a1204206802108a1504e204841100ca10ba8b4c09b0bfa11848b4843ea8230a5c0e88396a81f5014377540d877a1e8c41c540b846e4af2a04c10d0cd21332a03c19100f9501642188eea8071bbca00c8ef10860efa9ffc481015214d422753fda7f235929fdc7890f914fe61538dc4a7ef10642fc53f587560c829f9c5910b1217e29dbc043276d4fc691a84caa7df155c26553ed8b6217e29f5c35d06ce2d5a9f4c01b004602429f3c01b005203329f2c5c500b201ec25383f2a7c71ba42f453e190061ee49cd4db5820a04da331cdb504f2198a9efc597053d378e08181051b7a4ea46f153dd80760f6c8da807aa7b7216c3ec53d990a6211c1ed53d78f2e21623f3c6090fce472a9eac03b10a221243d888bf00fa0d7c8ee48bd8f6201f2331c8bd0cc64f4e6f785a91b95198e45e86631b694f462c78630a7970c849e58318a79f04343c453cb87660ed49e0c11505d94e569bf880723c53d063078f40a71713bc6fd46639a5e198a8fac103026d450602c807c9ce7165c35a4e4f830a4e52697c2a91b89198e6e5938b1c36393c6e88df51bde197c13b8d371a5e171412a83c30cc6375c7398db90bfe45043ec4e4fa71637bc70d8dd11b7a37d49d485c507860ecc1da8de30cba393c139858f0b220bb40148115053e35e46dc804104a617fc8fa83da9c9f0f0c1d983b500a20084011806305da34dc2cb88e5053e211c6dc82531c9d4e2e1d983b5271636f49e0802305da19c46fd53c1a79636f49e08dcaa79b01640c7807ca7830ecc1da82730b220bb408a80fd05de37ec6bc830723fa37040c793c0a79736f41d983b505ce0b942c8802304e54e2e9c58deea7870264062538ba7164f0613b8d36a717386c6fd8dd11b9634bc6fa86632716375a331c03b0b8a01641e2825508ba17f41ee884710a2212442987eb0f62198a9c5c5c5078a09547398db90bfe45043ec866909c2378a96ec58f04e5450601d938a9ce70ecc6d8c61b0166) (ReplayFast.packedGroup 6 0x4a72a65c01929954de69bc934aa9c700e474c54e1896615ca38cc7190881537e08a82e8a53b4a7489554dd82a60c82a6dc6bd0de1535e01d94d6a9b31074032943aa9af01eca6ad1b511ad234e47588d29e3f3c7c22e8f1aa9a7534c80384611de9534e234845d1df1534623184671de9533e80484691df5533622f8f28a9970084048511ba21e446c22f8f56a993045c17454c79d9e01eaa62c0650819530e32f8103059d529608182cc91cf239c377406784ae019a648c5a919211f9e1e387e6a62f155c98b48f98b5a23e29cac24129490d0e31d939480d701ac1a15319895a4c62939c24124e5516e2d6945aa957173ca55524984864922a2ac03f28a953062d4922480130bd400443eb8b8e0faa953c0df254d4a160e19284a537090494d54a782fa529a221c175088552fe125911691db0f0c47648e587862392a5ec1cb073d52ee2d488d6a9730264a5bc5ff052152d62d783daa96714d422952f98dae4be2a58c5cf0ba21dfa9d1c5b5274552be2da879aa6171af419c53038ad24c0c23f52278c52489c98554ad85ee3aa2a55c60b0b621682a54c069045d529e136834ea94b0edc8d591e292eb4a84175497392e625d42d054a3846e090411e8aaca9431b6c6a68cfb0a3e2e92551ca8f0a362a8aa4fc5530aae348aa4ec6410b41526e3b98494a49303542579248a917035c253863908fd4f96058853b08a54cfe3c08702a5e71aac3844e0b837a382a731c23903c1382e11c81e29aaf0d741ad8bc0859b197c1664d5185ea36fa21cc4eb0871258643d84ca8ccb13dc9c3443988725222280c30705d110e66db827709c210e49c283e70bc610ac6e785a900820f6c42887b1108e21ec429855b0abe19940c88d5109ee04142808cdc8ccb214c02093851aae51849f28e588a0308fc73585510322146c6a883ef099618e425186610cca22c497944398246087411581ad270a0f9c2f1842b1b9e16a402083db10a21ec43e988471b6e1db42ad855f0ef215742b08b9917362e5c5ce896109c210e407e81050206398c705933f0ce21c2c355941a88730fa41e285510266512c3c48239037a10e4a458d571cc601e428084a501721f1aa45c55109fa13dc3f4852ea8ff19c435a547d80020f6a9b3c55b0ac212ea6d1d36709950026081865f0012368aa3dc7550d694f3601c93cca70b157c2b0947a814f010c05380cca59304149c251b789da35f28a7c08f03653b3e8aa87a69cd7157c2b0947c94c3157c2b08a609b671ec442e4b7396e63b3c5bb4b738a32147c5b94da790a6463a6d0c243229d363e12985a51cd5361e174839e9b074b240ce4d81a8fe2cf4a4d8df928fe37cca4584551b0617fc1298d810b4a0f3c6c384df1b420f246d34d878abe15746c784f3078623b48db88471b66361aa45d47f293637cc6fc84551b0617fc04c85a509d6522c6c7549b9bf251fc6f984551b7617fc04c85a509da373ca45c03f08d223e4398948aa93331fc8ee54978cba1a3aa4ac02902b9524e42887bb2785524608a815ca91f11c4a33548d98fe0f6aa45c55b0aba153c0eb946da8da0f72a3fcd7d09c637cca4484ed28fe0a846e4548989de35f2a43c40b1ba952162768dcea90716a41ed5481909a22448ed547f8abe15846e78dff1bce376c6dd83c30b5200fc32e945504a6182442387eb28fb171c2e2947b9b6e48246ea520b848a0efc8cd920a9b6709543f586690cbe36842708db29b4f36042758db31b4e19743718e129b03157c2b085c70b8a36049048d92a5df4bbc23e547990e611f2a3bc4c307d21e22a3ad17711bd51ce08a82eaa8e319c408a830d05d551be1c091d8a8db21443dd80c6a5a34e6c96883d8a8d7010c04854698ab615743a8854ea8cf016c2e683f2a8cb108425b54638a3e343a3cac8810f2951862ad8561096d517e3c888632839517603291baa8b711741ea440b8abe1584205545985de04da3cbc7971099102e03284170815515e09b87cf109a0f5aa2ac45f07b9323e2ad855d15ee1464647545388424e82a28c55f0aba1584227844d0052165c26e544f8aba15848d744558aba1584059861b08a9513633882eaa897036406e8788a88f157c2ae8eaca42348443485445869a0d3c16b826f0b41510e1d282eaa87f08ac10e84ed035d4a7e06f929ea8730d3c1735437a48615a2a1ac523286722344245429820a19748dc53558ab6157c2b0935516662c7424e8b26a6ab157c2b09355094a12ac67753558ab6157c2b08d0d094233ea3d5c7b70f554af631c8241094e4a268ac83bea4bb12bc0f99243a476194a8f4c71d26aa4bfa8acd243107d454e12287151daf0eec0a4c1490e713b3e28e8c8a9d5b0f448db4b3d8aba158459ac60f08992986032840a948312b4441c0c1046a4a2495e48178e5a07541ce47ef8aea0f6a3ecc2f5232d1776037925c896b0e8c8f4444386e20d3a1f5c5a927c5098e0238ea3008e0134743944304c6110c74b944905de041432e801907d63a74229852b0a8e151426688850bba0ec4a1482a91d4d0fae023804d1d0e110c17b8e951d2e512417781050cba0f8401a801b002e0f2404d84b5110a21fc440881710c60aa475385ab0bfa50741f5825104a63a3c748833d28660b921f5c46f002a0fac2c144b5808e013474384431d2e512417781050cba006c1e484cb096a1fbc27b8e8f0b22)))) (q (q (ReplayFast.packedGroup 6 0x25ee87f897b0a3a2a2a87fc51f0a3225ca7a2c61308993ce679c845b08ca43fa79ccf3908ae3d120c0c18110cd3d1e7a3911508be4402b0fc3f925f1369e6d38846ac3b3bec22b8ef8ac375824779561983a2572a90bc5af0082485c3495617846e585291ed23d0ca153761d694dcac2b49ac1df561385a64802b08c1530361583e23488f8ac1b175c2438644ac1749ac1de4da9814236a2b04cff308be3fdaa63c057298d581e02d91b8ac0b16bc823560380ae01647d3560187fa10a2affc5ad0b524112afec03b23412e0e1ae8b82abf73db40c78feaabf3122c7a554fb91ae00eca7d55f780824682aefc5ad036945668ac9250abb706eca054b47968e577aaddc23d06ce0efa379c6f3077d2d1e1b38b469aaf355caed8367171156deadd95b69cc706f473155f5943a29fc5368a3915321af4ab155f38a2a4d02af8c35d06ce2e02addc3672b7548ee91d8654abdf09142b5919b26493e060c88f80abdb1a94382464f8c9e57ae92083bca88b0daca849444982b2fe428f8b4897df2fbc97a8c14abd30f341e5842aabcf0f341e58428abcb091411e823716a1578e08f84f2abc31c540de8530aa7754ec39d55df97de0d6c5a955dd85da0c7aaedcd57196932665c9835b1931135e0e784d6ab6f56dc4c05531aa620c82aeccbc506b632daa70c24b29c1575e4829510abab16dca3f55d388be42eaa90c5d72a41574610f8227016a4522ae7c61309061132985d30b04120e228d3c243234d4a16a879284a8f351e442051a78182469a379d4050de5556602d826a8acf147c2b351218a3a5562453c3650a3e229a88ec62926e5431685090af08ba42920f3c12d03cd430686086e3218942fe85f91210dca4472ae6c60b0c61572e1d0839cab9318bc2d0551791761cd291bd5170ad103ce91b80f2ab8b5714ae3c36106c62b02ae2caf706ce2ac298fd31f06c60d74574531fa63e2bdaa98c3a12a611bae45887330dd5547695d83baaa2b54542b94e7980b65472580cb0106ce39e2580cac106b62c02ae1c2490ae5557e3bb955f2939314e28d8c52ab83147c28e8c508f3b06143ce55bf803a00ac06655bd87fa01c27cdc5ff11f13b6676c8f9b217d54fe3b987772a7d2d1e1ae8b4696fb0d745be55bb86ba2572adcc2bb2ac156de1ad8a20a8230e8416994108d3b1a7416b8318ab6b0a5c05a55b3a89a241c27955b18a3e2932ad7c165066d3e5e22f8f96ab5b4554a1244d789ae14faad5c629245956a67b882f51fb5569e33882e8ab4b127c60655a3a94e4d42ad0c54f2b3f137c29f556f8aae55ba7cdc18f1f35567697c9340ab271614ac954f1a08253c4813559b804a008400b826d229601c29a3d0b11f020bd48314819903220ea9a0d341268d32760b3816519395536aab954ca0af171c82b555982ce5562accc36706c62db2ac4c6712b11565e5298a4f0a32292278acf150bae10aa0f3d5112576079aacac5b10b9d564e2c38644999706f40dd8ccaab2316b4a6b44d98ee61ddc2ce867b09b200ca88dc629223502960dd931681470294051822eab1f0aec97a558d811e55f2ac5c2d3096a087c1a655898cf213ca0c0c1810cf20d42ac3d1d10d6956160af8350ab0706f410952678e2a06f4933558191122102a7bc1650d7a53daa09d413084d55fe4398840aafb054c1bb81b0aaa30db4aa8557b8b22165c32255638ab24a1438e9562a4cf07849338c68aaf30d8457b55778d6a44da453c12d114d55d61b39333281f1a14a07557390660e22ab8c4d10a2555be35d937caadb0de4355935caad701240ae556985a60e6aa84c25704b60d2a453c2330ace229c45287d5234a54240ce5567a6fa1c5cab2c8f50e71558e44c88b6aac34d6c0dd92e48b9f173c2fc555f87f25512a4ec6432939557616d839aaab720f440d82fca99b437ca6690d0a69b0de434c935c91d323a49a65559847a04b46c1555787a20f34287467984b60f4433c85a0aaab17dc385555380a601eaa6dc35d29b5554616b9274aa9f0bd47eb554d82fe1452aa5cf631ece11747b85549857219eaaa3c4d123a55516268850eaa871344433554181ca08baa9fc53f043e145aa9ec715037a1ce4a9dd26703c154e60b387d6a3d315548f455378052008c072553583020d42901d2030ad154b67b7952d208d54ce81a8f6905ea3f4aa98c2ed063954be7a486e51e9954b617a8fd887db53a41f6552b843e0d42a94c16526151e363d4878caa4f1aec28248e9917623a2a92c6bd06be1bc2a91c3df0d6616f2a90c3f90c892416482883aa27f44fc78c8f0f08ba3c42a8fc733116154762e683f687b311741ec551b820a132aa8cc181069d545e8a680f287db17341f65515842e1452a89c2170ae5544611b83baaa1f226441d550d837a4b9c983550b871a0c720f2c1e50406079aa84c20903c131fe8ee8c7f07a9541e5ca836719a91f5e11e87d6aa0b0bd47ad5503a0423d9417a8fceaa03011c048502ba0223c0c22f902aa9ff534480884651e0553f60ea839ea9f746d4040544980ae535a9bcd4491d511e4611e9378838b07143c847df90361f7aa7cd25915e553de3ea882111d64c2c0ce82f50ddd53d634286eea9e71af40b291b2a9e3117480654ef847e147c2b554eda06a0bcc7e954eb8e2a22c2a74c7f910b6463aa73c45d1d395396230847ca4c31474930529d848a) (ReplayFast.packedGroup 6 0x155c6868547181a048c2678207003200a422585a12d3a524c33d815d05720b6cab08cc4883b15642a98a7f14fa155c686840717625a242d18cdd099e13cc0228cf319b6107471896ab08c6119473b8f411ae933762ac855314fe29f42ab8d0d082e011c66dc4cf2a8a4cec28887710da6087c0bf85a1089614fa203c5590aa6336c5d88407099e3372698d49d0922125c22282272cce168266ec5570aa63372203c5570aa6101c66e4701843e089ca4d853e880f2ec424d96b3080e1ddc3b9848b26d2144a203c49b17625a5c11384950a722ec424d9697044e1254223817b2d66101c1e696890b4637f43808e652d0a22044268d312d1237f42a98e31149a16bc1ed803500651c0624d96b32d2e14342a882290efe089c24a8177080a0f3443385a30aa65a7c5ce8c9f19a617e48de870119d64e941ad96ba9a63154c6698177173a46543cd93a10a8e2fe458a80c11ae2358c0c88d30ad3f154c526569789365acc20283cd1762168c2a985130ee21b3c6888495088a29342d04d118442123429f4bb18ab215542ab855309365a5c5d88d1d1a225a7cb59c5110a1e089c3bb8496976346942a4849b2d2e1d7c2ac8555040e5acc28991d3042e49acb5b8bb11a26345467883670c524a4e94983baad6f5accb4b850f0aaa5adab59d69709361da42b982170a22092cae186cb0aaa5accb5bc3f92d695ace2ac8555041a081cb5e5697ad2e4696b5985570aaa152c5988c112d6e469441d9250ad6f15542ab820d26e233e2b4bd6b709365accb5f855907f215543af82070a923454b4b862925295afe2ac85550a965afc2b987690ed61454113849718162ca45208cf0ad7f152c2ac8555041a081c10b8219049614540408777092e5af66788d131762302c59483672a3a4dc2b5dc6291c315ae62aa820d19a22fdc58980c128155ade2aa96b599a212b458956b38aa6155459c84ad1a01145e24884930eee089c28b56b1844214fab57c949095a29aa93dc1d524f55ab629f822109255aae72684571c61391e2718e46aa7f54fc24856a98e4a1ca42d056a7895a2ccab52c0592d0a5a8e9e283f0ad1b16bcb4656a18aaa154c671569facf2338ab4ec5d10d9e1682b44c64d2d115a6e9d8967d286159feb3f9684ad135a246fe969b286237aab4dc88b10f65a66b4284df1bc95a5e2ac855507f25a3e2678cf0ad1337346fb968908ca0aac6b356899bfa169cb4451c1807e470442f83dcacf315642aa85570aa634741fc8d108b47168cb479678acaf1e14b2b569590a64ec471d569391222302b48ce6709c636b2b47c5b90c9a37dab45c4ed1b5559e62d185b51be1168e2d18dcca863155c2a9943090ef59e41ed45a390ee37f42d1968b08ca5a22b45cdfd0b46359cb45968d2d0a00ec0208881109a0f5422b8d391af637640fe9686ad1737f443b8d670b0e168c6f2919f1bb2115cb44cdeb0aae154c37183d52cf350cc29051c18ab21554b3c48779bfa5a3c8e08d39109221dc4238fc50b0e168c2ac855300765a34b448463087612c40778d671bca467c6ec51c18b4634e401d88d72d1a4704b45568fad12187c14285bca46b48d41ed5689ad1237c2b45c46508ae5a2ab46c3db246a5a12b45c5872d1616c46ba8e4d233e3992b45cd771ca2467c73356898b6237dab43c0432cdd5a1632e85550aae131ab41c8812ce95a062ab85530322148cb3a967f90f6222ab3ec89110b110ee2ac85550bfa10ea43cc7b110f14ec62ac8557276159ee4488522acf3026c21e567780820f5c91a96758aaa155c08284c8ace701641f8567183fa59be05480ccacdb460c04f8293037e1e22b35c5fd08814f562e38057108e4f548aa930eac4b037cb1246a1895e129c64246958d2a1a84a4e5669876a1b343bf542d816650b2899d13304e5599e3698514accb3d8c17a8fccacc74a8417352e583764b9494b56618b720f92b2fc233046a2ada336c66d0cd61dfab2ec6c90d8e1682ae4c62d2b91596e31c84a70ca1594612096508de31aec28e86f0acb30dd493156578d961c0ab2ac6cb2ca70fe48b9942b844e125a3f9d42b0fe65072b28d24f01f1593e15e8338aa4f059c28e9526ac970fe421645eb8bd6592ab26c2850e11592e2f88720ac93090c257856aac8f0d9c89556459dbe0bd47775505aa0a3eca285c50b00da103a040c6cb0a2901fe040800100fd4b4623492d0ac87176c3bf5641a96217e2b1fcaeb094e31bab1ec2412c1558ee12083bcac4b18fc9529625056d203e2ac863f101e0adab1cd24f01ed58de0ba81aaac6b174c2fc56338c7204eab18c4a724dd58be0a49332ac5b185c226562b8a2a1e72b14c27506a1589e351933eac4b21cc4064439887237cab11c24b24d71e142b9413ba4d60ee209ac13b000a04d2b10c105020641e2b0cc5b90c613cc61e68f30a69f02cc6d8934f006501ae08b806aabbf0a5cb0c55718c3e577aaa8c6cf2ae154a61af9528aa8b1b3caa252818c7e4a02aa3c03b296954663689550a9271b3caa353238dae54621d4c3a926454db6326936ca587155496152ef8ab24bbaa3bc3c528ed50f62d8943ca56f12b495b4f15abd23c5279cc6b106413cc62eb85a09e5f3cc479c846308ce11647975101a202445688a846308ce3c3a88acf1308d242d2880d0c32172119478c50ff88b242ca551d49307b925ee4bd8aa312fd)) (q (ReplayFast.packedGroup 6 0x426c237852b020a13dcb5184ccab07204c1f7516781ae08dc2ac83bf257a2104ac19166a29f092c0ba8371229d59663669658a2cf20fc466884110e61f0c120965b0c72035c2d2847d01ee17f405c862b22ce59aab29c23501821f12b18c35b2c2958ae0dd81e2a55b0d6c956560789d613b419056058b6218c2ae9c81104a2197c08187eb0f1209941665565809259c2aaec2bb20c54aa62af92a8aa934a84176553f8b1218c2a4fc4a72c154e7632e8105273950ae22f83d6840b143420840fb871e0bb207ac0f5040a03eaa10c1650f49502e10d82290359501610f839aa6d306f4a05533981ae58c2994d25103764ca2921c75b071148ee393955ca34f12ac8d3523180ae16a49ee5127895e48ec0f950f9a1f24a9a883c6a50e113d5e366870a9e9b18ecb2484af24853cee8838f571e76118c7a6496f92de25ac019512384ee4c8a887d10f2af22eaa887c36306ce2dba886d10d2462408a886c45b08ca401a883d10708ca11a48935107a21e119c8835103a20611942349122a20744342339102a617183c22950b38bda17cc2d04f118ee20e6a787d0b31e1e3c4c22b8f10a1674c2c85a845b21654c2e23295d2a5cf096415752d38b2a16342fc52bf8b5258128d8c46508d240ca79ad1b108ce118c79a524d8b1e11328d2c59b0b1a18c28cdc5990b1618c288ac58f0b0e17e27a0c3630d0a0bf2736c2d50691389e95782009c2f023c0d84269a84209a2707c25100ae063c9264e0587660ed418282e49ae312042284d31847a090455f4d198a3e0d9c20ec2450839345eae487589a2b17fc3154d1384a602643c44d1184a2581a685c55f0ac210541034cffa5a6235a66ec4f7272521567ae8fdd10aa3f52664c65d0999302e0208f5c965316e49d245178d0a1c5c15d83590a2e5592545c24b035d145e40e882d26151076b24919b077d1026365850e85bb1a9c34b85a0840f174c20441cf839e13ac24d8cdd05ba073c33e875f0ab2155410682070aae3324685841d1a2a2ca42b9926b0ed2344c33e84e110ce474c28b8ed6883b0b740e785590aaa1d44678841d235e2a2a594c24918162ca426d80c119e133262a08cdc951733245458e3299bb0b742ac8553165612b46794c8583a6321266dc0ad08a1332623384631ad532c612381ac8e032edc39b44dba5ce1ce216ec2dd1962126c20387010aa6136a658c5570aa61c0467d87010aae154cb534b878e923312380c5410e024692526c281085d1c0616e85550936101cb5a451786ce0d745c344d597f22e740968c7288972cdc211c4ad19fd0b760e7849b1962108c16e866f0cd6135428b83f92d421c0428942dd884632c40e7855309360b742dd85b309aa112c95f8cd289ab126c66484231962154c29a96b307f2136a16ec49b0846332426a8cb10aa2154c16e84cf2d660fe452644d587a20f3c1e6953e85bb527416e8d312d5216842228495045a13543bf4cc9884632c40e785550aa6126c27096b307f2338a662c5b70c61108e65885570aa6108a658ccb10a824692658c49b0ae6570c10b821924aa1504b5c4cad83aa1cb41cd4bb791fe210c1de41e786c2079a5d8c6cb22e52a2e2328d768b47501437644db99a613662568b1489ab1dc42848d108897073c2db85bb083b107472884571c65107622c84631c4d101e3b587692ca50b762c88595080a34c20e7c1cf0a822ec20e7c1cf083a101c5d885a31bfa155c2a9849b05ba112c1e683f907fa0fec54596a909e634442a285470246349467d8c1309aa1114223848b0b42136433d965d1a461a14645815b267113662a9855715164c545db81230ebe1544106820705720454ab08033199201140ad804907660b844808c8b19621a141ab949f2a761be488a44d58aae154c545820724f612546648777293a5524ab0444b85ba126c20e85530aae5acc211d6a719f50b7620e8bb10b46155c2a9849b07a20b742678a8b09aa527429a849085bb0f4420e84071762168c2ab855309360fe4628844b0a8a151c6928cfb2632304a0e7c4df080e5a246fe85590aae108c6568415039e355473096a51c75073e2ab8553080e5a246fe8423195a10542ac81cf10fa5a146a78e3900b20fc442c88910a4606442768d9e839f155c2a9849b083a101c2d19689176237f42118cad082a5acc67d8813111a148429186db0dce073c32185d1092e089c256962a839f155c2a98a8b082a0f2cb5496ad07c2155c2a98a8b082a0f2c2ac8445088e16840e7805107e20a0c70741cf8aae154c54583cb0066073c2a284ed1a4a1a1464582dd09b250ac09044238aae154c20b84231cda38fc732968510fa204c446918f0a423814373827b1c2d112e2ab855312922ccc1fc84db1a611076225841d0ab2154c53f8a7d0aae34342038bb12d12168c26783e119b61054656ce6d1ab63994b40968a990b073c019444b883a155c2a985591a1a101c5d885a31bfa126c21784290ba610042a9855914fa29fcb5485571a1a081c96c84cf09e6151c65685450246303468c844b24f614fc26b8cc503a600ccab0815b05763212225c5590aa6151468c8a7d14fe5aa42ab8d0d0a8e303409192d9195a133c103878f0a76112c228859719ba006c0ad8c8505d20e7cadc8cc499bb15642a98a7f14fa155c686817f0066144c0a386cb190a1a1468b444b8aa6156453e8a7f2d52) (q (ReplayFast.packedGroup 6 0x40dcb3282ef005a007c7b6810507ae21443e9813903ae0332167c3cd20360f4481b83cf204e291c24d966505de189c0398027003e00fc22f809b059e3db408283d710a221243e987bb117e04dc06281850122109481f938d06ce083e3eb820f2ca10b3e1e790270136599422f803f07ae21443dd80c5018e08d401f83cf204e117c1eb884d1172211c091809b079a406c1e8903705de13bc82185af059e3f5c1848ffc859f1974348887b1f8a204412a810d28120b3c9c394771b524b92b38c5ad0b52410481f87512c09291e1e583cd079e409c80d902f08e259c42138a470922124c49b876b043212bc2b98a4eace30a143135667a306472aa02c2d306960d243b89404accb0f2c80655e78eaa13ca313c6271f7a2912abec63b13915356a6a807ca1fb1dc43b387068c4f0f341e5842b0c4e55f487e8353241e05d42fb95e71f7a283aaf3c35d1f7a29c2abec3cd079610ac2fb8031004e00b400f90fd1f7a25bc1b38a709f7b0f2c1e7900d204e117c22e8fbd1dfd43f61e683cb08560a0c7f54627879a0f2c21595e70bc6189c4a58241093617dc55289db0c76194c46d8843077e0d9c1b1897d2afa2802313d5e709361594af383cd079610ac2f1849b11521f0446686530caa18cc31d863909360f2c1e683cf097612644e48929019e189c314824301ee45a423490fcaab31734aac562b8e0a57fe3b887588fd3090c07b44ff916a13e427f87e90a6157a6251923cab87090c91e55b58bee57a253bc3cd07a2155c2ac897129a629da5f3d25f17ce2352ac1c0c12c5555063659556aa6b0b4c18c550b879a0f44a69c1770a2153460d48708a99f0dd496054b3aa160c82815d4d3205550bea6894cea83f1d343a2877ea82b1aa4384521b874a486a9f0c5db0dae4eba9d9c1d12b69401e11c92029df33be401f9006a69f5994809460b8c1618343bf4f3b814655020c0c6d703013cde366935e9ce73cdc3718f3a8b0f161c7395223823e219a85dc45d217544c63c295c2a20705ec840509f9b620e849a7509d8eee1dac385508981c2422284dd5ff202216948075097a07e1b948214f5382f6144a7a4c5db0d9610420fdc1fb2ad53cde8818f5322063d2488184631e6d425629a854ea127153c848c53509e5135e26b854ea11f092c2b9508d8b5a0f52845cfed0dc63fc2844c4490929421e3a88cc4a10b241c8b7508382ee42063658512a0ff225c1058530a0fb12b49bf505da44604d2760c6d72a693af6a4c94ba9d774f849cc4eb985323ade395839e9d6b06648a04eb380ae4eca755c5df04ea45bc1394db38ade12fa6d1d17f0bd134feb3d8858999302b4242844e90ab36cc8a045838a7258b2228c4691f9a13b42288f5c802713dc2e283c50dc619742c18013001a0fd442c881311721fb4310868a8b03505424083e5002e006469f840c88a3119c23084510032160442a8cc907ca16d48419095282a4232664ccc9212a105483e4cc9883e104c841485588c2119c22880190b0221542608cc92d2e10842098eb32d164202664c46108ce114400c858107ca3f447e794151fa5215642a83e509be41fc84894152111215626f907f082642422c1c65d0b5613dc37184cb10f62374a1745818b0216ac26f83c508a211847ea8fd71fa2041432e84f7026602cc2658e931f6622049d182530bfe160c2e28fd88b0313ac7ee445189be5a5c7ea8fd710aa11442c3858f08c233242c083e5002e04cc6d1840d090213ac8474133832204141e4803d026516060c88105079200f42098da30267016427b8eab0b0215f41fa885d0fa61ec400a8133017201e26d1c4eb2109332642a810508a200f4230865d1b463322755c191020a00f402c84f709965a244424cc99fa23f3c30d8fb304a602646644da38b0e163c20983e51fa2005c240840c99930f2402c84f7002a2214265485588a2161c2fd846708c213ac26f8cc91d6e421c8499091212e4e8c9d084170c360f2408285ab0cba425483e905d10a93326228858709be13ac2fd846128a63ae475a8ec11d760f2408282630c3616ac32e83e522623aac20f8eb304a63af442ac4f70b8a368a228c46708c22154664967128a6114426f8eb888a3332426f909908c2119cb38908908a2120422985412d16426c83dc41f097d35c602c84f729653326082885508ce11842758d7120f63324a29841f08263b0475d8eb51d7a3acc32e84510b8a13dc23795830995332675b90872126425c9d1841708a6114484a907d0a5611bc2e284f72b06332283dc4eb020a00f4233846120f6421c849941f212d41ee6b884eb020a119c230907b00b2427c32e96672116427422984510b8a14ac23783f3278a3322b33c10509ee599c26593c5272541ee6b8841309d6041401e846120f64214840941f88a606442958cc9110a1f4c3d8941e9ae3119c7e984eb10aa0f94131969d08c23f446b88fcead3b041423080591fa25a747eb509f80b2423c84f969d88a6114427b852b08de52ceb5184c890ab118442a94b31fa921561ef85b50b76048c233846109823f447e9845308a25054295846f1fb23f5c7e78fd510aa171427b9583ab0621f2a59d4b31fa15a5e2338fd2ad1700f40c88fcf1faa016427b9393020a2174b44c7d30f6204cc0608078ace3421ca599090a13b424c20f909caccf107c209908d210652cc228845300b2) (ReplayFast.packedGroup 6 0x29ec9658a349263155438a863b1165207654292a715411f7e4f289cb13a610cc8b84295879a0f44a859541268a2574510851f143a152c2a48931131e283c5129319137901761e583d100ba0bbc14a95412a162814af3859d0b160fa61e583d10d6a13ca14ac05d05de16742c582950db60fa4a3d91fa87d30a5402e83cb079e13bc0ff83e9134614644d68549133626d48cd868522350fa602e829505de07fc0918363046e0eec41e884110361f8c7a08609108a14643ef873d15410a5602e82ef0062007c1e783d1052a0d4c1f4812303fe057440e83751362544442087e3240e182451e927b153920760ff812306a620744d1898b846e5474422c3cf07a2481c3048a3124f62a2240ec3cf07a2207497a898f046e0edc42087e3240e1824504927b1431207640e883907711f7e2a48545135a2a64304c237037a07821f4c29506a60174177859d0b1647ec33e87550d6a0fa430487df0e7a2a2450c92f5103a20e489595111532152c4d347df80ba0a548fd867d0eaa0bbc2ce858b0d6a0fa43048353108a23ec54a87df25e923ee8a9868911f623fc410884325ea5444546854b1345211651291530d12287447f854b108654444c747df903e207445d883922561a24554854b2a2226d2344c7150e7118261a982ef23261cf41c686090a961f5c34489850a362aa23ebc9790a362a6239ec3cf07a249ec2a383b08d1314ac8a987150c1258bc2a5897c87d30bbc8fd859d0b161d5435a867d06a600c41e783d105d20bac1ba927b07d2182630489b5130a2a8409681bd05fa1f7c98646098c121c544d38979025a556ca884609ac5e1ce44a988ff108654421c6c59d0b1616642c9898b12e50a5602e82ef0b3a00c42c585990b260f3c1e882950c121a2417482eb24f60e34548897313463cdc366873d299e092c4a1927d15191cf6277935d0a9d0e362ce82ef00620bac1c683810fae13bc42283cb079a0f3c7b29005202a3eec39e8ef6908b0f2c1e783d109ee402c7b590251dfa3efc39ec45f0e7a21123ebc59d05de00c4175838d07020f443eb89fb09ee40f24fdc3cd20411f5e4fd83cb079a0f3c80290151f761f5c77b49fb87960f3c1e884f72016409477e8fbf0faf16bca2a873dacce211a344c73d07960f3c34487c78eae40ac532468980ba182454885990b260a542c5859d12e61f1c2779193142a0f2c1e683cf07a22a541aa906f20ca3c24834906720d61a24a4094548f8f268c3eb8a8d0a82092cb118a65151206bc24d8555037a057c4e78943046a035406087c68faf47ec17785630eaa1f5a304c29500ba0bbc2ce858b0b32164c0ff81f90a96151c2a691fb0d6a19f41f4873d152a25cc5468a89299e28541aa915287d316740189442852b0174177859d0b16061450291fb0cfa1d5435a82950a3618242a5854715320fa4554460985de06145028c0b0c1227ec1e683d11efe13dc7be49fb879e064c0968f0913f641a2605c2ef030a28148fd859d0eaa19f401883cf07a20bac93d8c0b025a269c1f489b498170bbc0c28a0523f619f499983612ab52816018801f23950a5602e82ef0b3a00c41e783d1052a0ba41758f3724f6262e54a8a8907d31c54b17429587963f3402e82951346152c2a38a8d14ca2a2411f854d152a3bbc232846926850a560c282ef0062007c0eb812d02ba0d847bb405d80ba0a540ff83e9125a0c247ee829503fe0fa4496830f1316048c2cc859302a6162c2ce89731346281418483cb1f9a16bc9c6865d0d1e468446e800512c1281611983cb079e147c54685410a9229945448a95037a1c54a9d953d0c3e1b9c89f498b852a07fc1f4892d02a60c3c184898a93f7117c4cd498baa820f341e893452b6e3f22496c031003e0574a8589f687d3167401883cf07a21cf4184898b05d649ec4fd81bd0aae048c496823507d207843ed89110f4613ec4acc3cd07a24062488c55709fa1e8a39ec3d1281118261e583cd07a241e427b9076852b01748fd40dba64e4d6a02ec59d0062162c1e783d10cfa1d5427796650d6a281460582e905d649ec1c689fb0e2a01741a9837512b208f476b405d940a0f441e7927b13f61c541c0954113ee24441e083cd283213dc27d84c328ee3f8c77b8f65202a3eec01f819301361e2c30492c912b21cf43e481b12cb223f48c1878900e6097402e80db052951de1e583cd200950661e883cf24f627ec1e5900b140a1c541e783d10e7223f47f48efd204a3dac41b8193007e50ac298885103825062605d47718155996188830b181551de2ce858b07a20c4435a954113ee5026a0484f71fa9302e1e58fcd271a302c7ae83cf1f923bbc7e892c9238e50aaa04c3cd1f9d4e361e88fd4a5cb0f2c1e8899b14d213cc11b81bd24a2048c9da4225844a1dfa8e5c1ff02b9462e366834a9f7b054c27949b983960e5a079c1e5046a03ca1f4c3e91371291e016801f01991f5e1e783d10c4f153c93d83b087d3035449640a19ffa02841508fc0859f11bc25e40a19f7a0f3480d83d1206e0f3c81383cb201a0b3c2ce80310782094c05086090c4e200c8e5838105d63f5c7fe87d7021a0f5c4238fc510f61e2421f83e9270d1f5e1e5900d007e0a9c77f4627879640342cc884f07aa16bcb389042859f3ef41678eff2cca189c02087d71ed9189e1678eff0c4e1f5e016801f2315189e1678eff07a2))))) (q (q (q (ReplayFast.packedGroup 6 0xf34aab8777079e0f4428882270932087c3b8853f0d6e542c249897d12a625e44b88a770a9a127421989850e2a4d8c45a863f12ad124e1e683d10a22087caab8771052a550415c859d0b160f2c249851f135a153426d86b5140213cc15d81ff073628e226dc217043e0eac99b4493879a555c3bb83cf07a214441138499043e1dc429f9541154a2a74540881d093a10cc451886d254a277a1c6c59d0b1616642c984930c020e3454884db151a565c28f89730afe268c0ff868b23f515fe54683cf07a215fc93d8a3114ca06ec8d389428aff1f6c54644db952a0f2c1e783d10a9615044d18a6515121c540de8943046a0304a8684db0c3e19f4373868509e644fc18789f6871b124c3008a95071a2a342a5857f13450e3602e84930c020f2c1e8838d0d5613cc18787090bee29221c6c24505720f2c1e889f70e7a2a241c6867d05e60bd427983bb03fe21044d187e31cc50e365448a95071a454c8c98355142918061e583cf0f8d13e622f90e08927299424989a309f22a443008a9500ba181454485410395181611b82b90c0a54441a986e706c654f44fb8123062d18160de823707960f3c42087e32c12078a300c4930c02268a27cc4931346017427c8a950c031524546860114c913e615c859d0b1616642c984f913ee181450a919312e604b499992bb108918161e783d105760d54518951124f6210441d8a890fc622ec38a860905ea1ce227cc3cb07a21aac279831902460d4c4c5443da61a4aec999405d8fbe10f402e89a30927152c0e5c4931519017621e860500ba266c2a68a7480bb10f402e84f90c0a072c0188027005a007c536851b12dd072e4cd82470a8e053453491fb04021c5433e81cb0e7228ac97d88f48c0b0174299457782b21aac8fd44fb879a0f3c1e884fa89f3152c27c44fba23213dc88844f98a66266a23dd29124bd10f621e84f900ba226427d803f0a660f5c42887d30c0a147436d85490a8229d453481bd08f613bc2bb4605887a13e402e86048a6714cc44c845f09f5181628c886e88f71c542ce858b23f611ec33e86b50e720bbc47e8137106e041429844f98fbe181427c8a648fb72a2454a82390db6075c1e583d10fb613cc091815324ce24b23edc59d0b161a2eac686b489f32a3411c81d7079e0f443008a950a9e49ec27c8a308c03250c2a28a89037a0f2c1e780c10956077c09191fb0ea240aa2bfc60114c910f63ef843d0afe18162a48a65152a18064e79319128515fe21e87df00ba00c4013802d003e14cc44c84fb08be15242a08a7114ea29a42bf867d09de1aac4f8847b025a25bc12594cf141e0d5447d447b879a0f4423d457f8a8215de0eb92e488f73e2427b8f8a887b1f7c1e783d108f610f45468a89047249ec2a28a31152a13e638b935b2ac220b409188f523f619f439c443d88f60174437843d07a213e427b8efc89f30f3477b4441a1f613dc879443d84720f341e88533013613ec01f845f07ae211c4268fc510f622e4220966b087a15dc2bf86010c0a13e486b8471245a1a2c8758a710d4629d227cc2390aae13e426681050216078445887da89f70f2c1e683d109f521be1e583cd07a229b4299889908be13ee86784f7219111ee3ef805d08f62a3411b89db037a0ef427d80d5129513f6256965288f71f7c23d8493a4ee250a23dc05d08f6124c93b8928892713f41e683cf10de033c945849b092624fa44cc3cd07a23c7427b8f2290df08e40de83bd09f715541e683d1108220e4109891109f6435a27ec0d5047206f42aa84fd0f46228c0f944fd89f613f44ac4825a76a58ea295d2c30a55208e0609248903f0f2c1e685f7084d14ae420925088f714ac0eb87df0a9e11ec5468a6d037a08dc24f881f13b514ce1e683cf07a2435427b90da88f706f41e583d1047211ec53886a309e6048c90184a5127511ee24e8433047206f42b488a3112e14cc436847a8a6708e41e583d115221a8c2798123240511ee299852f0eba13dc23d481f88664a9c31f80df10de4bbc44c84fb0a5d1f7e1e683d1268a5504a8595b70fbe55041e683d10a22089c1e795570eee1264540821f0ee214fc54e950b13021adc0af8295067220944399199042e1da440e8aa50ae6126c53892a713bd207611f8a71093a15a23efc05d079a0f449a295412a16555c28882172b6e089c1e787770932087c3b8853f0b3a00c4013802d003e1f7c28f897912e2207c4a99337103a25ba40fd50b0a3e0f341e88511044e0f3caab8777093225c410f87710a7e25e435b815f052a0ce44128239037a4eec4ab47df80ba1f7caab86b7079a0f449a295412a16144410b95b702be0a5419c8825044e0f3c3bb8499043e1dc429f897d153229fc40f89ad046606f49dd89da903f167401883cf266e29b440ec2e908663f423efd5570d6e0f341e893452a82542c28895b702be0a5419c8821044e0f3c3bb8499043e1dc429f85490fbe152c4d3899f136a155438a86391165202e2a5899a8fbf555c1e683d10a221adc9a295412a1656dc0af82950672209410f83cf0ee214fc11387770fbe0f341e784990062009c016801f12de29a452f8233037a4eec4e447dfaaae1da41e683d10a22085c2b9849b0d6e4d14aa0950b2b6e057c14a83391046202c40f882f104a21cc41b8821044e1ddc10f8771079a0f3c24c83d10a7e1f7c40e935b1262) (ReplayFast.packedGroup 6 0x4ae12d8259074e480206ec0dd13c605244c38237025626dc377884110721f8c416826513a20b2c4df83b126b6481c17a900284cb08dc377883b1176210441b87e3107a20841338257037a1c543448c69087a078429889dd12aa0bd42609659210626ec97a89cc825705244c3823701ba096c21a83bb10821f8c095831f0246481c4df82cb0c122742095c9e30292261c21a80dd074226fc40e812b06ee2552095c12b06d626ea095c237077620e4416929726b61c5c0dd883b117621043f1883d1042243c12782c5058e059440f812b03c61cec48180992972201440186c30f32099419d481f846e0eec42087e3240d207611b83bb10821f8c12d831d0246481a21ac0dd04b6095c1a9831d02a625541b3835b103a2772133c25706c20d8c1aa895513ba59644dd4149924e152c93b89d681bb099c0a489e30cfa03744c3863d075626fc21a87170e6e23fc42183b904b60d4c0ac8316903b462c4dd40dd84ce278c33e80dd13a2205434440dd84ce278c33e82cb137e1c5c06e481591fe188e42192508293278c33e89b70292275c2a58987046e1bbc41d88bb0d1215044e8414993c626dc33e82450c46261c31e89bf0e2e052437747f786e6462a377c25b04ae0eec999835306aa25548ff89ba8c7b096c12c83a51371188e93e892684cf1d54133459d86fa17dc14443a989524a2a133c267124e261c4e395bf01823bca133c9272c7621043e1825b075226fc1d7890f049e095c12c89c7095a1d4497380b724de03d406880d3000640043118fa31f6e3f2c14888030ffe1e648b282c504cd128693b8926886b18a44e342cda4860ce2165c1d50b3906fe12d8259074648020cec2df073d065635e81650faa2084475819d2a521bbc09193528317197c2e685af00760f0c02b825105e60c94aac87f90fee459442d87af109e20543f69467228201ec1ee82cd059618f421a84a101ae06540c581bf25dd202e00f86a30ee217ac99f47df848a128c31c92888fb702a493847d7a7c2498a3e3c7770ed61c0a3c6c6c90bc11cf60a483b88d170e6c302c2a1073d180e2e68d108c0300ec47c459d84b60964396839e8b3327b45318a2926f628322c9d4a3076d162e256849f1571028611e8d82803f007c050457f8c7643e432844ff8c7613fa2bbc7812bd914ce2fb92f28a5f1e14aaa44ff84ba0ada27dc63b056d136e0de940c896b1b341a7449d80765352249c7130e221fb2220c6bd06ba1bba1f4c78d00f90f4611e83be879f18e4ab143cd8c06508a1e5c5a727ae22b20e5c363225503760a4925080630e841698316805b545c45240278c72527a00fc01f004e02dc01689372492270a016c441149e007e013803101ba00b400f80cd2b1a0fa2018c3cb0396009c018851b016e2484924895680630f2c0e58441004e00b400f897d0a3a00c4552881f09360334536854d0a8e2aa48e187d68797124c2a583cd07a21444aab8777044e0f2c1e683cf08f7126425d43cb88f60f341e58427050a10a223dd50b2a8211ec4b34493948e009a1f4c59d0b1607f42a683e88397072c220c0270a96291a1e0c24704020e3610f81ae852b13bc38440dd811e56d206cc52928660f5a02ec37d1c2d009e06c802701ba162c2cc86310eae14ca018c63b13b5009e14a80d90aae017415c8031004e00b41e5801f07a229b428c851b14e225bc5229193141e1b141c686a309e60f042f1957d24ba24ea1e0c3cb079a5344215438d94ea0ae48c98a0f2afa0e342a78577029a091c4f882bb243628aa1c6c3cb079e0f4493d8a2b0576559c4f8867d1f790a562a480d92336037453a893b2afa15045348715052a155c2a5899b046a06f496184fe852b03544e440dd87960f341e8829501ba0e3423083c11e650a561e683d1052a13ec22f8f4f09ee3cfa1e0c4f71e590e361e583cd079e0f4422040dd88d2117406e429587960f341e8910909ee43da06ec3cd079e0f4479e84f71e8503661c695412a16036414a880b0062009c016801f01ba25ba14ac3c1052911ee527851f14a50a56a858031004e00b400f896f052a08cc1e695570eee0f3c1e88511044e126410f87710a7e55045388a6914be29d42aa81bd0e2a24ecabe80d729e50f062a4950b0062009c016801f12de550406eca6d0a3e29c206cc3cd071a555c3bb83cf07a214441138499043e1dc429f815f2a1655049a2805d07820f2c06e8493093a075c119854f08f62a9454e8a810952494c21988a31df2225c06c447b84660f3c1e8853f05720f041e5851f153229fc0de8433093e18e477c80d92bea227c25a87e5261a280206ec38d01ba1524aab8769079a0f4428882170ae6126c3bb83cf044e126410f87710a7e1adc2a589a7133e26d44928555086618e438a80d708f503762a4838d00ba136caab8769079a0f4428882170ae6087c1e787710a7e057c29780dd1542251c98c89d28a5f0f34aab8777079e0f44288822709322a1449f931913950376119849b01b9136e1e695570eee0f3c1e88511044e126410f87710a7e542c4bc897124b215244c240dd87960f3c2198ef9037a15541e080d91136227c43887a5254a035c49440d9837a095446a852f0eba04349c392ef110a036406e8014893b09541e083cb079e25f44bc897114ee08e40de849d0866494c77c88a3112e1e8c29780d901ba04343ca93868927)) (q (ReplayFast.packedGroup 6 0x225e0e78e5a90db073c7294815839e395a3f3c243246d1e862c895888f230d64a7b473786ce44820f3c23d03cd1afe12987e68b3b038cade43978d8e4d321c1c35b0f210cc68d491e282d7023c2ce4109821215340b5432b8d96589a159c379063105ae0848549065605ac15983a914190ace0b582b304b609640849201075228a2159c2b3072d0cb699291ab056d0ace196816b048a096c7e580dd05620acc2a9838310d905ae1958a1b065a037412d82590212480451b828d13560cc40dd891b01ba093c4a4823724a203549378841039e1f8c3e1821303ba03c40b2816b02d200e41f4433194d603044a4432b8662252419889ab14d60cb406e8257018256fc78382b324a212b4195439784ae3e8a198c7f704b6095c76091f10752226c1b8811c865b0cb44d580dd129247148d59250865b0cb406e8259048a0cc449180d50c764714257880d23521f0c46780f711f61942198c0dd03764c9441c91a9105a0e2c3ae82b501aa0ea449c432d84b60964084920101ba28dc49991c5101a46640f9420390820eda084c1090406253c06e863b06a609041df832b095a29ca084c203021208dc120823d1246247c31e837106ee0df4499892f1256145c4a6410984060d4c12d8259077e0424387875d0e2e0e64499832b095a28a2084c20306a60efc41c82830502167c2c6810906e20ddc1be86b5072e0cb4198892b129a1af43428e2511610cc641c80dd0656073c458892d0d7a1b141988a8e872f20ec45d883901ba1afc50f89e70c760cac34287370c9a43c2084c20306a60efc41c82830502037408483970d7e18ec06e80d506a60efc420832b0f42073c25383730426256c5058a1102be059c5d88a128f43037406a88391082096c12b832b039e129c25788b104261adc0af8351143e282c5088a1b0d76249450946bf81ba096c12b892f0c763b0447f87f7128224ccab7894c872f080c1a983bf021220f44208283050203741968397123e05949dd893d0d7e0de44a68195126a147428f8941124a252235fc8410fc624ac49089330c7a4c344914397877e20e406e832b039e24b4458432d8c760372084c0dd0c76083410588392352080c141828101ba0adc15a88b10b960cb41cb86c50d7e04222ccca070fee28ea084c25b1d2e3f2c98787a1070604241684397907246a410580dd056a096c12c81b7072e2504517859906550cb641c91a90416037415a825b04b206dc1cb8331065a24ca198c8392352082c06e82b504b609640db83970656129c25783310b32289c4928a2c8b330e0c758907101de193478582ab20e50cc612d8259036e0e5c51b832d87063f2a195c83f119a21043e180dd04b2194447d929a8407244419888b301ba096c12b8259040624ac4fa82412c76155c31d8841107246a419581b7065a0e5c1a5889713d10cae06e892b01aa096c12b832b113e084a101c9110662096c12b9137121e19f48c58dc7040624c406e892f1226284c06a82412c7618ec42088391076084c8d488bb02da47148f18599102a18f45034599905a18ec38b838926fa0a3c39b862511e5080e459825704b6243c8c591370cfa24441988259040606dc1de8397107622ec4988a070e2e1cdc314859892230cc445980dd04b6095c12c8a03129e2a4c48780d50482155c8c58a2306aa05bc1df883d10822084109958f036e0e5c51f43319166096c12b82591d82371c19881b7072e24dc5018a23122228fa49bc25b04b222cc12b8ec11b8e0cc40db8397040603741de883923520cb44878931125e281c8e283830386418c50b8361099e420c4ad493186aa3f7a196d1a904b609640db839701ba24ac4f389e9238a18ec38b83831162478c19690628663096c12b8ec1116624c4501894f144609041aa83bf06622102498c25b04ae3b0445980dd126208dc9288841107220ec8d488bb065644dc487867d0d961a24198892f142e0354989815f04250cc606e825b04ae09641aa90632096417c19882b104250cae06e825b1256279c06a863b04260adc198832b20c524c6459825b04ae3b0406e8931226e24ac4f389892c7618ec31e8839125a4df44f4493184b6095c76088b301ba24c44c48923131a249c06a824106aa210410990630662412a498c67d0c7a152c498883b11761ce434487170a8e28ca498d3252c762522496c8392352210406a824123c624a619a8212924f58ec9288922902b288c49388151319249e50386890596285a459c25b062e056445948f5871223d41c549258966592a490c25b05763f2a488c3552ab9243e2cf825b0b1a0bbcabb47f784b6095c3fb48ff84b6095c12c8399072e1dc4a9548fb8c3e02dc15748f5851e23ca459c58d0b36096431895bf055d227e0af83489137096c12b8ec10b3e16342cd859523fe462c4bd408182ee020244cc6a30e11225e35b937c90e33dc41788fda90df178c144459d84ae1672436c38506620ccc8d948459fa63f9c1788f68903b49dc94584a31279201612d825929791bbe12295e88a63035cb2844a184820efa21aca41133a26cc31480278482009a133c435074e128413380c126724da453c44a1927a253c4a29259124510d621a893d128a248c4998237250a0ef221ac26701824ce4aed8a2c84cf26744d2863901ae10cc12094790779099624f84ad12790526254919c81bb03742a484a113ad) (q (ReplayFast.packedGroup 6 0x47fc497835912bd065e16380250fee24bc0cb82cb12660ac43848285251a248c2a085451272252498d894e85630aec12d891f06ae3f220cbc2c7128a167c2aa87f7125e009406e825b04b243f43848805050a24cc15d92ff038620c44198821251a247c1ab81652b5e3abc82d906d0562065c109459f8fee24bc16380250b3e0a1449e802f21fa25ba017c92305de00bc00e891f02ba04b47af496f84b609648e4839f1266257e15d8fc8927b1fdc1aa892e8b3f0b1c0128708858f04241a983b9108220ec3f188bb058e25343fb837d125e247c2cf893305960e944a28923122f06f4986459f923e059441c882d05764bfc16689450376151c49142c781ba18ec08482c706e224bc35e859f129e0e9c49991e90a8a25122cfc5170d0a24cc165868912890b1e36d82ef0212096c12b891f06fe3b044a086bb0a3a1cdcaba82c71245163628e9538804b0424177858d0b3e0094a3d459b81ba18ec48b8aa6804b0094084893d01ba1d549458949154e29ac2cac63b122d009608482a904ca1e1401294e112bd009613280250056166c2ca896f04960df42a084e109de114c84181b1035e103c1428227213a12624b7c1090552257e33e8109005e0094015859b003a1d542a5854109d656fc229902b1272265c4b78a7314ce08d4096953c927b257c351895f05de126c132810904b600ac2cd8259127a1e142a583b10ae60b2c10a821908a6526c1cf495f85de04242cf858d28f524f6b5784af095224e248ec785092a246e10c8572919708d4933481d846a560a133c6b72b0a2832132c26704ca207449c48c78fc6182240ec4a714b519868e292b11019133e2678510886b03544e642c58486491a133c81d01ba18ec1278267058a0354463843514fa246c55385592c7a49bc120963b0c52188442088390f8621cc8d4889d248a522c8e282b7137e00dc02b809b0cc2031c4658212886b231c16282670a9610d44cb49178c5258f2465d66d0f65231e1338109118e0ebc4ce48c781ba0b1406a82670c7627d4b1e926f2c762104439924508c2265a162c2670212248c16282c7875e253a162c0dd0c7604241d5892b058a20fc46686510c5224e2162c25b04ae0ee4999835306aa247c8ff892e84cf037431d8267058a24f44a489330a920b1c4a746bf8a3a172635d836529e90b1e0dd80dd01be156412d8257046e0ef44208839277646a49be815f056e1adc19a8351125d0b1606e80d50c76042412b82c50e620eb48ac963d24de58ec2f185a5018202f442088390f8646a444e91c5056e01cc02b8d150b8e0a2446288cb118e45543d7826b917e09ac19185e91c9e01f2162c2670212075c1d880dd086a035431d824f04ae4564b1e926f2c76178c2d280b9017a210441c87c3235220b444e91c5056e01cc02b85ff0b8e0a241bc836b06ee172435f8917145a28449ad82c5058e46e235fc0dd01aa18ecb1d883923520adc42087c3113a015c8e2887324de02f405c963d046a093c2ac924529160f1c35f81bb037249fc9cc46bf81ba0354b1d883923520adc42082130cc2257c4fb895a8cc305940b389bc8b9308d406e80d5049e28fc541891d22fa2aac51189830376156438d94f284cf075c08482cb0b9204ac1338a728b9304242e48661074224aa330c5c90e62075c08483a113e227ca2e4c2cb0702037431d82370d7e24f44a2855901be06f438a9331077a2f9c3128841107220dc43991a9116248cc940929f0b92198235fc38113f5198633086be93f7037406a863b049e58f4937963b0c4202e405e884110721f8c3e18873235249e444e91c5056e015c8ec88030f320f14a45891693f30b2c0958a9e93ef24b49be49f5875e04224f8c0dd0c7e15644c48235140604241d88381059649444fc8841107220ec38a9331106e21cc8d488b111761ce42d5917125024a7c2e486590d7d27a6060936893cf18ec94449e592aa06b24f1c06d2951277e06091a293bb075439683a12ad1276e12391ed0401275e45788432c8d274e80182f51f95274607180328d5f0db496043a3874626d414c86af0b41273e0de92332a1e54424e6c4af04864862367c50f25f21b3c17440018002003409b49cba7b60fca4e4c1050999271e0388032938718a498349bf81f203dc02c8037013601f43d580c6937b53a4aac49bb8072501a4dbc5d72c850eee1b1940f0775007e00f909e936b007cae449b1803e42ca16ec01f05b926b600f8d169357007cb5449a7803e32124d1c01f1c4d267e00f92ae8bd7007c2f5499b803e59724c8c01f25051a5600f8694931f007c8c3498b803e57424c3c01f2889261600f92b49303007caaf497d803e566a4bdc01f2b4525e600f949c92e7007ca554971803e4d4209ec01f0279259e00f931492bb007c8f04067803e019a4acc01f23791c8600f872092af007c8a54955803e45220bfc01f02fd00ce00f80328b43007c2d042cd907a20e4410882d0599254e5b98af6929759147824947803e1fc430c82dc9287042409583af132124fe01f83d69277198c6db822e844b088c11247a18b121e8249bc63b0ca524d601f942a926301bc755492188be4702489c1692c9d06760e6819c840b176c10240fb823603ea488c2451a61243e0bc8e6c91ff0e8cb0948fb8c8242222c0c4130b0123ce08a8e049167073c6cc489f839e38a244dc1cf1bbd) (ReplayFast.packedGroup 6 0x174c20848f789ee1d8c9e2938691c30a140d948d3808a0572302c6050761234613e8df2918b0aa46fc42078abe15841034889a8c238aa34ccd810d3120162d48c7e8fef010482e476389ee463a367cdb71bf237546e78d691bce37b447684f71b4d1b160778cfe8d5315742af83351d5a379a34cc2a71ad11a0632e865f0c7e379a22ac5fd0bfe376c22a8dba8c7f511c6df463d8322064c6a1459ba7aa52ea283c8890a0d166602a83e88777091428c86bb0775165631f832c86b3465c66143359afa35446ff42cd80ae01649c242cb80b20842162c5a71bfd0b0e3bb876b0c8619041328706851f127cb19428d86c61a14133c6292bad079e06081e684cb1aa434c85a0849f093c5da8519175d093e28d9462842313dc0c881050a46222c429887b2791083607080e312cd07ee08a81fa83c30bb41748303102d070e367817b0a21065e2d986ff28fd03764268849117222fc47b402f8c76193a012c025021200bc06e894f075a24aa06ec02f021203741d583ad13660d6453940dd804a00bc0848a03075e26241ac89ec805f009408480dd04b600bc486892b07560e844918927126608dc41e8841107220ec38b81bb10421f8c41688bb26520e24146828f26e618a431287392bb6078433e8123007a0c749e1837906ee0dac3d9894d123e24bcae9934a82d712bc162402f82d6009406e80d50212065c4f683ab074218ec4cb8a29046a49440dd88411072210c8d491e311361c5c12d825726fa084c0178266832f12b40cb416b8e620094132849b038612cc0b5820d0b360374121856911522334104420d821227b453583ab24fa265a0e1c49b02d6290c0cbc59501b905ae24d80dd127218ec31491c30ca2251446882cb11764474499412b84b6095c1b891fe805f24a43b24025804a03740e1816b005e0ee441c883f105a23340958197041a288c1048a0c841b0094017816b03860ee441c882d0256065c41f88cd02124bfc1c082ef0762151c06e8a9f0412299a0cbc109075e263497f8545134904ae0b58109077220e4416802f0702070c17781d706b20ec450692ff0a8a299a012c109005e00941d3894306b228a2012c0dd0c7604ac0e1816b005e0354012825b04b2065c5118a3f04820ee431e89f9108220e44d98555037a24b410988b102ca1c3c4c1839f06fa59348e4419781ba05ac0178197077220fc4668a29041318a483e41978256070c0b5802f04ca11bc12d8259059618f41048197036e0e7c3878773041a037431d83b9107222c43628211134a0d64533421181ba18ec0de89a1049e470c108424f893659544c9421181ba4c7431d80d524e658f4b2880371d75082606e8a17131a0ee498e83591082238441b9170832f18f4165812b02d600bc01280dd0c760ee40cb87631259065e1dc883d1042037431d939504c220e4420931d01aa093c0cb82110aaa073c19c89a5123249ccb1e91592ca2189416141978482037431d80d5042622c40b2816f0e2a2a1c4bb89a50d960df493e935d152d04ae0e1816b032e00bc06e8a1f0c7608241668a3b05962a6c2aa812b07722aac41c892d29d50b3610481c3032e287c0b5802f0576037431d810907724e5441c82cd04220cd49be8aab075e26bc537835981ba12b40609272841303740cb863b0386287c0b58265041208340db8359077220f441c88210d022a3c2cc8a3b05760ce435b92e114a11a1e3d9939a8d03096c12c86c51162563c387839f14750d6650f82ef06fe0d6451d8599859618f454d81bd135d0d6612d895e838705ac0cb80dd005e0354132846f04b6095c76087f706b22a3c2ab8241077221042cc82130376070c4d785471535166612b825b1d821fdc547815f02ce0d241b8897e86b30c8c06e87f70b320b2c31e812b07724c7454d89af155621040de93190e2a20dc95c416b832e096c12b835302d6462c8ff836112fd05ae1b0819706b21a040b5835514151a061aa895a86b30d5450f42c78d961c1a0cbc36301ba00bc0128109032e0a0414182a9054e0b1c31d88050d0e1a0489488c511a60d62340c5e70bca1a02161c05705851a1e76e86871db523167aa80ef0ca5201606e80d5100a0f141e189151e0a404c81080ef082640d2402d6511dba193476d435986b21bb42f385e50d023b74343c64d01ba0354b2846818d0e015c340468784ae3ec2340c25b049e09647ee8f0520923f1c161c037013217fc1619425057a0afc8dc42c38ff245943cc82c30fd90d663709046858f04240cb82a705520a0c140802f04ca1a1c340868508de093c12b8259058e3a948228fad1f863c0402b80ef0bfe45a48189029090240741e285cd13950b1e23786e31dfe41047d58fc11d4645a42e385ff00ae03bc813902f0902406c158c3c51395065e15886870d0a00940cb802f04ca11bc084825b04ae0aa41538fa11f923fbc77882f522d23d7c7f282c7118a460c8aa9399057655647f184811fce03bc74a828506af422c7f542c78bfe18ac23484ed1fc10ac60128ff0832f09647da402f84b6095c1638197129a0ac44978ec1069647fc4a086b7123e14741b28357005d0ac61588945032e253406e863b06b21af48f489330256253c342859f8e2a1cf2158c2c7032e253416582b112650d5e08483af2aea253a158c25b04ae0d5c48f82b106ca24bc76089410a3a3faa1abc25b04ae)))) (q (q (ReplayFast.packedGroup 6 0x1bfc083840b12821db42af8779274637cc38188bd11c2397c71b8e5d12523954495c6e30b4e13dc0098cfc9253137c6e748e1917a373c08393a30eda25043bc87031be6156c2b0864d1cf62346371932e918b13dc73448bd9b9e041c9d18df30dfe39c43268e588dff041c2ad856128c91aa61a9919c8d331c1c1438702849f157c2b0824e86f7041c03980d71399081e2e687ea820f041c6be84ef020e35f469d8ded06f6065c6ff86810dce1a62083cd3b1bda048c083820709c2511c3548dfe840f34ec1bd8ded0332041c45e8df31b9e00e409181971bce24a40829221040e1f242bc88e112c1041e69d80391bda0dec0cc819709be379c96487c90f96214c43d87a9111a3acc08386fe917b065c6e785a92442379c27094471bfe0b346df4889832e488472a84e1288e397c1668e088c7f211c7e28da9054636ea1bdc37b1bd91496141842c887315742b0846708b639c459a8e4a86f734ec6e1852506f610e431f8dff0622372237fc4eb1bfd18fe0cb822b0ab6157c10e8af716e606b42778dfe8a4b370c1bd8439032e08ac2ad855f043a149457b8b73035a13b42928dc306f6157c2ad819708722bdc5b9822b22f208740d68123030a1b8c6f9863f0c7a1a046e7803b2a8e211c428885310f61ec437f8db7117a131c9b48be28dff157c2ad819708722bdc5b9822b043a06b48bc8123191e14645f281bd046e209457a463f8abe156c0cb843915ee2dcc1159179043a06b427181230ac209749048429093623840cb855b0abe15746448c8b17c606f480345259b8614941878dc88a4b18fc340867d09e6065c6be8de70072064408289290f921f4443d88e30996149427b8dd51a1637ca354c6a91b7d18fe27184df0c7e1aa66be8dcf03220b3221cc379087118f66f384e31af910e636d84390dfe065c6ff86810c7a35f434cd5fd290918f634081970456156c10e856102460644afb81ad16e22ddc6e784a3083e378221cc76d0ef21c0ca44819109c237cc0cb84eb1b9e379ca4485a924410dee0cb822b0eda08743bc837b08721c0c27786ab035a18f45b6437b9b8610e434c837b032e156c8ce837918e50dee0cb855b0abe03bc58a8b1115d6146c1bd8ab48d33156c2b0869926ea1aa4a5788888d5351846b646999b8610e437f86db032e00ec6ff8681234118f60cb855b0abe31c428d8c728873065c115855b0abe08749a081ad02a60cd66388c730a322bda166c5af1255081e0cb855d0ac2066475993610f4e1eb43d888530f9e21443b192c907b6364c2d68207083236bc6cd8b3508ae365a162c65d1b1d07ee02c8d12832f1aa40cb84391bda18f40fd82cd00a237fc6ea8d3b1afa00e40c883351be639ac16286e323c90cd668584f2859b07ec31e8ded0872065c6ff8dd51afa46ec49385bf1be60b143718da3059907ee31e86991b920cd4177812303fe24f46df8dd503f6231231ecded0d52065c6ff86811bce13dc49c8dcf0c7a216444084cb020a46da31ecded087234ec3548de711a218f249ccded087234ec3548de7032e37fc31e9547108e214c468c76319ba23446db46999bda10e43548197045608740c281ad09da1a646ff8de71b9e34ec2d7803b07b6211c428884d10a621ec3d888910ec6041a34cc22b043a10e40d684ed030a065c6ff8dcf1a764e1401d954700ae1a62462cd69124e360221cc2810c79065e6e4863d05de13843aa948909d624e40cb8df30872379c6f68dcf008216a41ed884710a2214c3d887631baa0b34530841b1bc2193446242cd9a760b344dd4939866a36fa2a8c03f07b5041e32e8551270a238402c84cb07e2148c03c81070216035c252824323ae15a245ec0570ec601e46ea80ef040e10646f046a98982138427186a88c7b18f46e143359b9218f419a8dc28d3322f442843358d32048c15c8255050637cc19a84e1087237b46f3866911ee24e469d805713761ec442888e5128313ac6e7493989c2379c1e48e6b290e373c02085a907b6211c3f58455118924b655f8abb0a322b0234ccdc91afa18f46e184ef0d3237fc0ff84e305de379c6f682a71ad224e42768dcf0b5e00fc49e8927125a375249ec01725e124e66b484e31bce06140d48d3b006e13b46e79547108e214443d87b10cca4e146ea8057040e106403c80ef1bc124b691a8664922b0d5455948e19bce13dc9c2463d8c7a24b46ff8dc903fe23849c284e31bce24541a982ef04561db42af821d0ef237b438384f70dce337c49981b31a7606645dc4933808a023ca484915922a36fa31ec4ef1afa238421c84ef1b6e09fc1a98dc90eaa087411581af0b661384177855f05e237b46f393851b7e18f427b947f0bee2e62470c3530ef208ac12e834f11c23724496875509c20bbc6f68de71afa064c1788dbf0ce20ba401189330b66249ca3f8dd50db624ba499c8e106a61de4115825d069e08740d7876d0e162e2a496cdff05ee35f2470c3530ef213bc3b68ded0e0e0d4c3bc822b04ba0d3c470892c925f1d8cb3e91da91c30d4c115821d11c22e2a496c4ef122a0bbc6f986e90246360427183530ef208ac12e834f043a379c6b48dbf009207f408a949105d206140d9943f0b22373ca2e83eb1baa5a4c8ed48698fa621a2495c2f5242524a66f38db51af9249e2af85611219248e0c9891f8082515a48cc19323f924561798dfe921b) (q (ReplayFast.packedGroup 6 0xd9c65043bb999e335c6368cd50776334a543d29d19a52a16af88d9c945724b493a4a29945628a2453c8a716290d4649683509507086c11481aa9503134c2884a7f96ca570462d4a7d8b5e55c48244a2f873e1c9c5174a7b86ba30a253cc7770ed61c1a53bc7270e5626c253ad22322dd29ce3bd82290a2929c60a3803294df1c9c1cf4a678ee2299a536c99b0e0529a63bd82292be637a2533c61d12591cb639694fc94cb1b241394a63820e1042530c12d24cd297e9048a5ba10a219a529c107081d293e22a863c949306447654a478ee20e441a64a459fe23f2417a8f5e94871e042ec4a3fa2ea070a51ec121006528ee30687270b4128e695486d30b41229e4538aea946f3db4aa79042946b2ac41ad8ae894670ffc2f04a319d9e01f2453cac9156a229c58b4a2f8e561682516c4f527e128ae7708e7d03263a12514cee11d05289e7cb8f98944b3b8c774845d1dc9288e3b6840c925b1b5436885a08f3b1e744964a218d7a2e1230bc617049d287e2758708943b1bdc37e824e9437404c371900e943306f498b4a0d8ab64512505ca0d0332282a4a2c06d1289283e5078a1921e21b9c8764a198dca1ba48774a17848e080250acc2f06b62d9a09cd2110271284e4cd8704942354bc7894a0fa16242b437190aa8aef28143b88576941b3a240c98ed29417063c7c64a099d863e048554a0784ba198c2ad83450c161682502c6a514071e043ac41ef83ee07bc1174a0188ba3fda4dfc9bf1ed127ee16c803293f316e49d042e385c616824fbc99b0871037637180dd2a8d27d617b900293e704540194179a89a0b9c0bc89b293e30ecc16c80a3006527b64aa917a93c72bec1ae8b1693af139428849d3816a00ca4e5c2f7208526fe17b9034936f0d6c65749b3896a0d3c2e885f8935f487426549a586ba327a4d0c17f0a212676448852093271dec3b78706931b0b741154989816202b42b04983871e0e4c157497b8ab60ba24bbc4f7020a19749e3876292eb07440e6803292df1c1c36382e8928b143496241e9809206840d280a3128a03340f4847092c302c4229495f8b624e924acc3b502ea08ba4a7c9d729dd253676a80ef21d125264e98f60928f111439496b10931251601280a3009204f40664943849625060bb81ae92731204904492989462afa362c03b08ca1b123d5c7ab0189249e2d3915091c316bc91248d185ea5292450c8a1238e52d2462c0af045d22f61be81b091130dac4bd47f18d961c2a3bfc41b0a291de63bc877f0fcf06643c9c1911ebd1dfe74a81931d0d1de6afd8ea2820f041c4f1476d820e26da37fc107128d1be608396628d9f041c79d460b820e182a354c107283d1a6608395488d03041c4ba466d820e5902051c107014518fe083866c8c7b041c89945d9820e59a22b0c10722b9157e08394b08abb041ca1e455b820e4a8208cc107023111de08392a288e3041c8e74455820e1762033c10700cd10fe08386f88873041c4ac4433820e1fc2205c10722c10dee083879281d7041c075424f820e1dfa117c107045d08ae4cd8706843b3f5c1928faa840f169ca3a868e832f04040ec8138820f1584083840b07a6081c0cb80b71b02536410e861f1afa138c127421d9bf215840838207032e3604a6c840b043a119401f855d166a37546f6863d1bb60f5c27b809b08e2211c4298fc507de15ec21f41979ad2081c20581970b5a16bc6be81fd1bf251a46ff419788160dec6f9820704560f5442688b90c7a35f40cb8ded09de37fc32e93aa86f7158408394d9289e0874205822b1baa376c1ea84710c7d093e13f86ce840f081c205804107ae08ae10e840b08ae118c2ae85611bf22cd46ed4207840e08ac42488bf0816041c6f98e6b0b5237b49f1824e8457211c4298dff09c2379c6f68561020e53646ea87630865081e1bd8849117e08ac6ea840b0b5e211c1e181070d0210e46fc845504fe36dc12882068873214c10e81070aba158459a8ddb291e10ce13f8db686f7212445f840b020e37cc73591dd0dca093e1408dc28457102c2d7810728ba019449385bf1be617a43718dec843b37b4127837b0456087427b8e5504560874205819709c2138ca238e5f1c12366c32f82cd0a3a57da1bdc107084a5182127d36706f6138c6be876d0ef21384381840b1be616a4115821d07ce0f4c2ad824e86f708ac10e84f71bcd093e2138ee7111108ae0838dd514c2106c6f0421d845608746ed840b07a60f9c0838b3d289e514413b86ce8457065c3b6855b0abe1de42b08c831a1a336411586ab0d521c1a115c107011e093a10ec55b0abe11dc2198439023a0dec115855b0abe087434c8b332702041c03983530a611a661bd822b043a054c35481ae86f7065c2ad855f06f510e623b843308710dee645837b15e110e60cb855f18f2041c3b687790d561a62219c40b08be10cc2af855d0ab6347408380730fce2cc2205c1070eda157c3bc855d0ac225046e7840b0dfe22f459a93a309be37cc38184391cbe38dc7228e591caa1b8c27b8cfd1a3e10cc687424f8ab6157c2b0824f1a1910e621c876d12821de46e7810727461c0c6f9855b0ac24d544688dcf020e137c2058941118a390a21cc439055622f221ccdcf020e22f49d1840b1c7a15842ae8b351c9611c46f989411cea1db43bc87030ab635cc21c8cf319ea1b9490548bd9b9e) (ReplayFast.packedGroup 6 0xd546554f79996a2bdc1ae8c669a5b34b417b82f31ef134b67c782f120e911de23b8f1b1a593e2612596368e431c843ac4cb586aa0d8c65a4f8399360d7466a4f81925a498a462c0cb019225548f540ab81562312696c4771a593dfe08a86809efb2c345ca8cd104764cc27bbc38f0691245648a8a34970b23ec5c24f5796460d9c55b4ed58d923b52744c485045d038e24a8e8901c6103a7a9cba106b6328a763d0cd21b211748734d0fab32343c57b4ec59d8a11747634f51844e302a7a7c0ad045d3d0e7a18f3f86c23cfa7a1caf706ce2dda79fc36317813cf611a8abe977700ec74a49fb97762f0c28c8bc48733577c4fd83989e77577c1cc82d9073a00cc10f822100e13cd69f3956a8d5b1a6c35685a09e670bb49d38f529e5b032c06489909e4f028c0664f23a20246bc17140a597222e945c080a516953c867e682f320253c7e75482f31d253c7614c95ca9e370a642d04f0b86324f0419040678286019a784c72d0a9d3c1e074852a99070a8464149c7816a262c4e342e385c642e487f90b49df316b43624ee989da06c2764cec903223e0a773cab7094e2e8a772ccd905d13b8e5298498931f01344c74945928a126237fc2590dfd3b8610d822903653b7610c922e9db718ec1964ed782a2262a76ac6cb081d34b661285a0923f24b41a546198206247a30ac6150c3210ca4cec84d0dc62672349cd2d0a3a3492346c6930af21a32538c15b14e13b2e904842a9d7718ec91f4eb199b20baa757c2e922ea440a755c4ad09522bd2744c97909213a1634c82ed0b12573273ec46521a139ee0818105213139d69058cd29ce31cb41508cac937b13dc4de4e6d86060aba735c4a70a6139a630596049cbf059c26d4bb997723c9a72eccf519de14745d14e5b956e2c8428d8b1c867f0cfc1c7822e9cb319348074e57860a1c9a634c62d18d1389ea7f8e269cab19347fc4e53998a1e1c3054d8f8d3e16820fcc21f1b1d07c60fc81f1045d0d661ac8d009c9f12bc4944e4b8ef61dbc3814a678eee299a722cde1023916162c2921e99b3045c66c4a3394661c82721c7851ead38f636687029bff54147e34a279bfe0b72512ca25144e11842348f909c6f182c7124a9b8c2e1132543ca9b150d38aead386711553046c08b8aa905cd38a684387510b0d389e80491b11df51c163c087049c4b1a8c6624e0faaf618fa30bc6130c2d370e8d68dc29c13161c66246a1895a127c57744a38d422bbc2518af498df0d9cabc46ef98de1bbc6394a9b9536334a702c1152bc524a64948ab89bff186430a8a1c9bf32adc2578ba89be70ed4366860a9bdb2bb42578c7c9bcf16149e84de1895a1e72509c62f1425377e3ae92949bb7106c23d4a7394e628e2634c62f18d13756259844e9b9f3ab4279439387264f7c1764dc9807a3bd259ec03f1679370e59084a719e51d9e3b887670e0536fea168cad1b6131a63c08c689b771254a094db78ee21dcc2f04db597fe128c6024daf92ae0d226d3d2bd17fd368e2cb953e9b3b2adc591851d1639366e279854109b9047e279831f023e078426e4d999fca3bc422f8fe09b2f11a48204d9385a60e626c7c217040116361b3858c8aff127c2bf44db846e136a6b6c23d1ad9268e08489a2914301044504197807a065a3d0c03f25a11c9e2cb87a085b71c9c16d49478c82251a280c6710a01361e25392449b0710844fc420580da08126c0c08d010e0094019445584ba1152412c235104935f625391669ae700e4707426984a209a267fc03b19fd136e2aa84da9adb18ecb1840138b4e004a6b4c2532cd91bbe31c86ee930b096c4c24971aa1225c26a8cf3522163d44232911e85c70b8c23190ba85c742f422b90c2839b07341714d43902e3ab269dc36d24c534c64df8fe681f70c7407d83209a3f31b466b8cd517e62e546688a618466298229bc54f0a6e13ca68bc4e30a7d2646a8489909a230e9c48395e69a1f0d845cf4a5199da0d9c5d0496394a256c44b14b8d86ce0d745c64b899a1e2ddc1aa8b889a1f0d6c1b08c669a1b4e0c685c35506c22dfa502c3ad1409337e85790a708c64282171c10905c60e7266cc11b045d0b6e16d8398997700a40e88d86827f04fc0d74caf98da335465c8cd70a2e326a650c2372525323e11e92928a7b14f4112481f97f2207c65d4c8ba5760792644ceff08c2409a642cc5d185a316c611851718650e6e34286ec85c70a64171839a8a7b14f42a74c839b6248ec8f74c7f82fe144a016c02d0ad12a6e54d8b94947328e41274c719336589a634c99b14da1d0412740b18162113a617d0e71e4211a4866414f829e04fc0194c2988c6119c78d44558cc61152605c21f016a255a5f3c39d039a25ec1cc472f83a60744397480f89d6109a06fc0df101d2ba68868ae91de92ee622d90dc976305dc2dc919503592ebe216959c970b00842084aab999e2aac66a4b3d80823b7a588c65f040d2a0636985e082f705ec5404a338da628ca574d10d2c392aae28c8cd295530ecc1174aa789ce06b2552c06d02ee104208cc0eb023213ca550c30b28fd2a7e2008032953b40bc0c88f689537146c6674a9992aa00cc07581ae8c070f143014a97a0663bec2309022952b2bdc5b7851f18f92a4e78f846122792a469458cd2951f33543428cd6951b174436c4a8995122e7c1ae8b7e83071b2c0c14a8986b6))) (q (ReplayFast.packedGroup 6 0x3ff459dca7f0c7642ba59bcc6516ea35b46104b0389662472147cc67051e321a50ccad116062cec50c8b36a1b32fe45fa851b1691435e01284d7219a14da40fc4d7103d435687190e50dc643a2869d26528162ca42dc847b04964d9436c8bea88f711ec25f50cf84963362866c0e112f21252864c4ad093e2cb285ac4ad093e2c9a72ecd9d004e3972856c4df20e7143c28890718ed2544a835ca411691409612581ac8d431a846334cc788264be2584ccc7004e2c22607cacf004e303a40fc0250826207c25d447b882611ea811c783211d3e5e7ff8f971fe63e3c7fa447183ea07ac2384f9395ee31e428e8b6e81e703040794f918dc6249a7c7c5c519213e1e1a08391049d0ff625483fc9ef7038424b4f4787660b92766c9a71355346e2ed92b285b30a5c16c8d8098a72f1c5a28d6d17b52c1e2538d1a90f33e1c0c88ecc896301fc43c84b094ff29fc6298b0716cd314e53f95c118a52ac657b8af50a3e2ac2765cda3151a39a2756c06901c9122e24586449ceb1d043a4866c96c32444b0a46f78dee31e2585c84309412bbe5638af915de53e4576418196062cbc5858181167528e689a84ad09522c5228bccc30a2e341a3b9c77314712c1e28c851f16c12bfe5718b3915fe2ccc583871d0c764bda72bcc2317ca31f427e8af49c6f2b649368ac89b8703bca7d4c6798ee009c57644f989f2434a605c78514d92fae2b6860b0c61051e0a3842e97673dec9c38f92975f00ec0208e86967f07842a74af18192032c019413d8192032c09e406784ba198c033413d848e04f44f24aab8bba219c70a45379b8646b429b43518b0e0d441bf4a91844208641004489885e12242154a81a2ea13ca19ac42f066a10aa37bcbe301822bc22a8d07920490f3e6b68bea83031af41e7411f8506047c0c087850552154437b8dc51c6d0606141818105020aa46d1855126220c4c1778fff09c23ff47f98e971ec23fec2d481912441154615482ab1ffe09d47798fa31fe60dec2e394990aa129367ff837b9ffa1b8c801414789663b2a08fc2810506047c21782a91ff20aac77981472269047e25f82a91b8a047c1bd86fd1f210dee141828104ea0aa4155837a840f171c10349d1a33a319a1bdc42b097612047fe961b1ffe3e8c2e3837a823f0aa4141811f05020aac13a906a925344d4548481f81c21262202c40525f1047e25f811f0ddf0a04838467b9252129c5d9453d895a2afc0ca8afe8a6f12b424f8b2a89b318ec45a44878b5e408a1fec4ad167d074e779814788ca3fca08fc18105060a0415282a9055612ec0e9836b1b46379c3c3810908560fe436c8147009e047c27083071ca6088c114812113a5051e243814702b6056429e89d283a706046d1828305020a9415482ab0c3e4c4425d849b02120d4c215848909020ff41fc81d306fe0ed426c804f09e6302c29b854713463ab4118894912a6405229bc24d0a6d1366240849b021242d40f68157028a274a0e9c10903a6013c8e684f3142e4cf44e941d387fa05040a6896702a2274c0e9854e81c303844e8437b9ffe3fcc8018e970dc63af219ac60b2c1a093a0c0c28305520424316862f18e21d442a4828304ea18b431782a902120d4c0c08377066a19ec9ba87450e9a13649a08eab06f626d44bc8a808cf74324268c2a91ff10dee72b84d10cf50cd614190c9149906061418275219218b4317828105520a94155861f06a641c42a2854d0e8a1d340c0837f06f60cd459a86ef15d239d2377c1090dde3e3c57484e303464214555437b8a9a04241a9907709b23e3c09184e3034642145558ae927ca477c254881e866b40bc6ee8109066a524c856433582120cd47c7814102a208341bd93e515d22aaa0c0c74d02120ed4496844303024dd48398b35175e3d1c73a4181830213648714181a68256742028180a19725e425c50c98a92126c14082a90556187c1a9854d050612fc25d842b090242d6b0d919d2169350e6a18906a187336434c5015a416405461150bdab5a211a85dcbf3217349b461b50b5988a49b460250b3931606b2857d4a32c292a062028a80a15b25e451c509f88aa26d284cc4af23393a269f28e88a0bb306c82e8aeaa11318ec09d50859d56144a841caeb095e31ca630d07718c141f68108e9689f313e47955079a07a335a83bcaeb20eb12b463650738e8a1aa43b68644a0e30a0c217506f8ba21aa2835ce9720423e8c7ff92311fe541a605a817ea0cf379c9d289aa89b339d490584d8a0cb12ec4e9c3fd091212044e9506181de34da82ec241202931865b68c1b1ada318282dc6772275319e6338c231ada2dda81ec4ad1631409661e8ca31ada2e82811c0990d8928ce67884a7163d1dce3b98a32a0433bcc0778ff89f7f3efc1df501982ee144c803c769200d405631d9614a00f1dc43bb8a389fa74514174817103593f4606080f49f7f490432a4551a57e15427dbc6e31e0136a67fb8da91f6d3ef67d8946720413eee8c295588a6f4cf429b803301c208ba7ccd39b018e026c8304f97967a3fca7c8c6f71c6d3e3e279917512913aae3b887770ef628e24b0c60f12c12aa655482e89bdb3bfc806845f204d364e7558dec872b02cc1ca829e96e31cac6c949db95ee0d9c5b848c5918a276a4d5c9ab0a7d3e3601d805729a926964d28ce888b3118c22c90ca9f172fac1ae8bfa9957) (q (ReplayFast.packedGroup 6 0xb6c27e834386ce2d5216dc36716890a3e2568289142209740608343178d078670a8288839f3364172413baa42143a052c3ff0a1d016e112854b023e016c2dc83e500364e848ca82250552187c052878502762ca4ae686311bce368c6f9837905d22524630824b17624734a0592651dc64d6209dc11f0b72009431682da814b047c02d85b92742465411282a90c3e07842a48b292b9a379c6d180a504962ec40d691cd28164994529817509323f4c869813a814b047c2dc82a9044a016c8ca83e5003607842a48da31bce18c4ae68b290506005c15282ab0c3e0dfc13a81cf0936029476092f905d610349758c24814b126c01280e302760bac40b8ffd014a347a0e7c1e106fe047c2dc82a9044a016c8ca83e5003615245948017054a073c6d18de70c62573430f8353081e41747fc894909720bac24c822118490846b14837e83c3047c02d85b907ca4e848ca8225055215243188da30c1a07841b691cd051d07861b58225023e16e4154805b232a0f942a48b290c62183430f82ab054a57346f38da303c2005c2bf8c250442084424d90ad092a1032108c61f04210dee11e823516a50c7e567926d15c9084685d8e3720d629041e78bca83c3005c207837b06d612e418f8283003607847fc855104223df21bdc49906d60884147cf1d0afd02960528f2b08b6438209dc9490d423fe202dc2ab054a016c012811f0ab62ca41f0898b044a0a04276902480b7156c6d1811f0b7218c4ae68b2900b6089415282a90c3e04ec3c28df3160611b417384ed12921a846338c530a822cdc4f48aee8277047c02d837f0276073e26f88668277016c1bf82ab004a047c2ad8b2906a60aa411283e10502379c14185b90c6218346d1861f0a8204ec7fe8ff9039e07348668e5d04232ee41bd90c8839f3fe40e78211051e36743b994a325261a14974428f9ff22ee483e837b25d2323c5604211889608442568bad0a3a3422108cad115861cdc5a041cf95ee3e4c0e78bb9095a1b8caeb8ac6839f323428e8b7a827713b41da85b90c3e0d4c24d84b317d60d044a4828f29464a4c3ae813a80b70ddc02d4181895a108a052d0c90dc62ee202dc05b0936047c2ad8b29044a0a9415482ab004a16e430f95cd0c6218340528817184a577c10a822124d615cc24a828105061da421683e109be0f9c63f8181095a397476980ef1e4906060c08ab7047a073a0c0c211219242d428e902708b63bfa052c37906d6156c141805b09360a04216811f1b460894154861f06a602942a084ed124a0c7c79987690ae608c40c084ad14664cc4211c4a719ed06060c08a3326622c920c0d0c9103e06020e7c3bd107a20ec44388bb039e28cc9838b24839f4324a9390b4814b16e46d183e71bce573424d8b290c3e13b42a0831f05720bb40118411092a033c052823d1276073c2c9883d108220843f1842317de332c9b893350425108e41f88cd107a208444395272a52108c6538209185524ee11e8a19103f4cc494a87171609029640f94a3095a029240fcabb15662af4556816f09b515fe00d804d2bb9016e02d82810ab6047c01282a509da0f842dc86310c1a0aa413a857f0732100479d457f929a3fe4209817a80b7047c2dc855b044a0a94154805b06f218c46d18b710766379c36c8beb1ff108465578ab90afe2af202dc3790552207c18f855b04ea0a041b58da31bce08942b182a9023e16e49d382ed0db200a4011811702363fe420984b30ade2fac072893b1bd2362c70f8d451c3a016c108494d863e368c1b582ec8b17162c773455b8a920892268c6390c762d7a112c2251472089425f84d085b70a0c638422585520aac08f85b905b62ca411295cd0ab6207c54884950a6e3fe240fc4ed023d156e08f82db07c2089415485b90c6218346d18b2921ae3fe2112c225023e0b6c59482a9055616e420f8413097657343b3849909da156a29ec1c9016911b630683b308da14f45f3422585b6047c59482a9055616e427696192b9a18342ad847b092a14dc112455b84422a44ad0422585b6047c14196190c1a368c2dc95cd09da2ca415282a9055625341f0855b0f0e089440f894921aa2bda4a6c2db023e58643068da30b725734276878716520a9415482ab063e08942adca9108f63fe229ec3b50682182a112c54f0a7a567c1a082248a7b135c59f448b983e49b45f142db850618b4012811f0b721d34536874d023e13b414182810c5a0a9415482ab004a16e41a98a73085a0b6c7fc93211b2614dc4a483f907f619e42d0835928160dc48e6855b23be122c4d58ffd0a7a2bfc3b986e31ffd1dce4a68f2a8a7b4c8428c84a9095e2c721acce451ff90b6e140828314e610b408f84ed04ea18b415282a9004a16e430f835306d60ddc18f82b90ee63cc4a9082db16ea39142a6920b264257942a283bf2bca20f441c853d105a0d625bad02f0a9a2cea3b9c74d0c5a009408f85b90ee6346c5ba86a9264237a46f094a08ee71dcc11493a921092dd630f83531a361aa42a68b3b1bd129ce3a6811f09da0a0415282a90556009430f8353093612ec5398b7528160dc48e691df142e3084319848307c242cc11896149843126c37c8949233a395a5bac49b06a60dfc6638b7494e7126c154861f06a60ddc53986330a9a5794b0a4a73823e104c24d87450e9a18b401285b90c3e0d4c5398b758a9a) (ReplayFast.packedGroup 6 0xd1c7fe837b1b4651cc152827086f7579430f8025136a550c53f811d0f3a18ec2568b3b06db48f47a14347863e023c897828f01c2089489b811505560a948e483470bea16e40a88402868f0c7c047912f051e03841129137022a0f3c15582a52392009409d83470c5a3e0413c844a868f368c3c395cd08ee51ca147c0e1044a0c7c09d861f05560db41a38e571b264a7457b8a9512a62ac4b0f9323097609dc13c828e86db0384112808f03620c7c07082250c3e04ec72b8af706f60db47f5442394760e721b6cd930a320db4845437b863e038430f813b1cae2bdc0ba808f044a06cc1188d930c3e0a94155837b0ad622a446691c908460504225c15109da100a211c61f0bc619521bdc08f2392364c37386e90a3205040a8837b06db09e41b6437b9b26100c8928f55198e1bda1b6d32309150d1e887836d2b890cd6060929a863f04ec07082250c3e0a941558335226e45d41bd8b79068e10340e1d0ab063e0fe40e14347a26e0dec5bc861f265652441a394df102e0064026821f044219d49858423093614dc92b8f0f023a3faa211cfe7097645cc59d8fea86f7023c0d891c9068d0cd609d80e10c3e364c72b833516f2467219ac0e1044a3f7c09d80e1044a023c0d882a5239205440a08edd0c3e395c6c98af70556009419a86e70dd21464245837b21e243a42fa827908324e944e3440d897614dc698437ba3ee524c4da4347a9be4bf48ef8da2866b395c6c98af7263e090c1ae8ebb183104ee0708225064213b4070813b0f0e0aac15282251b464f2c1908319022a00941bd958d049a056c19a808704ee36042a784e3134e419c2068771068e3d3c29f440d869e3d4429c84472b26093a19ac3192b1a056c6d193cb0f0e379c30f833526460a242fa96051cd24e943068347004a153c2718d171d9a0884038859d083211b219ac15b1b4604540128279241a0d142018a710c161cbc19a4403804a10ac832842e86f7038409d82a5044a368c1908319022a0bb4138c8170a9d077e13c920d04e504ee0708225064213b4317862d01c208941908025054a0aac0ad813b076a1a744968987136a3d442a286a90c862cd209dc0e1044a0c840ad82ab054a5634317862d06320454091861f004a1c7c0ef813b274e19e48ef8399043e0884043840304e201c209dc24d0c3e00943a68feb063e4214755821f044e08a409d91df21850c7e7228b3a83bf00946ab8a8516022d1c27c84ab224e368477d81df0bc601cc25d81b713a610aa16fd07d1ead074657b8d2d268d03ae1da842f03a61b5c5f540e180b6038419080eb0a920c7c0e882df04ee4c8c225837b0b72108459484172b9a12447fc8a0f2192443c7ef437b8a82373a16fc05b01c20c840e8837b063e074402d82890c3e152407580e106420aac1da834505be16e45948beb1fbe443cae2836d1a62103481094ac85bf187c21784b31fbe443cae28a0f1de6030460741d1850a1524b02861112be0c7c02d80e1064203ac01282ab04f207441a583490ed2085c7a88573083e013a0e8d3232c0a18442fa802508460b7c40b8c251b9e08840e883e1082a25f4019442392be00946d1897305d6241c08d90671b9e107c20a8ff909221de42c5431f80b6038419080eb16f20c7a1bdc94908450c7e02d8fde839b0ba40e682e683a710ac21784b308210386070845b00b624cc142844a81c313b422d8087011a01cc091805b01d6152430f80250632045453884e30a820a1415580e110ce283c7798ffd01e63fe40e98d9d19fa301c6848d0306f63c1a079c49b09660c7c27e8c0e81c303ac02d83190a92368c30f82ed2bbe1dc4070858309663fe477980f3090f2a147ef40f388ca13e485040e1a27200949d980cf0432089c07085730a26126c5078ffd063e303c0798e5c88b703ac22d893d00b615246d18de709da138c243842b085e12cc208886729be24c4144448781d6116c27184ed127a3cd402d85491b46379c012960512e6257c308855b0ed215b4214848710ce104424a827925b5121e5bc90a720be42c476190a1090e3c322adc54912be00946d1897301d6116c27184ed127a3cd402d8de70c3e156c43385930ae610a410c93968b2712ccb0d910f1cba3faa2bfcf510691156e4af84e309da368ca6f8b791c1a418c85490b1214a42847868ecb0cbe0434516893489f32c040608b4688b7116c3b4805b01d615246d18de70c3e00942b684ed085e10a4b02895f0c2213e4a538551082223ec538455184f24c8a27cc76b0ed23c2c89c8c2524e2138c10f82210a261254236cffd15d2397222dc05b09da116c144842b028e464470a445b89da016c18c8115057215246d193cb024603ac6f3861f004a17d4734897312be11b41188215043215bc23b84951d0a1b5c155845b181e2c247fc8ffd15d255845838d9c88b7116c7ef446d8a92257c0128da312e6016c9e58e690bea13b418c80eb1bce187c2b9849b09661064271815b08da0c8c50386d7068e3c9c27c845b181e0c7c7798ffd09fb030472e44f99fd23e847f589bd1fc5116e22d8e5d1ff911b6b02860d1b464f2c7858ecb2bbe268222dcffd0dce13e2225d1370847283c57b40eba29e092c2a4805b2b1a023c76e8ee1036203ac6d182e90366009489b8af7141e17d4b0293a50c220aac76b440d9ece116c76f43cf8bde09bc144436d95ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67e5018406830717640c141398cbe040c09c410b847a147435d83672805027e1b386bb0a3a18ec06a823b02ce155cadd931d107a210441c87d5110e084c458819f0a06027c296810b070e01d403b81c4880f12cc1fc84071236125a508c0d70476127c1b395bb140f585442087c310e6539407b4a0389660fe43b587772a29077e0ef842e93ef1064a1d49f5aa120d2c33885a08bd717ac50142938bfe0a4a4f9c31d0c0927c601f946c81b7036c92849e9abd624da4e8c35b06c2318a4c7c1b10496263a4e6c24f06821be24e3c083239126f617a94c293732c342538ccc92fb25f482b9112936f30545fd49b587c2013a4d6c87b099126ae02b8fa8934f18ecb0549a39d4a06447b745d78bae57e24c5cbfb26d233924c3cbfb17ea14745a4411989e604642a381ef02fe13724bec5c50b9a41620b7cc9d173205bc5bf47839d02114475f46d98f8e1c0c3ad80231e9119ce28485db0ce61b6209fc171027d1d6681f864d20811c8e39187830eb1103e3b6840e8e9f1d3c3c3497b85de0ec2308c7510c2123262ff88c892c31ff468a41b5ab524122037ca7d036900ce12b806f0065108e084842292bf57bc5fc494999b22522464c5ab0c5623248a1494da9ce3a9a4a4cee52af61d6a49dc6ab2a6114ee29d80b0926b202c501492da1221372492ca9329991e5e2d7879691eb25544b381ae918b177414448a9915241142d590469153169c2d2904890ab00dc9df47ab8f5601e21cfc58907c9096610f83b1073e096414b89549047191ca8f481f84663cf240bc6bb1441203e614880e8f97204c3e5480f9cfa3ca2269c02909a631fa3d9d2f9147d12c607784b08ee73edc782475b9e8e25ea397c1eb02b91b4e3ab802c8d533c241d846a190aa509a075c2a901d5190e04289e48a9f2c8428c8b1c8a7b1ba464844d78e2e1c5466044878066138409043998482493c07842df834e01240d1814b1e4d0b6e16d8af683bf243421441438c5a27da08fc48b0a2103ae07580f3823e13ac02d40eb81d6050c20b8421050a03cc979880f005903ce0798e290059050e07581430a6613ac0164143804a03cc0168e090c5a1ab432185ef051103ce07584eb0cf103ae36986a10d6203ac14282790da61aa4ac682ab0c3e03cc24393231fbe3ff416f8e5d09660472079c2ab0d4216dc9d2961a81d71a84662860d0da61aa42db93a52b9a368c6f382ab054a187c01280eb04ee021c0468399011a021cac6802509de138476680f3090e4c8c4878d8103be153c7fe8e5d096623ea079c317011a56346f680f305da36640a1854b09f23bca0a1cb0100e6009426b8d571522449c4e68ddb0dd2050c62640f39bda4c8c4878d8103be153c7798fff15d203cc3748fde83bf2a4429e40eb9bce0a240ef842b1c3648346f385b709de03ac18b83451ca51cae27781b08e3f2de47ef46d38d4238a4354c6a9011a021c2fb938f004a427463486db0d4216dc1558de7274a1b4c2c98b03082213bcb0d8f968da7427436946f79ea212d2369c5b7274a379c01284e109de3b342a78a9103f2376c8408dba8d5317dc84e82890856385472185df241a4e3c0128c690d420aac152842f097611bc2db93a5004a1384277912d009e3b342a781d72c363bcc7cc87b31f8a36a2350c02d0cf317dc38446438d361d043a4909e8c2318b43a68a128c170d9c4db45e1a656112a1c9c0af0725029636980a4872b186c1ca45938f0a1fc22b5c72b1e39096e12d89f286bf1d6c47a41798ce205e20cac35f0329007e12c801e8ab70eb468843a384b627c20dfc1bf074514ae11b852a8a7f04244d645398c6a18dc3f5450d8512385421644fd8bde1682038c41900e1050e866849502862a42248c44b29be44da245c21f044e41a223dcd57095e2c0223bc019292905160ab8145006511b612489a286b3502c1ac434d9ea20d3222dc50d045d100e0c981991d190d668e6842b26ca298a1abc073063f0974144427192c23d3c98540e186e258da016c05b04e200b40ac80e084e30c84016c05b01c2100c070854b06ae2bdc0168271063e368c070861f1b260d64a39845b22de274222dcb73122240521acc2a515ee368c4dc94df09c6219c5b98fea86af0c7c6d18271226e0384a6f802d0c3e152c1ab84e310ce0d621abc4e310ce3ff453f863b16c100b618f80e106ae187c2a5802c86870d0c57b435781c20c7c6d182710c3e152cae2913729be3d0c1a3824309c615a443388a91ffa23349bf8a7e84e303842a5844b15ee0c7c30f82710b6200b41ab444b9fbe10364fa8f6084e303841558a91063e187c9d295cd04e211ec24a8537081a00b47f3427181c20a9418f86310c1a44ecae693a505562a446f381d70c3e1e1c2258af71b2600b47f38ddb04e100b66c98af71e86571412191272b861b943ae863b005a309a138cd93004a3f9c25d827109320a241fc8e15140e2dcc8368f85218e228485b444b9b4644dc70282ea88070094155814d048e23148fc81c706f7022c042803286db1da475543479e865714255910e863f1534070428f90462d4a138c4bb044b106424c41c3a17e430437386e9224904ee49685a112f217bc13783fb0bc103861a3828f01c2089418f813b0c3e44dc7fe8271081a587c53f811d0f3a18ec25682a51a8657941b681c284e30c7c070822502760a3c89b8933079e) (ReplayFast.packedGroup 6 0x54276838b070e4e3c1c5822d002a08a410d877b09be152c2898de9035e4d022e0c09b0bfa4b8a1c5c5c1071514568f9813487170a046fd8d37070e37bc331801509da35e40fb8de8870f0e1c6978df4870f0e2c1428387002a16d4116866304a20ecc1da818b050637046b28d3722d6015c1f291950972006c6bc846f1bc6125c6eb8db10b0236e46e88099078a35cc17782f12779125e1e3809b28bd0e2e142838b045a12fc6ee438b870e126c00a822904361dec6b2838b08ce13b426f8de9035a144c72d4387802a16d43cd822da7f208b2192c60b17062ed2116cd6501d608b414184971bde19346fa422d845a01cc1c38797002a08a43bd8325082a17dc28a8de91dc20e2c3ce4325845a01cc192422d845a125e1c38ddc845b00541168415082e3564075864d1ab908b6116877d070e125c29b8797870e062a0e2c5c703890e1e07583868b8313ac00a43878f2e0054209841f0842198c12e82891bd2198c1da8def1bea34dc6e885a500ae0e1c6bc8d53032226ec6f191e70f5a1b6c3e7945906fd0e1e6f786630b8e37a400a88f309e236f41c38dfb0b820bbc5884797802a108410d8229035a1e2627680148b831b8c6fd418b8ede086c2b94015831637bc2e08281002a34da2e0c7891b8100569fe8dcb03164f4c6e28def00e6170433185c700ae00ec1e18251076a0a841548df51b7211a451d809929763af424e89f110a21b6c0c28015024a0dfc1878d788f13062c9e98dcb27fa198c01f8de907d752341f545c183160c9618f866283173714142818b0b8220c46de8dcb27f235943cb85e30cc634dc3c480ef01da0a0c6e08325105e0bcc9c5482f876a27a460c418b850a17041878dc1062a37ec4188dbd1b964fe46b287970cc634dc3c4818b071620bc6e8483187660ed418492fc905f37043b783b50ef61064770870715111e5e23482a91be91e26150803f0cc634dc6dc93c305061ed46e087a9160637a22e0d3fd050a0a0c6e586631af234dc6e08057031e0aa46fa85ad08d212721c5d0611bb907de02b89bb0dc607da166c12924fd07de8bf8926813b16ac32f80390f2e2384afb8733108e21443e9809c823307dc0548535233e33242cb8118813b22841668233102226f40dd88d10cbe040c12a8041078623c4417838b0bfe1fac04e8bef0b8253ca04ec053013a1e22417c6bd106220bc47588b70c8e5492134c5c704d1005605c807500292fbea1088ef2a49199633284f710fa223429147978f2e52d2348c5ab0d2248544764a8381de00dc3d887bb00f2002c8c44a69825a0c024c9c30105fe0d4c96f46ad875a0aba02dc62d02121ab402d8ae9021218b42d8828313364d7a02dc5b1232a27e43bd82290a92137c289940b1bd24d0402d89928d5b16c48ca89f91c4a1ab45f782830ba62a0c2a48a6897df38944b74beb86f21c220e8c6e503a1076604c85ad0d8a0f0c0ed81d9006e235c67f884701ce460ca5c863b0ca6236410980ff00aa344a5f3c30b28992ee6814846122b63c02539d10310ce0ba2352c6a514e528364798a0c95a30f245684b0380763aca0f4d3f903d1102e9fc840a8bd71ddc2f548c588362c0a40fc77711890e4e11c881e8237046c1c94351a8fe0d42071c97901c505e62d98178869b54241a64bb187662f9a5bacfbb28cd29ce1bc83ad14e529963c2870b1c8629925b9c36b00612dc638a8b1295f70d5457d4b6786fa1c225b0c4a92b4913f62fa84fc96bf3b7424c402f848200ba59fc0eb167e2d062a48a38967f15345f9861f217117c635385f10e11040608093fb032d2cee5ce84af15692cdea93958107a12cd61548320964334347ef414f8642053c9824b098a921ad2583d1d5213a1872582c5ff1ad12c0e24094c4943316a450c4aff91221eb2160c2c100292bbe02c93b927252ba62d895950bf241bc6f341ef81de512202fd46b276e017c03081ee95a309549e7459ba0a2166c8544acf82fa0d22135c84710a221248aa87b104d52b062d6849c957742ac831904b215223dc851471b8afa15e49f14007800e5092164c71b05924b5255ccaf706ba31aa137c5a104de3e024b7c5b71ce904f6012813c838f091c0128a17038e0dec8e644d789ae1cf24aac14d048e00941d2921b23f2032c4aa472f829a32c40b98247004a04f490d445b8ff625ba18dc45b049d044e089872e83a30c6c0e847738ee63bfa559c64d1e012ac67f6864d1fcd2a7e1908a9588962bda549c64d1fd92a46184834a901f203c6174a7f8eee1dc43b480170036060a2f5c76906821d6a2bbc6a50bd615da53ec35d0d7a4ddc2504a738e4215da20ec41d159529b6803850e94c7086411381ae947f3d44533834e947711a4ac845dd92621772491c2f10206248a516c2a9226d28869f0834a8e0b1b343824a19a9ae002c67f4a1385461872508c42b090210ba1a1c34306c60d845b34a03957e4c745b2472182121e042f685f30e41089611284949393244407b44d3aa9a134c54f494592220efa48dc7692bfd17ae08485ea81e30904078447d9fca11747f744378aae155467c420b8c7228420f1c10500721714429887b0a721faca1389c9086e512c23e40e9841603a40f148c5844e2512296d3af1189101e84586e90dce411a1c3c3b51c960dfa035c1d50e5a01ac11742c58eee4f8424c415582aa013a0e2c3c90589)) (q (ReplayFast.packedGroup 6 0x59d4440884d290635d43058d770b5a0f6a1f1c5a9246a59d21ecc4eb002909f660c94c081471834219401587c6359c00a84df014503362ab8553032234fc60540a3802a226c0258df11bd637f4a18888b10f65a146f2405f819a068c0d380a2802b373420c889b1bfa005413e8d5500760f646d2805f2d1a238473088470a6a214c8d78c0b090238ea1eccd550076305473783d92aca392221bc03b008234d213ec0150832111c21b8d4b2aca34d46fe8041133a356c44d85570aa62384b468847109a353c42988910a6a14848d786e7090235046a4892104fa34f221bc89b1bfa00ecaa38437108e5a344298c0b087612dc6ca93ff1b3d12deab28e46888f37f460a8d39007610dc1ec968d2d2110ee71a95651b21017e60a8e6f1b4a392402083d8802b37ac44d84191bfa00540fe81e9276e109420d8dd32d3637c200ac05f182a36b400a8d950876217ca2d40159136106401280432d0e0054279405f9bfa226c20c8025008630542ab855302460104470968d133a21344488523030a017c2128e771cca0f6472680152d0d10de2ab85532a8e0644a1a43d98876217c1ec44199ace0f8e44d84190b5e0f8c23484370a8212fa21bc55519a10f8e1f184df1b990f8e4328dd91b9a16bc20c8dfd0aae154c2c08c0f086e150425b844707c633ec2ab85530a8a30a21f1c4b7128e1024a698b31189a13b46d28963149e0f8c4d04b31881238e44908e03166239942da85d50bf12cc6b4d8e60886f15542ab8b4f086e2cc431480c11a4215346084b4f8b0230ac2aa85812d42534c5d38abd0a9603045a74c2b985613b46bd8c4d8ab215540828deb1ba635c4b4d8d39274637c2615ce3909da24846cf8e611c0606440c98d4f04f63842607cc0f10b130a63148d2490cb37f42d78dcd0ab250744328c0f91025a62490c5590aae39e22d7cc151bed0a1e1438e188833305420c89211c6600fc2d78e411cde30546fe899d296a39dc423842510a63132490cc151bfa104c20f8e411cee5a6c73744199bfa1064209841f084237ac26f85590aae248442c8c0f185238fa607c5570aa61b8c9d885212cfe38e2490c5570aa6220444896850a421b8c73244199b9a314c20c8dfd0b5615542a98c2b08d224846078c611c69303e01f8c0f108e214c6fe85ab124211a46158c53084a15642ab83f107de302c005857b1a9627c447c81d70e6230bc259909498a737f42d585550aa6314c7188c2b08d224847268c618a6a30bc2598d0098a737f46e6803f0b5e303c4ce9695108d31366058d5e985f15642aa85572d1e33ba2d7cc2b1bfa16bc4908c150ab2155420c8c4d1cee30bc7264c4d9bfa16bc490803f182a15642aa899d1cde3924617c469090214d46784c2b9bfa00fcb468c151cce303c4238853185638e420c8e65133a3982615d3b1181639942128d4e98530fc402c8d5a933b155c2a9899c984316bca5a91a1109215f48bb4c1f86da4cea60cd181276126764ce94b4982b0aa46e342c78f0a0b1a3cad675020a1e52607c5ad282d302e2ac85572ce510ee22e843a8bd317a43f64827857e1c4441345e98c76204c45f93910bd244149404bf59cfe3a642348ea695fb3f842348fee8c87005c0108642942f2bf465289e5894255fca454201848e00948fc89e483930904b1c41c7942e07240e3414b829632c40b991cd048e0eac09e82008eff05dc3bf911697df538420c841b06b12ee64d891d4970713ec8d595108b47168ca884b1193d22d0a581c28122592ba65bc8a44871306ec1c44a9b84ee110c0484a99825a3d82536cf6f0082403a08ccacb094e2ffa00ac01502310c6e00a831a92df00544b7405f802a017a529c01515d1262600a898888e3005423840ab802a02aa527c01514d901ae00a806a939b00544e6440f802a103a19fc015067d0b7e00a82de929300544a44a27802a289a0e7c015039d28ee00a8f86828700540a14271802a09c2511c0152031287600a8e88940f00547bf49f3802a3ac237fc0150dfd185600a861483e300540f84617802a185a4dec015153524ee00a8e0e924f005454c48f3802a294a478c0151445234600a8a4e916f005450e4107802a041a3b6c0150ed91be600a86f88d9f00543674699802a1a62340c0150d0119b600a866c81470054051463f802a18fa31ec0150c79158600a85608abf00542af455d802a157221fc015087d10e600a843888670054219424f802a093a117c015045d228607582ae906312bcaf7482f80b212723e7c23d25591eb6120863901ae281c25047978036056c49d440388063b6211fc23f0466301228bcd051952145c63e478996de0d545c0477d8a9612ea3bdc24b12b91dd668986868e930b7460542578b6e095c33895d50b421d043a484548edf31dc7358aec8e4700543b487710eee0e747bf460b802a1d442d9860b210d198e34b89b08c1703acae68de70c1a10cc9f643b58dc63dca1d9d39322821474a11438b809a52420d5c08303550e1e10f8f76845b0e9c3914229802a433c9f44223880e425c7f540078b8e001a10dcbb920890746041808912e901c62128070831729d40194015870e0e2c331825d05121e241c58387045a005411483b30ede086c1da877b0e16137c27585131bd206bc9a0818b0a92514c9f4858905da1e24305838b070e1dd411189f31c4638840e88e0c8c17) (q (ReplayFast.packedGroup 6 0x15d4a5f807315960bf42d78bfe8aeb15d42d7c19f17e515d65658353094220fc466884110e61f0c125824102ee2ffc06b948b05fa4af4b2d83e700e62fcc9b68aa729a5020656586cb01020f9c2d7824b2c46126c5e685590c7603545ff84b90aea11fa2d7c5af115e210cb1d8aca8b5f2b2c2bcc1f3180915d63bf887506a62c2a2acc78529c22fca17ec53108de04620f0cacb094220f440d8bdf17e6023c2fb8b670cfa13c417e842b0572464c0f0455797fe4af4b2d8d8729164ce42d293ad251e508a1c6c215071915562a486d3097d103e3b886cb081d154e28e8cce8a6b3b7c7b884611ecd145e1e183c521e911f623e8fe08a03064c524405f8092017c79a44d9933e1b3a267c24b12b113265b08db4898f2d4c1b18b44896f4534b244015802a209a22fc01509b1027600a809c83b300540ec4447802a29f221dc015104510de00a91b28833005495543f7802a1baa1f7c01529e50f8e00a956687b300549be4213802a084a19ec0150f450ab600a87a484d700543b2410d802a22d2066c0151161024602b85c704d50186030930480cb0de41b9875a802b37ac4ce8015008201942ab85530322148c448884d07b616b42d740659a72226c14283e3012201940c28df1002a267402085570aa650d4a4140918122374a00ac09107c60054066810d116636346c885bb08261e6a086c0cd096e3732066c0cd09c20052066c09107c615542ab8553087622cc6cf8d91021a01940c280cd0a4600144d6888a821b10ec6cf84371a6a04346d580cd03320a0c6c4410d887634d421b8d9f019a04340cc8d8880cb106c032946a821b00542aa855711ca211c8aa887b0992043407e8d850a020c8c19e845e850f16cc2e993f684fb00944b340cd8aae154c29185550aae222c448887b109a1064263409181223794066801509d235ea066c287019a09f46f8428787b23732066c01507ee0fbc33780cd112e09fe07580a381461d4c13f810912e5028e8d28de7014509fe4b787410865033600a83ef0cde0f8c26780cd055a04244b980a30b1e17446f38b870e82093a051c9730b664fb405185a0819b0fdc73783ef0aae154c0668d5f04fe381c49088591122111c6d6852303260a1a066c3f71cde03341f744cf87de0fdc21280eb1cde357c066c447019a36b21f7c3f701220fba1fbc28507b2024400a83f71c5a38bc6a384e9019a36321fbc5ad0122005421d843707b6211c4298c0b09c2353a1f7c3e30556399a1ecc3d9002a16ec3cd83e287b3005404883d9084219a21ecc015012213c42728d9f1cc203346a74091802a130404883d90b7620542788da528a6217c6aa43d987de3732048c3ef07c6155c2a983f710fa204c4468921099e0f6444f8d8d1c0203346a385232762010c03181851c62109404844cf90fa204c1f7801509e24ec43068e3087ef0fbc2ac85550aae59d408684c9098e003407e857d0cae0fdc42e88590f3e22441f180150aae154c290843b1b1a22cc6c285bb009636aca2986e91a6a3624280830728360c8c22fd4251afd0fbe2ac85550aae0fbc26484c7000a14d21f7c5590aae21f44408813109a0fbc1f8857528f910662bc83da87c7133c22f83e30832267401f85590aaa155c28b84c9098e14d6006857927b20fc228bc99d08be0f8c20c803f0ab2155c43e8881102621343f783ee899f117c1f180151136138421d899d1b3e3984066827d1a9e3994212886488bf005444d845f099e15bc270856d087626741e984190ab2120429d8583020e1db447888c517de03ac28b8d9f1cc2353c733819108d22e8a28bc89b099e117c24085830ada15bc29d810711e203ac21d899d0832145c6d28e6f08d259da28bc89b099e117c24085830ada15bc29d810711e203ac21d899d083214d46d684690a82145a29ac89b099e117c24085830ada15bc29d810711e21db407588c5133a1064b3b968108d2357a1f1c01509c210ec20c899d007e364471d85351c720f8c71f4535933a10ec6c8889b099e106443284b3084a03ac6a48e412d0211a46178e3888bf133c2a08419133a145c22f84691ca2133c075854b12c5145e267889b083215642aa8cf10a9612cc4b144cf899e1d7c58a8418899f005429a879509c2155c2a98cfb0ab233cc1fc9345128e29ac00a85452a8a102460f84cf0d66532473885168f2b12fc44d4535883214d4060899d08d21d7c21d889b002a155c2a9802510da2ccc25f80eb07f22cac6d68e41088a09f473b85b3183d14d63af8553159a10644ce85530ebe30142348559181a26a42ab8c130876226c01f83c3017612fc59580eb07f214d46d68e671c821e5413e80591cee10946af486d8ab2154c4368c0c8ebf1d7c07588e88ebf1d7c474c5472d411d7e21d899d083215542a985471a0259e42348dad1c821534b3c85530aaa155c68e80150cfa1d7c69584e110ce1024a69873504fa32cc69488e917792cae4ce841908be11a40758e50962b15542a98d01182e030459c499d87b23732436ccf301822caa432c865083221b44b1c5550a822fdc66880c1162521b643284190aa62fe466980c1162921962aa85530a96151c671485f9816033442c96831cc119a6272886c8c1b24846058e0104fe351a25bc4f10029111e2748014883310646b1843b89de0052086c669021a4fba20cc3d91ad6010400a84e11ade) (ReplayFast.packedGroup 6 0x12e401a82830b6a17e42e985d127e60f9400d91950186101428784e52a61030e141841f0b6a17e42ea803500b6012c15786ad07ca007400c877b0a96445424d85e301861c3c1fd40c387420f9400e9195018619f4185891f294627a4a518119076e20f442088eb0fc60b3437986ed130e1d848ac42cd988e2b945eb881d1869030ea51831d0572030c1de8839107e20b44668655059a02043148bd8859b0e24116cc3114822b5a061d4a313d100d620f84bf0a92107c2da83e5003a0a0c00c804b232a4e8402d85f90ba617542bc84bf0ef608b401a849b2b8a152c7af826303c23f8cb018ef11fde0f1422582a107620e047da80c304a60264166829284c7098c57c4579883e16d49f983370d690fee2b6866c845b107c25f85b527e62c24141841f0b6a17e42ea919507ca006425f801d0ef617442e79115003608b41fd891f15d10fee22584bf0ada1562116c283083e16d49d085f90baa012c8ca83e5003212fc2a5801d0ef6528c9f9911500b6006c24d85e30aba07ec060857905d608b45148b5507f61f122bcc91f16f23bc22aecbc7048227a2131caed15a618a4844421d9da2098c73f41fb93d2307202dc283083e016c0fd841f0b6a46547af80a31ee60f9400e8579003600649d09619222a12fc3bd935d0d9a1e5c1748f5d0ef20bcc5b641fb883e16d41f285790146005c9d0919500961604b0c855d26d644540fd93890d964d7425f41fb83621de400d84bf0ac6152c9ae86cd0f2e0ba40fd8279043907ee00d879705d206c43bc86db006a25945b685291692540c4a581e11bfe222c09481fa843b28dc7f5821d16d5160620f805a8af3107c19b8da28aeb119c7804569999a2e540408cd1161a333c06b8e5e8acf0b9482d82e88ab3093c1c886808aaf12bc683452184a24b8a28dc30929bd14662af876d0855141604791c88337066c64c44c9a476309427e441d94ce0d2a1fdc62916f50f3606a80f924724a92009c0131de20a14210936f0e12088c1538a9e8027137c05b82851b060feca2985bb1fe23fa47f78fed079a16047f180131fd50fee27582850e1210841f6c22319a90f367f78fe508c23bc21ccc659086d0cde2a484be8147028c34d8da280b70aa402d42fd81d627e215ec3cd19b908fe645925083c700fc01d8e7e83c33a54a568e8683370d9c5be412f84da2b3a08cd3eb1429020608c8081180204bc0cd8c050a3210720cdc119025e066c5a58acb04820efc41d88bb17e61524ac68c0917be1a142a086891805066e097854903c6302208cc12f06ce2d2c08c8c0505fa2fca08ccacb010230040978519106102065f9812f1596046460280811a322d2a08cc081294604bc5a58367077e20fc466884110e62b2c0cf8bff01ae13d44ca89990232066c31c965b24be4af4a4581c90bfa17942f383e72726026c97c885710262fb443187ed0e32111a097c12f03c20d4c84c8aca83c304bc0f08b4b057a2fb41ad83d11082466411f9649159508fe0f08b4b025e0af45f6835b07a221048cc8bf30ac608fc60389970a3630042f88569093613244c09654857b04bc15e84af15950af615e95ef025d0afe53b91d4857b04bc2b181e1169608fc603851b18022fcc97c886725b2587c79b83e70982300c5ff84c918121c5431c8569260641fc45141e1825e301c56581e12cb209745e682bb8c76035419641e197e62fb40f083552b1a2f7a0f0cc0717e60174ac6812303c1066e5658bff023214c2097cc07180a15645a5899513322b2c5f9857906a60dcc1e88bed107a210441f8165104221cc466812f25ea0ce419b8c010b961b040cf8bff02324af46c3948b2cb614c42fe83ed0b4a17a2097cc050a92301c602857906f22f7c1b98bed057e15645a5835307a22104439883d110e1f540b28acb17e626544cc8c0903361894310812f057a1f3c19980750576522c2828bff033e300215dc5cd1c264af4158419b8ab22d2c11e8566825f301c602857906f230241b98bed17be0aec5f882b90ab22d2c1a983d1107e23344208873107a1f540b2883915962fcc2fb823d132e1894310812f033601cc03b8575073212cc216842f07f60f7c3a443998aae2b2a15ecc070ab22d2c1e8883d104205945f9899513324d5c19d8c010d86067c7098da6825f2f7c15f82bd180e30142ac8b4b07a220f44108165132a26640c8812f07324d5c19d85210d8622343f6439993322f3406a931d04be1dd41cc4579980e2b2c5f985f70ab22d2c11e8785132e14bc33c87f11c861b24600933517da0d6c1e8883d1072208497a82b925e60b745ef958f17e215d675c81b7067a03545e645598ab208161be96230972023c297805d0bee19e490784f1040a10aa17ec35d229e2fb20f1c6db03c60bf22b3c5412662300a17ec23d06ce0efc42091990ace30120f1cbf3047a301c1b383bf108221cc41e88eb110e1f544ca899905fa178c2f385751802498428e810b02ce549c28180730b9219fc05083e7085a00e44e0849b03c61f222bac23d077e210443987c309ea067c5ff8acb0232522c06b8d8701ee14c404d807727264b5c06342fd847a0d9c1df883d11d61bc4600819f17fe4af4565408185fa020460342fd95960bf4602857506a60d745f693232c3e09745e68bff01aa16522bacacb04820efc42091990af20bf62ba894305fa0d8c0a98bde85fb)))) (q (q (ReplayFast.packedGroup 6 0x7ac0168d0f028507ae3a687450ea229e42ec41df8c5e077c0ba8757021218b47c0827703d62d047fc41eba41e12fa0efc7570ea200b42fb8704828707ac0ef854d01d62cfc0a18757021218443a882ab0a923fac51c89b703863c4c0fac0c1162d07ae0a18757021218443a8855483bf050c3ab81090c221d442aa875701d6408c0c4ca391ff1050e0a181890eae1d4401641898bee050e3a687450abe16c42fc875702121d4453c814282ef1da43b8877722761a02092c4ef1ebd02c635c87110cfe033447340a79c9e19ea052c4bb03bd016e0f581f5045d012e2fb8e42800b15240cf80eb0ac613d4052840107fe13ac00286db0a961aac35386970d9649ac01284e109de1684289841b13ee29cc10f8593144e3adc84d83b11ffa3d840af88771fe50016270805b000a029427580eb0096106c43384ef26ca3d8406783111ebe2a141538a2480b7012c0528541033e016a002c04b014a15040cf800500b758b40588f45199215b418d4005814a012c20d84eb01d605dc092800529e2016c0c881931d8a140202dc0a509d6012c20d815f01d610040cf89f72136158c27a85231116224443d884d11820f6c270800502ee049405284eb009603ac200819f13ee13d423e821b20161c6ca8d400582ee0494052804b0836048c9b284eb000a016c1bf40058836057c09180eb0802067c4fb909b0ac613d41778311060e13847fe8005014e21e2092c0b7014a012c20d812326ca067c2a48541024a073409181890ef1073655b93391745062633e8353039905de052804b0836048c9b284eb01d619f42a48541205604940bb8189039b0c447fe8e970322047a0c4c1230ef2047a0bbc0a50096106c9b2805b1509057e02094e2814f3ff40c8894c800b00147b685231116224443d884d07b62eca002c0050a463ff2002c89511221f4c4268005026d016e2708866809713ac37784e10ae61da4289815f23a6219c2a584eb0cfa15242a0819f01d613d40538081150a047c025805b19ee35f459240a79e46087419240a589c2009405286b3149e10240fd821f25f255140bd8549014e2a8496682ec814f138401280a50d66293c28787770ee213bc27581fb25f215040cf80eb014e0734287877120e615b410f80eb09ea0624468817683130bbc59e83d7108e214c43d81891ed63f5481b89231ff60c447f44189a70e3f6c7e78f5d1fae16b48c7810512323e7c13a8fc8814f029427084ef09d615040cf80eb014e46bc119818904c740346cb8efe84673d8c76f84691ee106262758189007a010477a418989ea158c075907309d613bc1778189032608cc215909b04c60f6c423887b04f64e1c7ed84691ddd09ee81d84691df9098e7f0827b02ed08ce0c48191084a2fd20c4c523112a22443e987b1109a0004119909b084a44b403e8188846700148fe8dc9026d001600283db2c41062689691f50f05029e2708025014a1acc527850f0eee1dc427784eb20e607ec0bd80eb0c3a029c212850f0ee203ac3bb861d004a0a6c0bf82a3136905de119900c814f10ac14d8d80814b1384287877109d6152c20481fb02ee4be4aa285490a82067c0c48587089a02945bc80eb014d08ce80590051f9a23dc7d240a786fe44fc053870d19760ec47ef40a589de152c0fd81770149087658084f9267107ee2708510839b46bc509418f84964d920c4c4e109d65514204922b085504962a580a5814a0d4c88785f70b25029627080a510ce1524040867d0a82047c0928189025a033c3538697210229cc01285a1043e3ae20c4cc810b3e31ea092c08107623d8409684d71901047e5d6859f174d03ee5d689cf174d033e5bc837f1ebd016e1b39511107622ec42088370fc61b6c11984f5019e06f4af086890c1245c49b4930700b6130433e867f0246049421880b709e6132c43f8863283a11bc41c882d1082009425c841307be0f842888a4f023e26840af828b053a4eec94b8c30819f0d9ca88883f119a210443987c30466150427a8cd1033e33c431c80cf093658543298b1f0bca4ce48b68d87291602e49c888612cd5033e2a08cd1033e33c41b39511108221cc3e18233163e28cc8b6948b257a01cc1f385e3215a10aa02dc4f50a921504025867f06ce544441d88bb108220dc3f18839046606f4af0860922e24da438a9307098204944339073099621fc431941d00b6062436f84db08f2033202dc3e706ce11bc817847308ea0fbc50b404b9a124944420883b0fc620dc45d8d03122e1824af086890e2a049432e8903135d00d6123814d26c9007601a907b0f0a107c2da828307ca00742f6898d0b2e016c13c804a80b7107c2da83e5003a432a025c41f006a17b416684b9006a41ec3c2841f0b6a0f9400b82830e0e103c9d09195036229fc87e85d9003a26342cb854b0036126c1e985e3294615242b7804b093208bc21881b701f61d6c6868a4504c607ec2ae937101821f84435846a8097107c2da907b232a0f9400e803505061e144c6859709be152c9d081b10096528c00b8707081e43f42ec805b0936178c06784850c3a0a843cb844b039a07ec10e8f611576063c51a8b45018249ba166c41f0b6a00d42f6907b0a96016c1f2801d00961a8c37f84330d5629dc1d882ae81874a2c4f48b64806b107c25f80c3006a0a0c20f85b5222a0f9400c9195053e13aca5940c3883e) (q (ReplayFast.packedGroup 6 0x1a063c087212c5519ee39b809e8cd3129c8b6412182e20482321d3af239223ca317d32d162d010e0a6824723f2010a316c3a10c09123e083848f082109663aa8e2b04b1186e0758a528287050c849461181d6440223ac4752535183606a823524a2181e42085010f864bb2052c021089202922fed123150917a625695c4853f165c170829e83df11940f745e79602129c19245cd8e4a1ca45dc45cb83761c5c21b4471a7d24c1423888d28b93282c50445c1873a36dc21145b18e122bda2d7c7170e791546141855085a30b4417f42f3a9da3f9a178ca4505e60bc222ccedf05ee3c1222bcec708b2437c22b90d0899f472476e84ce8b3f4944a8791708b2b478c96782b489b3009426c405d829a0172169c3a105a62dcca08812f009225d478889708b1f163c5c2458185420c82100c0250c8507e60a68247035a080406581f88af34c0493145778c7a271c139456595720d541b18cb68abb165c54686168ab30df433c44478b12111a137c49f0f5906ae0b981aa825704ac13743ff967a0ffa298c7551541040649d85a0812f025c08044c39c7a1b62249c3c515dd060e0c1824e84df0dc413740e9846a03a2248c2ef092111563ad83450ab10bce17982f71eb90bc67b98fdd05e22912223c5970ce228aa222cab11fdd073610b822713e506fe77884551e0905b610492b7119e02dc8d49299055d05a66ef960a8263562c47f86d50da206fa08fc5c51c2503ee07d8169175103ee0988bad0a960204928883b1176210443987c32cbe2adc07d896912da047c5d1858b039a18e4013916d2916456405e8625228217148f387a90dca124c39c411f82622eb455b80fb06a62e544b584b3023e17dc33c852f213a390c33e86c9123a11f41fd8265088a2e9a08fcb95033e2e940988bad0a960204928883923522adc07d83531756443c54286bb16ba18ec8f183d904ba2e441d0940481f7152c040836f0db62adc0b682ef0a8204c45d69251107622ec42087e3174e03ec08f871526d2182448180bd273908e633e823887df0ae4738416d96de111c0988bad0a9602049288841106e1f8c5ca965f156e25a4237819f174a49e41f78541174e4da40de925b02da02f4069849682db4944420883726d206f492d84db017a05b424b43ef8a9602040988bad2cbe4cc41f7444782622eb42a5808124a22104439836f156e1b6c5d1858b039a14c401392bd291610fe05e862523cd0dbe5d58b950a9602041b78ba3033e2e9455b8131175a494442088370fc608dc2a08ba701f6047c9b481bd24b64cc430484c30d0a02f4a0e8869026d0fbe2a08ba686df11bc0988bad12d225b455b858b01ae18e49288531257a585c0e488411072179c2f28621017a21cc23f91410f4e1ea43f584930d72033211cc5e308761adc3814169a4ee2ada098cab70a9a02049288841233204c42a48ba91bf205a42b2413182622e520b4c16916b904c63518131172225ac59f83a7126904c62a68b3f0a8a2e9c1b78b6f010215245d4823924ee494441c882d02624bfc5c0436f92d6202c5024131826215340404131967e0dbc5b7932510821f8c79b8353106e1b344b59627101615142f1843f174e1f7c319871d1c162354731864f02621fca1b7c36f07dd05a61208bab02d20c8c2ae89e882d318ec06a8241175625a44b68a851702128498e96510392111c42088390132181c01b91a923c6097c03e83e90f4e05a46b482128abb18ec06a86e90bca1284b2881c9107200dc8d491e300ae28c498745538aa63352207c40f0e05153e2a78b228aab31bc5e2836316f514fe31492688a470a9c862451185ee3dc21f5c5a907d5143e2578f7889ff03547a696490bc613fc451450181aa0904b1d89e91072178c27fd1a909fe0a2223ac63b0f7a1f0c8d488d909f6194c12e886e851f090425680d501ee1f0c46c893682af05440ad8157051e1404a5183531a1a1b34277935d0e1228e42f1847506c2030a280c28f02b6054468744d7a22a1524b02428f89ae013402480eb1c4e012402684d701d6006414784b30a82113c815428f82a2056c024804d008a0d4c26b80eb0a0257141a18b7902ae3d0c25d961f2056284414785e31e99135e0ad815106a6443c26b85018bee0a5226bc15102b6443c23e86cd06a624a4277935c88fb27443c4447986c22d4a147cf4312a60d8c1b0828e88eb420c4f48c1a88e72e3c1ad8c9688d74a2c42088c71a0111561798eee88130de497944058cba13dc26541e38346069c11741a183c63a6401b8ef480c306840304403a25a0a145818b3d143e0ffe77a803d1ec50fee120831a87df0eb42bb43d78d9a26421c4c69712f210ca0c5d323031655321a6c0cd114502c605887ea813b0bd404e41eb878e07aa18dcbb70d110c1e9f9922a85db1e3c30d8a1c859b0a042768285055713ac13d429d8106050a14dca67069909ee190827a815702ac157427b941e1c2454a4233a13a1e32115cf611fbe0bc47e5421d8c7603548a392870569010e0d881090782010c4f641fb841a298a0f5c0370b4a17020efd0bd11c9053e76c84031d91050e4c48966805b18bc3168143005a1d5c084874d0ea208ac544402d8eae1d343a2875103d600b452981fb029e0a2434e84550a7d053e0fd81df0eae1d440f5802d02121d343a294cb029e1a74a5386d50a7d07ee0ef87570ea2) (ReplayFast.packedGroup 6 0x255c27080930ef203ec036807b95fa3bc2036c06d1dbe3d8c23486f280db2fd403685171cf635cc7d5406d834201b4b0186f31376114423487a715a2402a036ceef1dfa199477b40698756038c38c85e3028a00ac01283ad074201a425982a705521c6414280e3050616cc7f58e951ebe064407d913f0ada160c2ae855f1b1d01a607185b30a621c641428279050619f488a891f151209945d085af171d016e8da8eb480570a1438c828300b63fac74a802b00f603ea015c2850b6600ac3a180e30e9619b402d828309d610a430587190cfa178c17185d7049e1adc2a48fe712221c1c990405b8e3200ac07186b12b8a152493b8f4280570a14012806d00d202a407185b30a6200ac13c87190506028c18a82a7136a36bc071806d0e32016c2f18145851e2a12036c0e300b616cc03680a9028a0c54034817f042a001410f822124aa0a0c7f58e951ebe064438c80a71fcd05fe2f1867d0e32038c02d82830b6609e403693231fd63a540548145062a3d7c0c8824300d214c401582a7136a05fc26983890802142451e438993ae10a2121c95112fe090c4ad41458a621ad415083b12aa2087c537406d85063a547f5807b01520a8402d80e30b6614c438c867d00da2d4c5e29511107622ec3448bbf0e5a16bc5c9406d81520a0c07185b30a6209e438c867d0bc601b437688ef10860ee2036c6b70696205a034c0a901c60c1c18a85b305064b4c13c8531222a247c02d871929462a2407187190cfa178c1328b9f0e222dfa02dc0a901c6016c1d5830680b70a1427580a9054e009421480eb0152038c2d98531005601a402d804f0711016e02d806d02890e26012854b015200ac0718719050607c42a3817f12ae0e245428f2f08a61e1c2ae43899fd6440408e40698442089c0348145009e121a0bcc4a901f5049631480fa815313ac8af82850c163ff438287191d2e066407d40a3a8fe161c375407b83220492015c07b050a02a4071817900f600a401580190b66173c7bd860b04f24454051871905062a2448f853109d6150422b950682f3038c01585b304f244540518719050605e49a08a89123e14c47fe417981461c6403d80e325f22a22051c28500f6028c054c4eb0851028e0bc854b0a9201ec38c828501c616cc33e85e30bf21744051826516922e7c05482370e0e4cec35d8b98814713a405140a9969208dc5cd831b1741028e03d817920e60a0c38c82851fd6038c2758429014602a42a980fa86df4d04192c4e1149d05e603d8283050a13ac2148a391fcd01ee0718719050616cc2e986970bf2182c03d83f902f23fac054811d0506038c34b85d30c1605e405482851d2a00ac2d9807b11f6168438c8feb005200641b7854b0d3e06440ae8f5e82f3038c2d985d300f61c64141802b11f609e42d08671123e05e2121c6bd0b4502a617180a9220101ee07185d3004224342a882790c1616cc2fc8697050a0f9c38c82830bc6090c74a8fe71fd601ec7af81910b1501ee1928fe701260e240d08ef101de03143da87a900f6015c8268ef9209d0e26014801903fa057418a8fde864b184405482e284870c942f38b010c724414a4541798d3e2de2071c4ef0d5617dc142817904ca1c641c48d0d0df61bd430b8597004a090c24d85ed04f217dc14185b30aa226cc071821726b24dd21c4c0250cc5090e355824285870eac157426585061c92121c179050a13bc35180250bee0a0c2d9814f097212fc1c4854b14ee0ec42e4417984ca158c2fb87191676099401282c30d56125421c82790bee0a0c1218179086510e638c85e324ba18ec5aa424384861c642d985e3087112562fb8719156910e653b838909a110ce2778844858709942b1849b0e320b0c48885e30e3210e455742c38bee09942b184bd0b661bd42f680250586126c38c82830cfa178c121849516d250dc31984330b9a0c6c5b14495848610e631d943685871a5421c42658e3217dc1328b9d0bda09e42fb860b0e320a0c2d982c3226249ac0128215042e1d544d982a705421aac1d88a77145e4744219917509d629cc4bc8f4b0a823cbc2b442c38a960b0c2fb84b88587009414185b30eaa1aac1c482bf0761099639486ab092a0424141872b04ca1c642a582c3168a18345aa42c38c2a17dc24a82790586042439582650e32178c120835513d22d5a30ac1090cc5125639582830bda09e437a87190b661aac24a89f512291256355872b04f217dc38c89150587185414185b31366462c10f8c2502f109962f682790bee1bd437d8719050616cc24d926b042e26cc24d926b04322ad424d84a71a1a2e5c13282c30c2e1252395c5f70e321cac55a8739895a03ea395c5f70e32178c55a8b5b0482279a394c5f70e322e72320c6410449134626894368e4b3a543c98fea8e3b0c543024719850a0a0c39547118d7a1c1a386c30d28fd080e4ef82028e0f50043764705a0023fcc2318ff88dff4674691450f8a1e4c7a379cea7203e3ebc7b895591d9e4f32375c91f16f11b6631c865282bf057c7b1428f960213e4147811888af115c8d7880e8d07169c3418e128da701cc7c445f38be650520e3c14d038d1b3e3ae86528d9728ec5064305860a281a292c2810a491b0e8178e9f1ed240d481881f71f511ae606d8b8e8d5b171c648469d895a26e234dcbfd26622fda34bc5b5082a58d21e0c14d0781))) (q (ReplayFast.packedGroup 6 0x186c72186710ea24c4230dc0f305c6186a119c23305b9062607582a9097e0622333d32f06ce029a332d01305ee3d8a331ca3506c2245232ac02b1fe5193e02d82888ad748ec2b5857a8c63134421544a5894a2bea156c0d5055918767b783eb1eb1074e0e981070855185e1208acc82bf2ebc0af437b8d3a26e424f8b0e86db18741b64025804a0dea1e6c025079909960128264828700940a14447804a111a169c02505a50a6e012829a831700940c5429d804a0a720fdc02503f50afe01282be883b009420e44c9804a132230ac02515e11846012877a83a300940e844fd804a13f2305c02512e9181e0128a3e8bf300944c7448b804a122a2f3c0250ded04ee012813a8bab009448f457f804a15fa2e7c0251ef50d4601283508b9b009451145c9804a42ca1b6c02506d916e60128a708b6b00944e945b3804a3e022d8c025124d0836012820c8b5f00944d842dd804a0b722d1c025133d1686012899a8b370094444458b804a25e22c3c02512b9160e01289568af700942d04569920a0ee229ec3110b0d13de1b089da899b0a9c66f43f187e20b1a265c04107d512962578355193d0e561f188f8816323b442384690b520f0c12988c90bca02c2168cd9b0975003e1ca8dbe80173a5c0c281b111da212445f884d112221443dd884710f600fc23485a529f6127407780ed0016003402b800f2096414c38d86e90a7a15ec2e18c9511f20b4409190552a7a13a4266859a85a314a421d88a324a5003e0d88185007e23b442887b122823f7c2d28469093a0144006800f29f6212445f882b108e20441e181231ffa3fd438d86e90a7a177c13985390af6170c19183692c7623e441e883910360f6421d82d0880b407c7d7903b11ee3f6a1f8c05b0b250b3611b93690b3e1184998402d81e600b2058c64701610aae78c864d1e2d09ee0b286c1019a199c19c41eb84a207aa058c621016102a60548b4880f3531ca124039895e2b22015c039200200ac01c900101e616e400e80eb232a0aaa01cc4eb007213b400e8078807300e47fe82cd1d2e09ec7ff94af09da10148108f610d2e06442688ab484f713b42f18078807300e427584ed00f3400c7ff8ffd059a3a5c7b0827b03ee09d47d140399ffa0b3474b8415083e3fd47fc805909da13ac26f8f6120063fec01c81910596197408284f70996221443e87b1102601e425283f0880b3fe47fa8ffd059a3a5c77984df09da3fec7b0810500b606448018a83110a1012015c02b1ff1076604c84690b5a07644f8455f83322b022aec1911ec114c618c8a0f0b610f36044824b0106249a1abc431079a0d5cb1245178b7614c211fc49b2c4628e20f2c24101aa181c1de40f1947203c411f836703ca2ad211fc23f162d12ae3968ce4847f03c40f2c4ad2a0d03c607183530a9603c41b18b1717f6494442087e30f86079466a40f181c603c457b823f162d03c607185490a9603c458c8ac9161a494411b883b117618a439d873f0eba1b9432740f186c6152c25580f120ed12ae256808081e309041a983bd10821f8c3e180e901e2030428b81230955145e304920719a2277465c44ab82ea0d4c54541e5818203a4078c1e501e2048c369423f99aa09042a583bd10821f8c5fd80c1103a262c4ee8cbc81c72a244f1851701aa12ac7c5925110821f0c1a98f8301c608fc07881230aa701cc0d8451794f630ea255c9e30a96269428b84ab1f05145e2a5928b134911565b88b1887130304061417f822a1152015c02b0a92145a015c0eb0b7203cc2a9804d0c620aa40158a1f02fe13ac1c4417f8b0e112c83b402b855216e42a995cd01d6013428b8b29093603cc015817f0642112c48e963e8aa716e407583e48a2f03ac51c450985523f2a26bcac91632167c58944d3804a00a401188f489a30df427681b1050a287a263c16102c61e621e0c37707560f0225ec1bb0425125601f8aa2890f4c8c7368ec088f310f486c4017802e044a23ac5910baa50e222bc03b07b5114652f8e14887323b446b8e82886757ac32a440186f214ca1c4c0f316690dbe2f6870886cb34cc824432593f6349c349430781f604b404042e39c861b3402d935c8307160c29d844f2b9e332411780210052060a16dc62902d10a7e2da85f8851f13b4804428789ee476c445889510a61f4c00083f484cb0a7c78d82ea84871fe4987417f81d6135a0a2c363176904264388fee82032c042568a8481c7278c0608f8a81870b6c263836508f1028e06a847480b713bc02d406da05603ea02dc28300560a1402d8e951ebe00e4051806d083e03ac071828704f23f847d08fef1fc616b41ed884710a601a63b184e11fd1016e051802b00da107c0758069050a038c1438ff31fea400474b803b0b5a016c1ed406d80da028e0348ffc80db028c0718719151201b42a580e30b6617e42e880690e320a1413c828326460d2c4c382b90a920c1c38694050b9202a635c8ba0814701a48af406d81c616cc88a806902121c64015828706dd01a6015806905061c64142849b0bc624442778779018501a62778069005601b42b7800480db00942d980e300d200ac1439115064901a6275802500d2038c036866f0eaa48aa036c0e30056579c2c3856d060e00ac2d984b30bde0402034c56301c616cc298871900560a14143827905060bbc01282a9054e013c03483230692) (q (ReplayFast.packedGroup 6 0x43c177812719da04e4670810b060a059c04f85030de2197413983ca8273049c676810f187a18ec58c84a1107246a48f1825d107a23ac41080d500ee08ec0d98ceb0a8207046738ca308820594a9494db01420cf42d381bd027107061b59322824f0dd4087cc3d0c762c6425088392352478c41e8821263a08ec52b8a5520f24a24b0a85a50b8e17fc08786db000e09ec709410f963230f498e823b0c7641e4b0a85ff094220e48d491e32512171c2d280d510821f0c07b809918ea097441d883d00ea01dc0d98ceb14ae295467687910cf6328ca128ce10ff245942a08ec10f32131c3f68ce70572049c0e084c5021d0dd61bc8fea836749dc58c406386ea59640ba86cd0366533c03180451535120e1b3851d02ce042c2819429014111fe84d847f13563a7a23fd009093a3a7a01cc03917f11186752864d1d4d0fbe24195cf0a8612ea076c8ed10961ff442887bb108e460c23485ab092a4e649cd8d1501da55821e6c62919250e2607d862917850dee2c1834885fb035406894b685db144482442eb815e06c2099d01f026640ea16fc0d301f10a7673f84611d39051627b814513b508de1c495c4845f00bc9468910815b02b4756403f807e3bc2101c2ef127907d6177956a83d33f840e1c0131fce3a540e182851525070e74a82fd1fdd004e74a84ed0025025638b880080a7070c0d48353034610bc215849b09660f9c0fa81e9163618e401b854b0102061411b83bf108221cc23f809500a61eaa0f4c1a9034610ac1f3835313ca070c0d181a9085e12cc2a5808103ea07a40758353094220e44168a5d14b2039c0c28371194a426c61f8b83263a098412f82c880ab015402b934883eb068c0e1854b010206a421784b303d209d40d4835306ee08dc3b783b7107a206c74c8353024623b44248301117e3a3c7518f911d4907a613a81a903460a0c0e180eb030a3a9c7d780572136127480841c38346070c27680eb2055070e16f805e8347152427780af09da054c02f81e901e6152c0d187850ada0a0c6a88e730a82070c4c541a382a608bc2a580af0762068c14e843100be07a407983530496423c24d81f50c260bac73884d704820bb4314820317f90bb61208f0301821a6a14ec4ed03d202bc0a9805f01e640aa117c4ed015e07a40a9805f0346092c0798925101e0bb415741f5a7ca287466d822e83d3054c05781e90246152c1a981730102544441e881b18da33540dd81bd197233442a18cd707de3d020f4c37d015d05ce0408825161902be0a980af0246092c2a581b32392133c0b980810a9207a40fa878504fe31b464d8cd7161a08d4adc8cb900b643f434541f5a7e653246368caf1ce207d20f4c5490a9605cc0408153052a048c0f441f599ae2c3466a88cb19a105ce12580af053a06cc0b981f5097213bc13e935d0e121b1c40f84490b5d0a7627680af02a6008426780e3041b01ecab2852283eb054c05781230a96588c2678021204613b407181f5099a44020fac08103d3335c66a8c6d046e15049338cd0838707d45fd40af82a613b412580af0ac206a414281e9041a13bc9ac829d09720dec0e182a519a902be0d48221079a02bc0e881e90a96054c01082af0a920ec2284c6430ba6176c38544d38bda1b2438541dd8bee18c2094c12903b912de6b4868701aa12da04bc187025a025c19e44b7837606e42ca42c98bfe026401b807d07d21e9c8c187eb05920a4a24cce17221d123e7808f051dbe39fc0fb8eea858f0eb4016c02d0d4603cc48d8721267d00b63518681031203ac163802d040a092c010910714f20dbc1cb85af050a190c3078b5e88b717641278bb105321682211c1750af10ff61d0856a869f006c269415581960552182c367166d0bd6110848e80970dcc02542eb8d960c12174c0f3055d0b4e1b582d284af0ff412b405f83fa017a162c5091fb50a96010902a802b1b0400a427f822a116a09cc2f50271025e01e809684e709bc6be4271895256aa12bc557164908a678f8e9483f70d84534418b8dae062a0bec4af096e1fa2017c237048a185a010c02103f603ac0be80f3055244dc2f1861f183600bc57541fb855207ec0be802101e614c200bc273002e18f20fdc0f3004205f451640218ea238240c485b7055203cc6d1827f0b2603ac9d28de72b9a08a4010864f275e3f7c686820503f61262010c27300421844590422981e606246d18e0904fe390a0bec0f302fa08a417482e52b4e19d4138818926ba095c154827723921c7a12bc5890b22095a138c17d04e203ac68680f305523f7a138c17d04520ba433a85890b2e1644ad382e522ea03cc2e6818901d64d7412593ed0c860a240e88589054a0aa42e0425785520a942114229845209e40c48229004605f40798a6501d6006cb30802325ba095c7024229803603acb30811501e6045c114864f1c0908a6079818915164fa210cc9cb1ed905f607580f3031205f4267861b1c860aa40798d0f1fbd05f613b818901e6186c991866d0cde368c10c82710ed20d3c931817d022e0a2498289f91b3508663378da301e6062430d8215042e08641a78771051208a417582a505520e72138c0f30312186c14480f30cde368c3369323031227e4138811700c2366a138c9f9031215cc25c80f30cda4c8c1a7854b0a8238146e7827111a60834162466f8a920622336c18901e6) (ReplayFast.packedGroup 6 0xab407481df0486065c0b2826b18f202040cf854124a231dc63d88390c721c541fd91590dba0332135c1df0486065c0b28a4104d60ba65f1819f17c1050e121819702ca15245bd8c8d0286067c643826f1901059e36d81df0486065c0b2854901d2059c5bd8be90286544442082d199021f0c164c0c12536309a156cb450523290407d416781d2077c0cb824102ce0a1e16d808084d7077c121819702ca09bc1ae914f17b5059e0cb9251108220dc3f18a4113de27ac41c80e90d7609040b2854102d2468c63d8625017a1c541fd95e10c12033433f81050a72492a050c241077e20f447588870faa14740b392610de20c1428180a100b201dc2f283f30f962702121c19702ca152c5ee8a4118d90816a708204832f065c0b241df8a9605960b280e9251506ee8ea805b21f905960b280e915ea06ec5bb81df06ce0d6c611823b8c7609041de89a713d220e42d28007066106ee639816506a603a4611863b15ea09040dd825d23c646a411ac839077906ee04782890bc627a20d9c717037606cc1978329042655ca0d9c71704d606cc41a832726b50596611823b15ea128441f88cd107220b48d488410f86090411a80e913fa27fc31d80d5113a4c7449b91e3253600dc14580990bfe16942e38057016e0ba414382c905220cf40b284c704850a468f18057013200dc25b428795ea0f3406083af17c908ee57a84a1107e2334074937f184508d611a80e9184618ec57a82412512178c250883923520c7c8f1423580d231ca0efcaf50476077c3e0883f0779077e57a80e9113a308a0edc0691d2906ce11a85ca81d303a46c981978a922be4576854b158e15041668af281d303a46c941438a92453c2b240e98a96129c2568549190241dc63b8081033e494463c88410fc6050c2a080e90a5631ea0a1d077095a065c57b85491902152c04084a718ee067c63c9251107a23ac35d8839048206cc99881428367193432483f6832f152c25384ad0936588c83a80fb18ee02040cf925118f221040b387e301d2136c0a1c54118f504e631489a6826f1fec3e38a0c826b332429d81e28267410475381331e05046667789e5163904360ef8fae81bf3a447ce8fc303be3ee2062c2ad11b5010608c8b0116f20eb400883ab168e4c64542403d8fca09aa008cb8d2bb1003603480eb001a04dc01e800d0936109c1f380eb04461c240348139002201043268f7080830044454804101171934824404180820f6c42688911172525c34786590cb61d6432589190326043407f85070a4d004681f900f208a3dbc5368463032603642b19320801b00f411180eb115201a4008903f201e3dbc8239031018a238448c95f70836211c00680fd0afa195c80e885307e60fd423784f505a1004601e80eb0e1201a40088665081a0bb40458469054e1162045c069010b0bbc24c4011807a088c07588a900d2004420d90091ed240cc8179163206a010490b95f70c8e064ca1787330cb21fdc06c834d24a5004601e82230e122bdc1908069054e00441ff8f631eda09dc30e4011807a088c3848af706420a9c07588a900d2004482190131e0a064c04287f6802300f4111870915ee0c8415383ff01d622a4034808b1e063bd477f8ef711c2246490b83eb2bee211c008800d0e6619648c18853115a0a8406f94b71dd9022e01e82230e122bdc19082a707fe01a4045819318424032045c03d04461c2457b8321054e0ffc07588a9010a1fdc09a90110f9a1f443db88e30d1a18a4150939b1f71021618e8e050e4e0c840eb91f3011602141c68a63004a0a841d681b3016a092c0a1403d844603ac454870900d2108420b8335007a3da44df90172062458c0c994231df6023c46187d10a2900f603480eb007a04de176864d018b3dbc17b9046807b0cd411180eb11521c240348af706420a1c8228f6f208e064c990856305424e7c2948fc31e0215d44458895111e22342ff8099007a460c3e987bb0ffa237c3158291026e04d40cb80c50d1e1ccc31d80d501fe076c1cc4287882e01a4075864d203e3dc42e28193050e137c81d4335884203ac17ed041207e193481742df850a3fb2034c07303d20b7c7af80411fd603ac7f785ad07b6211c4248853117e09dc1428fa11fda171c32691dd1fce101c20d80691fc502563fe85ad008217fc3c587a12786193431581db05fa025216fc07303d20b7c2d68feb01d60cd420d84251fc63fb42e2820d07aa2014423840710a613a47f4876304ee3e82106c3d304190cd6075828508890b7e0758fee857f12d44c2811728e656ca053c4a306c2029a13dc57b041f112425d94128393040c48c41b394c60e3427985b112820d3c49680b482733964808401f868e243c23d400f801e007a093c4fb23c6554a087c36701f5034e15f95de813f06cc675809f1742034c093810f1632079461e41278936588c07840d3a0f22c6425088410f86043c0d98ceb013e2e842a58bfd0346335c2a98fd080ab015416f400381823f440e480d101a6000c1f4410f987a2c641a984a110821f0c0d98ceb0a962ff466b903d0669027e04f8185036633ac5288f5306c21b34ab68c74813f027c0d98ceb0a82339c58c84a1107221043e1823b187a0354093818d067a06f40874127963241e444e410f8a962ff204fc09f163241e4107409f987a2c6403a8a5714aa128441e888711d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c06786c70a9608f45628adb26f62a641948ad7228a32b4570422d80962b54200809706aa079c0168ae7045a152c562422d84ce2b6a0f9cbeb012d079e0f9927703ce07cc1168ae715b60e942548ac5233a489c1a9867d0cf107ce0f381f318922b6c622854b0a82310cb1d88410fc602042fb83fb0c1219f45f58559060e025a0f9c1e70db607cc3c2854b00960b6c5738ac515aa0ca4197c54115c10ca6314871524b2328456e835b29c2033a16dc241095a290416d4327908212b44ef4321895a090416dc2db17b107ce62e8ae313b227543148a41048212b4219960b17aa1d7431a863707561c04341809683cf17dc2a486a311322fac2ac854d06a6025c48883b7108246640f98b6515c631140f38bd483e707cc138d30915b508b6116927715cd08b693b8245045a1c5c1388ada8397072c190422d864e08b42a58bc8864f2b5c93b8c32864306ac62f4149a4ee0522098c1310752311a18fc321233904c62a68321129e2d0c0988343233904c6190894f075a57bc2a286b1063e494c8ce87dd06a64fac0988b58864312bc0a4431f98b2147c5b142c7858e072c1bb94dc858f1ac40e5c1ab029212bc4a78b69013e563404b83632339052657281cb012e0d8c0a48ada83972b948f8851f15b2563406741aba4ee091456d9277261222bc42181ab24a22b120d5d27715ca072c04b9309115e210c45288bb0c520eac9b98ad7058e591c0678247029a0f044aa81ab032e032c1d142c786a60efa0e5d309115e210c0e54291a5e6025a11fcbd1033e2f3a112cc41033e30fa0f0c291168506fe332846908b1053e11f8025804a016c9f98021012e126c0c2801d054e06fc0d8851b099e28e2012c5f50936007421485d31dba06c40c280250ac6483c84784cf154a1dac23782252aca008404b814f263e12b41b18caa829f126c74a910109623bc2012c2a709360074214853707f2009401082790b66143c7f58e9522023bc4077854e804b126c0d88edd0a6e007432084490049007600e8283029e07362768e16829f00740e682a70506107c14285e303c20eac27682c7029e3bec067831d018203ea18ed4a316210b1e141828509da0b1c3bc8738858f1de4067421996a62f1406d8b9283c300742fb8279039a0a9c02d8283082a107c14283d3012e0bb4276809703c208643f380cf01de3bc45bc84a706463bac5ba8ef6839b0a0c02d81cc853f443c11b85e91df507362768142803b016c14181cd09da050c0b290fd14f2007404f8781058e0e9c52186f8803b13b414281b1063a0a7c3f380cf04820ef441e882102ca0ae40e683d30e620c6404b831f1676007218fc3f105c62e645bf8d0d25e90c660b282b90632050a14fc4ed02ca0ae40a18285036207340f08097058e4fd41d0829e863b07342768285050606c40a181651fd60ae43bc8299058e0c669fa83a101510c5e314809e839b13b414282830362050c0b282b9039a4fd41d083ad053f1de405441cd850a0a0c276814302ca4fcc14f81cd074e0c5a10cc2191fd50c5e04b81e10362027c6878feb1ebe06445cf86851fe1007600e82ec839b17440e6847485e712fc2e742f1805a1e0435283a70df10a662fb8283012e34341718911077a0d84067816b173909ae0d884e32cb2061436d81a3094a12fc817902d202e24bc7d44229850a016c0a191c91dba08e408a82792cb2110c21189590da21c8c14c84fd1b6603c47fc418183020bc2086d011021a41120bbc2af0ace05dc79641bf84d608a423281be845301bc11481bf04d6370c17942f7ac22025a0a9c153012d0bc6592849f165d0bb61478d3085d303bc230414189d62402012c14104fa0094b0042d18742025a07fc3ab012d039e073833d030e03fc2cc42c9875a025a04ec311061e0c0c8238f6f013a3f62156c107082105860b08492820b04141f4428786ee025a01cc03912bd09ae7908fe084871aac04b4239863244dc04b415982b2025a115c09708e24fa4102944d021108161768fee83bf16e404b4197862e08ac04b417b960e0b720b2c31d05e2025a056c48d0159050e22581258642025a085c30f1521035e5e285491781033e0678aad01ae0e4c07d8abf2612188c45740d78a922b0c07d80d7157a033c1668aac81d32cec94540d781ae15040bc8abe81af15145618aaf019e2ab4092926c819f033c2a68ac2819f03ec314854b157e033c06b84a91211035e55f891104e1033e55f89112611025e04b963b032d025e0a181df032e081457b80970102082c11c409790821f0c1358143040a31bc57b883f119a21cc41e88871072065c074818503be090c1208a4113d627bc0858c770ede035c013933929161b64039807700ea189431080b907ce17142f18097090610b42158c79198e0f840bd815d019d042e0b28243040a050c0c2819710821f0c1358a4118de2bdc41e88eb1072008407484b3033e31e47c9810b0d761bc421d911e84d705942a481df032e03a45f482c9190108e60a18c6f15ee065c0ef824302ca028417442059082065c07481df02ca152410282d117d108160cb80e903be090414381650f0a1b6c41d88bb108220dc41c819701d229044f589ef040a31ec38a83fb260e578448182390cba525c8ac853911b908162a081648287050c57b81df032e0ab4121816502cf1e14102414382ce1b6c0ef81970286) (ReplayFast.packedGroup 6 0x26f48158b2313ca33d204ec31104160c441818353013a07840de81cf1eda410c058900c830306e473f4119812e0a9c89683a105420eb41888303050e000c1b5837904ea528c1a982070a4a1b0c1f381cb010203ec1de884102320ba45914119860a04640cf9335163a32fc06a84bc82330c140c0811907c2548c2a08a330b3e273c21884c10916144c3b8877706d9081e20984b303a2079c10889a3023e3aa47498e8f0cbe081a108c8a91f5640fc820897d20363f5c8218fc104a20f1432f85ff1c25047e45489a3032206f40e78f5d1ee63d9412985ff0cbe0f1408f41e783ce082e7528ea30dc63aa20f3c8a903c23eac81f90411eda406c7eb90431f820f1432f81030bfe026429041e1934606441da41d1819e03ec060826f1699073e7e08fc71eb634cc7d9409da08a027480741cb839639fc2338ea6839706e42339045037b410416283651ee106e676f8f051dde3c046998efe835706d4a96864d2a6506a619b8316834b201c49b40178aee005a0cace150856038a0c3c4130bb905b604883dc8227068c25f411182260a0c0ae860502221dc43b3821082d312cc2b6894882cf0ec412381ce80370e9c17282e700360e7a019c0330bae4eca0b0c1610239058e2ae8e9682c30c940b6879c8293152458094a3002205b4542413988f602f2093c63b024d04c67ca8f75284a3a2a094c30d022a17cc1b78a790f0a07b41fe869881a30344542410f8e1205ec2748867120100160028645021d00163c38571000a0ab2087c3411476093c1d88547115504062b48629060d03a60748b9c81f30d142cd40ab875a0c62031cf43095e0792030c285034a06a403080211132475403187090ff603e405581a50352161a07cc14d0e3a07441d840ab881602aa073c10f03ca2c8a070c139013d0346a5184f900222d1c29f819a817f040405ec1e5160102ee8d484fa8173035431d80b901f21ef43df91a9105a0f6419e88bb056e058c05d40b981aa18ec03a80b9101a20cc47e845f056e02ee481835e81731f8c10981872409028614591c50005026e74a80ef055501de25d842c80ab126c2168e4507f214da025c409012d000e03b8003009604a402a82c72b1a30e202ac07700aa012c0988b6480ef015403b809b0a962d0a04dc05500ee033c0eb81e080ef000cac6854b1796000cac68ad9000656345208c3680ab015403b85491892015403b854915ce012c62f8c3d095a082c62784b3033e315428e902e80ef01540258185026205a403b854d17a901de025818502622b8c62284ad025256ec4ef884080ab012c0c2813100aa311402581850262015457181292b7620fc466883b117620f461c800306ce08f417784ad1482082c3148bd5189602847df8651075631443ae961f185a0654371873480ab08f402a80770172494452081bd0b3e4da441e8841107220941e3809b017a1f543e180bb06ce30dc4e280e724c219a411240bb8096311a05cc04b0172152c5eb40b980aa152c1b3800305de2f2c040820b014208fa03bc0770a82152c5e9407780aa29040dc4055865e152c56282cd15b5000e025800318de025c1e8883d11d602e402a854900ee2b145eb8bd90d7e2f2c5e8819f179e082c04040778a9601560258003030a04c40948ae301722f5463783d110821f0c41e8821047a31142568077017e02ec0688c2d00aa0382068c04b000606140988c4515c631bc1378149189501de0258003030a04c45718c6f04de312c25680b917aa0f4442087c3107a03d44e4807700ea034407081498096000c0c28131025230e405c8bd518de0f4441e88eb012e587c62886bf035503860258003030a04c44ec812911d620846378097185a153435e891307063174134839a8173012c0018c6f07a221043e187e3030a04c411e8097025a02e45718c45095a030491489c88173012c05c814915c902e62a48003012e012c63783d1108221cc3e1823d0e6e038457389e118aa30f40cf8c4f094e4ce4139948b22da4af405c80bd02c103860018097051a29840dc400381c2000c0b38549158a0c84040416781c2000c2a4809702ce072c624854915ce0d8c19383b883970384001809702ce0d8c1dc883b11760a34342868903731504621416780962b945eb81499482311a013d63b107e233442088730f86090425380272672522c8b6843f0db1000e02580030253052462d4003812e012c1b1831f012e03841b1802f15c627644ea8bd5188a128442087c3095a000c0dc84a110821f0c3f184ad018204a400140e18096059c2a580e1035715340b4c1cb18b903860a682470a96012c39881ab1872023c070872f1909059e02581310a962d92098c1310395012e0b3804b24ee2b620b3c167009630da0b3c16700962b620b3c1670c520904256816882cf012c04f85491871012e0f3802d009608b40b38c5d1892152c16d4167848a08b42fb8409012e012c12081e7005a0ef4420883b0fc622ec13381670a960b6c0f08081122e310a133cc451386315a122c5470096079c01682db045a1504622422da4ee012a095c505259a04aa025c04b15c609142fb826704e201740678409045909c60f3802d15ce012c5718ac5244e2b6a133c04b15c609142fb867d0ab22fac067822d812e4ccc420919904e1012e0f3802d15ce17dc3c2804b15aa100404b822d0cfa19e4b2b85590e06)) (q (ReplayFast.packedGroup 6 0x4149bc81f7040e1b0a032cfad16ea4072011cfff0046195202fd09b225a3a1c7ac8f711ede3b7c7b1809111d9014e177894b269e06d46ff805311da1cc442383b123065102029c07f12950016002800905de017c029800504ea13bc0a5405380a61524017800502460d4c03286ef0936151425d8a112056020423583b6818f04347534053800a048c004835300a60ae417c881b107a0ee2029c00500120bbc029847700060ec4150812306a61cb402686ef0d5202b621583e7093612cc227902b0102544442087e310e64a043048cf0809b0134278811080a7002417783b1000a069c1b88053022a45148ba838f0bd616440f191d309da10ac24482ac80a7002417783b105421cb403286a90342426c377800504ea002417784b3026a40ac0298e7f1e023bac0b68ef480cb13b4002c00500ca009e84d82750012057c1778fff1fe6008e74b8fa301220f6a002c2a7004e1d540138065009e10ac377827500120bbc15083b1018e02b41c78391004606741b985b50a7a16140028076815b031c00482ef0762009c150867d00ca1bbc13a83531ce2039437e86a90ade12cc0c1902b01590396177837f0a7a161476086a90ade12cc22681d3205606dc07d843d0101031e00482ef0542009c33e80650dde0d4c89788bd24ca161427080c7057238ac17d823101bf206c96340c7a39a013c21581210b6a0d6412584ba804719c41bf95a71d5e22dc0118f14815b03ec04083b9103207ea013c275047a009c398806502be0024150855b00ff4d3c0da8dff08d23e6a013c275047a01942de909b0dde002417782a107620e0403f819f004e09340568373150102b6215838f020e0e441c0823d02be0bbc1bf878706460cfc1708a3b0a32122405680e50af60bd415280930bf613d406f91d910061ffc3dc884f11264594063893f026240340968a1b0a4d009e17783b108560d4c2b6856f0966130c013837f03a20c8c19f80ad054a0c1c74381e11ed9067e11e838100fe0bbc8978a8080ff4d3c0da878b1bfd0196275806480ef0d4410f820a80cb00ac03f827500120a9c1508065049a08f403b818183021b0a03bc23d11520bbc24d841300ee079c11286db06e61f1c8ba82f10c4e12145548657033e07440c890411f563f0481b897d0bfe09441e48e12832306447548e8f1d0e3a6c4bb8ea0832306447b582bd1ec908f62478efe844b104c0f3807708de22a4177837f0e9e0c8c663823d0e620e9c3a38907139a0fbc11281d102d2410477f9169204d089689681c50209079e89693791296079c112423d87621aa451d82e107be162a032c0650d861d6424781818232047e0c086c280cb0bbc209856d096615bc11e86db06e61f1c08f80652a6e252208fd379023e089211ec4b30ada104c177854907620d4c1bf80270646331c0e8822d1476137c2a095cf02d241047b68c89060d05a645481e102d23a9a116d12d26f2252c0f3c1e7023d07860c881e1000e3d620e8c9a3207d009e01381d10ee501fe275807e8417561c1d8407f917a44bc13a80090056061417782a7054244b41129175020a01fc0fb81c50d8507de1058758838b0bbc20984bb0f6611bc0458ea71d4605a67548e9b12563a82045d60300fa1e9c42994271f7a406c7d381f71ec901fe0c282ef22ea04149328563049605a43618759011601fc2948ea71d523a3c7488ea1038a222a03fc48f011603bc2948aff00fd04168968ea51ede3eb47e18f012072094402b809907920412112d12d11520bbca9681b526f2252c6ff822d07020ec42a48207044908b604c9379146e54b48df82930d86200c3ff841310b61ebc45f83b32a0507ae0f59026844b1934361420b81164c82103c4130976540c23786a0839f39547ff41bd9e063a9c7d7903303de4042004c281012e0024189830f1ffe195474b8a4d200600ec610408b8dc6022a0a5c10300563ffc32a8fa3149a06843564009812e00241d580b10295058e51c84bf0459052e04b80090296000c1bc8353019e058c05b80fb095a089412080ce82c70b0c145814b0a96280c0b18b3b2339058e161828b0296152c50180552339040e32a900108d23bca004c28700060024153823e80130a1c1a9800902c60aba004c009050e025c1bc827506060c44150823d0206081a0c0c1cf08c1040e0c088a9225a12e423781bd1f5641047518f6d1f823f5c821825100ae02642ff81030cbe125c30190270902406a0dec1bd1d4e082c12241bd934606f40f082458352335211ec181019e03ec0608b48801300241438003047a08fea5180b1019e03ec25680b706a6089211ec00906a60a1c4508163851602c40b18002845b2a7474f4225819e0354b1c4207839e3a9c752864d1d3d073e17e81b9934606447b8864d1ed1058e98e80ce8163058c7fe4009850e000c04b827505420a9c0588008813b3eac356900c804f033c5a98bc5004e2ed2004c31106f244b4181818100aa1b0c4548353033e12ec04e846f0372084408f89a31d4e3a1c7548e931d223a3c74d85ff0012197c12a85c704be0ac20dcc4bb08260fe424086ff2056353494e8d04823f047c108405580aa1d6204ec3110606126c0cf81e7082602720cfc0cf01f603049458b5082330ba406740b1812e0c0c18882a703020a84143836b06f20d4c08c86ef085612cc1f381d1013a13cc2b685410ce6) (q (ReplayFast.packedGroup 6 0xf4c00b8005036213c41478223264100e600b8007000a3ba4144825d0006009c27884e71152088c011836100533a547f68feb1fc60af47f440278f0e0bbc3bc80cf01aa008c11185bb0a2e1ad4084863f071218cc1964023819e035476d8bc080373a547f68feb1de23fc442a8fe2802f001400382a70512000c2b182ef002e10bc21581471c2a296ca5f8a7510ce0e9400d812308ee057496c81570159006e3bc80fb09c2006a00bc007054e001400b850d099e13ac27687791a62081408c8ab2802f13b4002800705de0a9c1508289002e158c3bc80fb09d6006e11182050c52035a00bc4b31c2e141476e928d049617e48a78017016a0ec4035924c800f025c0028533012e001c18a80050ef2385c1858289054e006c217842b126224e4036401b89d6001a00cc779019e3a547f58ef11ebe3fa407782cb1fce061c7f1401581aa06ca004ce951fc620bc7f04007812e0eac0028223012e0e8415382a1000e0c24a91815b001204bc8b783cf053613b4480400985123854276842a800f385c3bc816505720862002c281002a001c0ff8019000a00240b180e88033152c0034009800e07e41be8007075e0014003800905de09d42a58247029a4d94153801909d600d41dd40198a96053400d4007800e005600482ef004d001e00a8007054e00640028353004600a419584ed147200d454340298032001c00a80230db60a9c00482ef0246528c002835304ea00e401a81a10052037c17c8301057219f43b382ef076218b40db821f01d2138c840847880730e2c026402380120bbc49e84ef00120bbc2a482a107621e141b9813704ea1b6c09180050ece103c316821109c606dc202831702e5005600482ef00320dfc1918275054e001400a87310a920a841d3890b26823a8c81f90411dfe3f0401c8fab284a169401b80790fea03044b04015800a0024177801906fe0c8c13a8007054e048c1a983b105420e0401184ef0029008e04f868507722fec5cf883d1082206c3f182f9122e0ae42554015a08e3aa48248fb11e0a3f1ca1285ff22ae4762003c023000a005400382750d46006a003c0230db6001400c800906a6027c13a8945107a20e440d803b1d0e3dc47b78f5906020be42d28007066610ea01dc2ef09aa05ac067812d1591005601180050032002417783530a920a9c150809f225a09d41b9801500be00ec33e810080770bbc279917500a50056002800905de152400c802307620a84001837304ea0a9c1a984eb077220fc466883d104220e431d8549013e1e1436d8703115200ec11e96570d6e06040b780cd0676126c00a83390d9e1c4c38a825104c2384c15c872d1495008e004801904ea0014011835305de0dfc02a83a705de242c9a08f6d0eb24a7426a405585de0d4c453809f128a05ac41e8bf9173a33a440d868503f5008e00482ef00320dfc1918275000a152415382a100aa017c01180c680ab000c2a482ef06fe0c8c1a9803b0b7601da01dc3b9107e233431d8549013e08f445481810936194c01d8ea31f56410c3428006807718ec1dc883f119a126c329883d103600ec7438f5906021b8c003403b8a92126c8448023862e0c1a00dc4bf14721b0a00cc01b003213b484d800905de09d432a8e970076008a013c02b0caa3a5c84d803b00a9006e00c801b004d015613a8022803700ac00cc00504ea0064153801b00aa00d40c28113147211fa02ac4ed0031006e00c8005034500660048353003619f400c802f00aa0ae406f82fa80ab006c33e91cd000a002417783530eaa027c302870f0e7900d625f8e268033006c00c9265239a0dc41be8275000a002417783530a92063c12582a707620a842c281ad1c56017c8e8872d11e605c401a84dd062e04ca00dc01902be0dc400482ef09e645d415382a100a500661b8837d04ea001400482ef06a6015415c8517054e006425f86c300360ee441e881b05f6027c342862e80330dc41779175239a0df42a4818f049615047e985910b2e162447983e50032114c02e8317026614d202ec09f161a334454783fa80ab13ac8e6837d000a00241a981b5035606a425f803585de152404f86050e1e2a3c39e400585020012014c09d207d001600482ef000a00a40fe8275006a015484d815f004501561538028806b00a4153802a805300d4014827500120bbc84d81a1004500d600281ff00120bbc13a802900be0154217849b006a001425d8a11205603ec058902b12220d4c1db8839105a15342a3919d1a0e340418d87d9074a330a02ac54b000900a6015802903fe0012014c4eb006a09d411e88a9000a002417783a5054215342a5891100aa1b6c1b9805d22ea0b9417380fd0052045c2a386570b2e07c4229953708de0194040807f08261b0c08f817904ae0e249988bbc80ff064403f40819f5641040f58ea280ff44b407d808b0a6a0a74099406583a2041202eca372a5a4de402e81b92a66072c07d4055874a44b4177837f00aa0c8c48586c30efa104c237806500ba241c0e281691f562dd480d405d882644b49bc822d040d00d6002814d048e080409e800905de001413a8247029a15341008035038e26d415085c900fe01742c2814080ff153417781c7029a499412381ad02ea1cbc0b382a103ae08f40da8dff0f424d3c26f82ef048e05340d684d1225a071c0ba92650a96061439782a102ce) (ReplayFast.packedGroup 6 0x160c06a80930186244479f816102f9030e12484b309b1024e13680870511010e01980770192006c00180eb000a002c2a68007004601cc13b8d8100ea010a03bc49b0036000c075800b000e0abc1458097122201dcae386611e7d01de04b80eb000e0abc019801b00060014005854d03ae008c039841b084209dc02192f9213601dc03a8db11b0240ac049811d1dfe27c480640978a9600ce07580330016001404b80d700d2571c08880c322c5035e04b80eb0066002ca5180050512000c12e84452b8e035427d880d0f86044405b80f7018712b403f409781d600cc00594a3000e001424d809700e601a4ae380c3000603548a3863b0f7a46a415a828b055e02dcae38da100fe3cfc98c854901ad025e24d80eb0066002ca5180050512000c12e801b2b8e035427d880d0f8603dc082807e803703ac00d40338066025a011c023012d009e1778026802f0bbc00b41218252025a055c0ab012d01861778060804b0bbc012411f85de053a010c2ef004104661778298801f003c04b411785de08a2089c2ef02ed0446177829e81a7034c04b410f8382025a086c2ef057d042e177822a8213042c04b41078be6025a082c2ef046d040e1fe809682030bbc22d40fd890e025a07cc155012d03d6177826481df0bbc28740e985de0962072c2ef08e1037e177842281bb160404b40d785de1552068c2ef04fd030e17780c2819b132404b40c78566025a060d535012d02fe09f8096817b0bbc30240bb85de2e2205ac2ef08ed02c67858096815b0bbc68740a79906025a051d39f012d027617789f2812354c404b408b9a76025a040c2ef0cc501fe177910e80f31abc04b40318062025a03bd405012d01d6487809680db0bbc98f406b872e025a033d519012d019616b809680c70b5404b405f8616025a02ec309012d0156187809680a70c3404b4045862a025a021c49b1602004402180b701ea2a143e188d90411010e580849b11420a2c12080448067001c01981cf200100ce0118277000a01a4001800b000e126c01980430fb6039c026c65514024002021c42100d2010c4504045843a2c02021c49b0006010ca028db12056039a019c023000a000c0058007032e00cc79c808d2cde0ae4210849b00d2010c16980e72a96086ca7881930dd20862021c49b160218345a34033832e108445082d91b6240ac24d806901ce000a011c00500460a8c0018007005610bc24d8fff1d2e19540818ef30a022862011c01b000a0a2400580071142008c21781950066019c06580c901f2065a019c49b016e0014144825d000600cc01cce9703323ff2019d4a3019e035407b80bb0f79008e00380052c0d002e0118007000a010c0c2909b011e385c21780030936002c05b87db1d2e19548008ff708ba028ca7d400b811e3ffc32a900100163bca011c0050399006e00280071fbd003682082c5202207247b84007800a006c38484ef000a001c034800d0036000c046808f04ee1c2415082a700e6100c50f80230066462c1eb93230bce19c401c84271c4e163c04787090db601a42f882dd027616fc05390311922402201cc7092646427420d878d041e08ca019c663086a2e22011c54b000e001400d870900d20034297866b0d92390c15382a1143e023c0dd8899076232ec0bd847d0a823754713401b801a0a9c003800500d2023c5bc8003004e152400d81ff04ee24cc00b401b80d2023c013801b0045009e03195c4804701a4047854b053e01a404794a32b8a126c25980e7028a0d5c815401787620e1c1a587710c09003615082a7000e00140348073002e0034022827706120c545f5800309da16f401181390382042c1bd857f0baa1b541074023862a16f400183090586528c1d083ad01a20704085837b0afe0d242ea87690862085c22485730936008a006c0050a66009c0038005001a0c2c00b82a1054e01a42758277011a000c09c81c106f615fc1a5866b0daa1acc13d4027800a14cc0038005001a0c2c00b82a1054e0b0c034801b04ee000c01380bf069241c41a54027a94601a4039849b083612cc07380bd25f240ac2188023877a21043e18873228e4a940678b270b1a2cb200dc4eb0019005e0478007800e001415082a7075a152444c80230512097400180172b8a0aec7a140178e623a547f78fb51de211142ff80372c1e3f84209801b09e2139c111801680371de43aa801a8047001400383ad074e0a8415381b11dba47241448ee9085e10ac9068451090202d413e4007800e0a84002802308560a2490685df1c2a043c01380050046000c217849b0ef214040674027800a001c1508023051210ac70a85df241a043c0d84023800a287c00340179fda3fbc22285a5082600a2003c01705420a9c00382ef000a009c217849b000600cc01c84ef05120974117822300460d8411181a121363a547f68fef1f6a3fac778807b1fc23fc404c85ff031a0f0c21c80dd19fe3244399863b108e01d406a85c31ad210da01cc28904ba1de4067802301aa00e47a184ff09f61ba40d24039844619f474a8fed1fde3ed47f58ef100f63f8437085ff0f16180432383e28067001400382a70542009c144842b1c2a005c3c382ef03623b7494691c9076205d45238605033a05fc0a88032804f005c00382ef000a0f4c01c8413009a1114ae28f43051212bc001825d051e009a026c0390826)))) (q (q (ReplayFast.packedGroup 6 0x2400380e5054e09dc14293e90312001436d8403001e0e942a6810b062e0044685918b17ce1c22008c27700e607a416f86ad1f41003e004800701ca0a9c4888005001e342c7af803b076d003e0c486cd294e540400940098012003c0028007002200942a487850496152c17183f109a614240dd88bd2392034431e80bd04d63f7a012c011000e000c31d8009001e00840c28005117a048c012802d013e3a5c8008655062e1894a7d849d1f1a478c02880591f4620247fa82791556385440d85df1daa1c24285867d132500be33e82ff103620f41de40118012003c0028277050a02240089659005e092c2a581af03761c2453180e9002d00be008828504ee001400b8025800e003c01082a700121344009c03512510046004800f000e0182004c0070022002413b8285000a004c05780168027002404480830022152c125854900e6001c0078021000a0a9c150897b0702182c0578a6312b2038c7f781e91de21e2c7da4011800e002414280050006007c0088007000618ec004828500e6003c0108005054e0a8400d82230cfa0d8c7f78fed1fd607a47da8ab10dc2004c7f785ff000e0ffc01a8ef1072a1e2a008c009000e000c142800500490026003800505d60024003805b27e6001400780110922045c7ef4011802205340038009005e000c2f1800f000a047c4f44009801e00440038021030a00140198549099e0022019c007000600140088025803613bc111400f82a6003a00fcfff1fbe3ff4374801a801313b4004401b8c5e079458b400f802209dc002800f024a016c00bc0431fbd002684d82891c2a038c00483171fdd004600281b0801f0014007824303620a140f9400981c60022007c007000a0a8415380ff0592003c15482d103620a1413b801100be13ac8ff8073030a005a008c1b10112061400381651152088c00883ff0b7a006c0338032803705949d380e31fd23d7c9ce8ff0802306c40448073030a070c071832300ea022c3eb83690eee20a417984bf22aa4dd47d49559202d003e002824b054e0aa40c28007036202fc03c8073001e004402f801781c63d7c7e481e900f61862008c1650e4e0242007c007274216242dd8090800b03cc1418004800f003c1428006801f004400d8017001e001c075805b003e08e413c8115004a0a8c08981f4804b004400d8007001e17dc075801d002e016c00f8fdf171608e408a85f50bde0abc07a80b3205601fa00fc00700b6005c0078142802300440078017003603ac7ef801f02b21f6c02680248023003c00380170036016c075801d1fbe004415780c11b6240ac012c03901f5004602082a3003e012400780070bee005c00d805b004a03ac7ef80030c7608e409185e302b2528c5a38011019a182c0a4821f0442167403886671ff1004658082b903364974ab08d570a920042020c00f000e17dc00b801b00b603ac00e8fdf0bea17bc11c82af0236029c8158a84804b09e4003401f800e016c00b800f0249006e0078017000e006c8e481b1030a0074075805b00de08e408a85f504f2007c01280df259a16ca012c00f0472001c2fb84910bc201b433b839d052e02842c38611101a08c407792b11969007e0ed8fe11f4208347c64017800e016c00f8123000e003c2fb801d0bc603ac15082a7008209e40018025009e571c00b854912223cfc25789e8802f007c0ff8007001e17dc5c58279016a080c00b815704b5013e0d0806f03b63fbc7f08ff100f63bc47da84391f420f0c129878b01da02644288057058100960758007001e0a9c020801f0bee009400182a1003a01bc13c8185009e3b742fa85f702a2015426781750b66181c2a880a504fa01440388e27037a0bb4817855f1d3d0156280806c808303ac003801d001e17dc00f82a1054e03fc00d800304f217d4a51805d0bc60154020812f0baa042420e876903be0d2410b916f014a15cc24d80e717ea01a40cc826280d3033c441831c80ab068403781db1fde3f847f8807b1de23ed47e4804f08723e841e1865f03de1a443d0878b092a17fc1c2884700ae35a405c404f83b63f8403d8f8d1f41007e003805b009e001c00785f7003a178c075820505420a9c00f81bf0109013e003805b0036003c0b280070bea0b2407f85f7003a178c07580a301ba09e4027801f00820194019c10f00c6181c6cd9092803f076c7af8fef1fc23ed40ec8ef080370bdc007c283000d002e02a80450e11001e00580eb000a0a5400f80eb000a01a4005801b04ee02340438003213a1c240dd8073000e003c0cb8a1f0065010e7fe8f611ffe19542658fa2806719c42f88033096a043410f8217044e0e7404e40338ce202046b08101086a1e1405d401f801603ac0028295003d008e7f68fef0b4a00a200fc0eb000e001414480030016003c36d8779019e3a5c7ff9001005619342158e15064608ea00dc0eb000a0a44005400f8016003c07580050e12001c04781dd0c9e38548c9844728e21a9c095400f81d6001470b400b808600cc00d80eb0016001c00795c70a963cfc2578ff8801f010c019801b01d6002c0028023010e09dc04b800f22c6007c30a400f812e00cc00d80eb004609dc04680870086000c0058007000a0bf42d1854d055e24440b0800f0bfa4c8c23d8a96808700cc00d800301d60014005854d000e01dc05b80cb0192010c5c595c70316) (q (ReplayFast.packedGroup 5 0x1adc8c681b7042a260c0ea926b0c3e126c20c8651018a1152006c001001a00147ef400d800a00040a1805b032e0ae400585490012001c12180e30062018c021827704da003c30a80f908d90006003800b0a92027c001863b0012001415382a105520b4407f94a30002048c022805d00de00347f08feb007e3bc47da807b1fde3fc47e480990e66197c4f8878b2342481436f803c801b017402294a30c76152400680e3025e4c14008822304f204241a48769042e15cc24d80e101cd004600a8b16801b0114a518549013e0b8c9ae84730d6e0f6411a400185520a84153800507fe00347f08feb1ebe3ed403d8fef211a16b442887d300221de474a8001093900467f7908d10a21eec423918310963bc4039801105be1b8c04a400d8026001c0018009000a00343bc8ab5002b03c4280400d8026001c07182a90016152400482852136005402f800d062e541a00ac00504ee4c8c004800727d2002c0b280651b35004e15383ff01fe0b4415480070016152404f85630006002400286db05c6004c7f08feb00f6036400887788027528c31d8473004a1de455a8b49002a2dfa007ca0b0151002e0048005000e06240058013015a003c00e84bf0889003e002800b0012001c00980ad001e3a540c48fef1222000c7f083c30b5a2eec22b884710a21ec47f583bf108220e48d4812700ae01f49ee818d01aa4c7458282128027003c00280070012000c00b800b000e003c0018009000a009c00d8013003a1de402282228027001c15381890025002e007800300120014003800b002d007e00e8290802f3f7c01c80268017003c00489110312000c0028007054e0a8400f800b1a16009c74a8ef11f6a1de401b8099002e178c00e805b00de3f8436289e8802f1b6c14487091c2a13c400b400b854e003c00481890006001400380270ef2002c00e8012803f0a9c0078009122206240018005003e008c2f1801d00b609e408c806f1d2a3f847788fa103de27a2011c00f000a001c0048003003e009c3bc81230db624440c482890e1200bc15c85dd09d20d840114027956a2cec280401f8d9a003c0048005000e012c02d827902121de40554017831200d46858fe11fda3e3c7f1400f802e003c00382850006001400f4017801e09dc1428005052a005a007c277000e002414280730312000c00282a70542003c1648027013e006c31d82230cfa017c0168a891fde07a47788fb51fda3fac3c586e107c500b60038189064603f4510934120363eac3ac902f059e2dd2013c00f004b0a14025400f80120a9c002800300e6003c01381891fde0a147f681e90c9a3bc423485a905423ed40f28494801f) (ReplayFast.packedGroup 3 0x2c5c008809b03c900361538007000a000c0058001003e00742b18009001a017c272800f0ef20a2455a801901e20792007c3d300e609dca65804703d20dec071400d81fe0b44000801d000e002c2a4809f000a05940f982230572004a000c00500023f7c0068159000e003c071800d0002000c00585490012001400a805b00a604bc9828ffd1ffe1ba4008401581c6027c11c80c105723ff480186e7002732f406d8bfa801f0034000800b000a1e1417184d3004a003c090824903da031c31e864e801f0024a5182430012001400582e3000e0fc40b7878509a6041c035800d00021524001863b047202c49ae80d30206))) (q (ReplayFast.packedGroup 2 0x2400282e31a163f7c0038005001600041f8800905c6342c2a4809f00423fbc312800d0c420c5c15382a11de2000c7da400d8f0a134c36d8fe103d2007403987090a5a13940144003813223b44f8884703ae460ca37897a800300040158007000a000c000801f003a002415382a9001a13c402e8223001e) (q (ReplayFast.packedGroup 1 0x152404f800500020084004800d015a3fbc3128621062e158c15382a11de23ed40018fe103d20074039828907da13c427285170031003600380010016) (ReplayFast.packedGroup 0 0x1200140038001001a02b47ef80070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35766 : (runProg 6 (evenMask 217) (s35766,get4 s35766 0) p35766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h30 h32 h36 h56 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R (R (R Z7246 u18 18) u30 30) u82 82),(R u1 Z3 1)⟩,⟨Z718,Z4408,Z718,Z718⟩,⟨Z1800,(R Z5159 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2712 49),Z6255,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3703,(R Z7600 u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4644,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2004,(R Z5558 u102 102),Z2004,Z2004⟩,⟨Z2969,Z6718,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z411 1),Z3880,(R Z7749 u108 108),(R u1 Z411 1)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z4836 u72 72),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2204,(R Z5807 u102 102),Z2204,Z2204⟩,⟨Z3115,(R (R Z6914 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z4982 u102 102),Z1447,Z1447⟩,⟨(R u49 Z2522 49),Z6108,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),(R Z7107 u30 30),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3575,(R (R Z7264 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4464,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1857,(R Z5426 u87 87),Z1857,Z1857⟩,⟨(R u56 Z2755 56),(R Z6522 u30 30),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R Z7633 u30 30),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4708,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2034,(R Z5615 u36 36),Z2034,Z2034⟩,⟨Z3002,(R (R Z6758 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z455,(R Z3976 u72 72),(R Z7826 u108 108),Z455⟩,⟨(R Z1340 u82 82),(R (R Z4872 u72 72) u102 102),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5856,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),(R Z6985 u30 30),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z593,Z4166,Z593,Z593⟩,⟨(R u86 Z1531 86),(R Z5020 u36 36),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2540 113),Z6148,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3331,(R (R Z7176 u18 18) u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R (R Z7285 u18 18) u82 82) u108 108),(R u1 Z44 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z4553 u36 36) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1896,(R (R Z5475 u87 87) u102 102),Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z6595,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z3797,Z7670,Z262⟩,⟨Z1241,(R Z4749 u72 72),Z1241,Z1241⟩,⟨Z2083,(R Z5675 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3031 63),Z6817,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4026 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1371,(R Z4903 u72 72),Z1371,Z1371⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5983,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3208,Z7009,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4330 u36 36) u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1659,Z5052,Z1659,Z1659⟩,⟨(R u49 Z2595 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R Z7436 u30 30),(R u65 Z116 65)⟩,⟨Z935,(R Z4597 u102 102),Z935,Z935⟩,⟨Z1934,(R Z5511 u36 36),Z1934,Z1934⟩,⟨(R u49 Z2926 49),(R Z6655 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R Z7711 u30 30),(R u79 Z341 79)⟩,⟨Z1274,(R (R Z4808 u72 72) u87 87),Z1274,Z1274⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5778 u36 36),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3079,Z6889,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z513 15),(R Z4081 u36 36),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1406 32),(R Z4960 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6026,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R (R (R Z7042 u18 18) u30 30) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4365 u87 87),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u106 Z1753 106),Z5107,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2645,(R (R Z6208 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3455,(R (R Z7228 u18 18) u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3539,(R (R Z7250 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z731 15),Z4424,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,(R Z5164 u102 102),Z1812,Z1812⟩,⟨(R u49 Z2719 49),Z6424,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3722,Z7606,(R u84 Z181 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4676,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2010,Z5572,Z2010,Z2010⟩,⟨Z2983,(R Z6737 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z423 1),Z3885,Z7757,(R u1 Z423 1)⟩,⟨Z1320,(R Z4847 u72 72),Z1320,Z1320⟩,⟨Z2229,(R Z5816 u102 102),Z2229,Z2229⟩,⟨(R Z3121 u108 108),Z6959,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z569,Z4134,Z569,Z569⟩,⟨(R (R Z1470 u30 30) u31 31),Z4987,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2527 113),Z6123,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7119 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R (R Z7269 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R Z4478 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1866 u108 108),(R (R Z5433 u36 36) u87 87),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2767 56),Z6543,(R u56 Z2767 56),(R u56 Z2767 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R Z7637 u30 30),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4720,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u56 Z2044 56),(R Z5621 u102 102),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3006,(R (R Z6763 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z465,(R (R Z3992 u72 72) u87 87),(R Z7847 u108 108),Z465⟩,⟨Z1345,(R Z4878 u72 72),Z1345,Z1345⟩,⟨(R (R Z2268 u36 36) u42 42),Z5864,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6990 u30 30),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z605,Z4173,Z605,Z605⟩,⟨Z1536,(R Z5025 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6158,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R Z7181 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R Z7292 u18 18) u82 82),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R Z4568 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R (R Z5480 u87 87) u102 102),Z1913,Z1913⟩,⟨(R u56 Z2862 56),(R Z6611 u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u86 Z281 86),Z3813,(R Z7688 u30 30),(R u86 Z281 86)⟩,⟨Z1254,(R (R Z4758 u36 36) u72 72),Z1254,Z1254⟩,⟨(R Z2105 u42 42),Z5694,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),Z6822,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z496,(R Z4034 u72 72),Z496,Z496⟩,⟨Z1388,(R Z4911 u36 36),Z1388,Z1388⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5995,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3214,Z7019,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4336 u87 87) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5090 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),(R (R (R Z6192 u18 18) u30 30) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3412,(R (R Z7215 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7570,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R Z4604 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1943,Z5519,Z1943,Z1943⟩,⟨(R u49 Z2932 49),Z6672,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z357,Z3859,(R Z7717 u30 30),Z357⟩,⟨Z1285,(R Z4813 u72 72),Z1285,Z1285⟩,⟨(R u106 Z2172 106),(R Z5784 u36 36),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3091,Z6899,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z524 15),(R Z4085 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1418 u20 20),(R Z4965 u87 87),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6036 u18 18) u82 82),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u127 Z3249 127),(R (R Z7046 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4374,Z702,Z702⟩,⟨Z1783,Z5114,Z1783,Z1783⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R (R Z6214 u18 18) u82 82) u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3462,(R (R Z7232 u18 18) u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R (R Z7255 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z737 15),Z4438,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,Z5178,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6471,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3729,Z7612,(R Z189 u72 72)⟩,⟨(R Z1046 u22 22),Z4688,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2024,Z5582,Z2024,Z2024⟩,⟨(R Z2990 u42 42),(R (R Z6749 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z3918,Z7774,(R u65 Z434 65)⟩,⟨Z1327,(R (R Z4862 u36 36) u72 72),Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z5828,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3125 63),Z6974,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z580,Z4142,Z580,Z580⟩,⟨Z1480,(R Z4993 u102 102),Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6135,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z7129,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R (R Z7275 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z758,Z4492,Z758,Z758⟩,⟨Z1871,(R (R Z5445 u87 87) u102 102),Z1871,Z1871⟩,⟨(R (R Z2800 u102 102) u120 120),Z6559,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R Z7642 u30 30),(R u65 Z238 65)⟩,⟨Z1141,(R Z4737 u72 72),Z1141,Z1141⟩,⟨(R Z2052 u36 36),Z5639,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u106 Z3010 106),(R Z6807 u30 30),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z476,(R Z4000 u72 72),Z476,Z476⟩,⟨Z1355,(R Z4889 u72 72),Z1355,Z1355⟩,⟨(R Z2318 u46 46),Z5955,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3177,Z6994,Z3177,Z3177⟩⟩,⟨⟨(R Z615 u108 108),Z4184,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1549 u96 96),Z5031,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2568 113),Z6166,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R (R Z7187 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7347 u30 30),Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4582 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5495 u87 87),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u56 (R Z2883 u24 24) 56) u64 64),Z6623,(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u15 Z302 15),Z3827,(R Z7695 u30 30),(R u15 Z302 15)⟩,⟨Z1261,(R Z4767 u72 72),Z1261,Z1261⟩,⟨(R u106 Z2112 106),(R (R Z5756 u36 36) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),(R Z6833 u30 30),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4050,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1393,Z4917,Z1393,Z1393⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨(R u110 Z3220 110),(R Z7029 u108 108),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4350 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5096 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R (R Z7219 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z7585 u30 30),Z139⟩,⟨(R u84 Z953 84),(R Z4616 u102 102),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1978,(R Z5545 u36 36),Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R Z6684 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3866,(R Z7731 u30 30),(R Z374 u24 24)⟩,⟨Z1291,(R Z4820 u72 72),Z1291,Z1291⟩,⟨(R u106 Z2182 106),(R Z5791 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3096 u64 64),(R (R Z6905 u18 18) u82 82),(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u79 Z539 79),Z4092,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1428 84),Z4971,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2500,(R Z6083 u108 108),Z2500,Z2500⟩,⟨(R u127 Z3253 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4388 u102 102),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1787 u36 36),(R Z5129 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,(R (R Z6223 u18 18) u82 82),Z2687,Z2687⟩,⟨Z3498,(R (R Z7237 u18 18) u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R (R Z7259 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4452,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1850,(R Z5418 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2744 113),Z6487,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R Z7618 u108 108),(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),Z4696,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2029,Z5596,Z2029,Z2029⟩,⟨Z2995,(R (R Z6754 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z447 65),Z3955,Z7806,(R u65 Z447 65)⟩,⟨(R Z1336 u82 82),(R (R Z4867 u36 36) u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2248,Z5834,Z2248,Z2248⟩,⟨(R u63 Z3136 63),Z6980,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z585,(R Z4155 u102 102),Z585,Z585⟩,⟨Z1495,(R Z5015 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z6143,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7280 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z4500,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R (R Z5469 u36 36) u87 87),Z1886,Z1886⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6579,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨Z249,Z3773,Z7650,Z249⟩,⟨Z1235,(R Z4743 u72 72),Z1235,Z1235⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R Z5663 u36 36) u102 102),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3019 63),Z6812,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4014 u72 72) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1364 u31 31),(R Z4894 u72 72),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u110 Z2329 110),(R (R Z5963 u18 18) u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R (R (R Z3200 u30 30) u46 46) u64 64),Z6999,(R (R (R Z3200 u30 30) u46 46) u64 64),(R (R (R Z3200 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4316 u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),Z5045,(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨(R u113 Z2573 113),(R (R Z6174 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R (R Z7192 u18 18) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R Z7389 u108 108),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4589 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1927,(R Z5501 u87 87),Z1927,Z1927⟩,⟨(R u49 Z2914 49),(R Z6636 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,(R Z7705 u30 30),(R u15 Z315 15)⟩,⟨Z1267,(R (R (R Z4803 u36 36) u72 72) u87 87),Z1267,Z1267⟩,⟨(R u106 Z2119 106),(R Z5762 u36 36),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3068,(R Z6864 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u106 Z504 106),Z4068,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1398,(R Z4954 u87 87),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6018,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,(R (R Z7037 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z676,(R Z4355 u87 87),Z676,Z676⟩,⟨(R Z1735 u36 36),(R Z5101 u87 87),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3445,(R (R Z7224 u18 18) u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3696,Z7591,(R Z163 u36 36)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4630,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1993,(R Z5553 u102 102),Z1993,Z1993⟩,⟨(R u113 Z2958 113),Z6706,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3875,Z7741,(R Z378 u24 24)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z4825 u72 72),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2192,(R Z5802 u102 102),Z2192,Z2192⟩,⟨Z3106,(R (R Z6909 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),Z4104,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1435 84),Z4977,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2511 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z7096 u30 30),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u110 Z713 110),Z4402,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1796,(R Z5153 u36 36),Z1796,Z1796⟩,⟨(R Z2694 u120 120),(R (R Z6228 u18 18) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3505,(R (R (R Z7241 u18 18) u30 30) u82 82),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R (R (R Z7247 u18 18) u30 30) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4418,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1801,(R Z5160 u102 102),Z1801,Z1801⟩,⟨(R u49 Z2713 49),Z6271,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3704,Z7602,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4646,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2006,Z5560,Z2006,Z2006⟩,⟨Z2972,Z6719,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z414 1),Z3881,Z7751,(R u1 Z414 1)⟩,⟨Z1315,(R Z4837 u72 72),Z1315,Z1315⟩,⟨Z2212,(R Z5809 u102 102),Z2212,Z2212⟩,⟨(R Z3118 u108 108),(R (R Z6915 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z562,Z4118,Z562,Z562⟩,⟨Z1464,Z4983,Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),Z7111,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3577,(R (R Z7265 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4466,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1860,(R Z5427 u87 87),Z1860,Z1860⟩,⟨(R u56 Z2756 56),(R Z6530 u30 30),(R u56 Z2756 56),(R u56 Z2756 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z7634 u30 30),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4714,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u56 Z2038 56),(R Z5616 u36 36),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u106 Z3003 106),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z459,(R Z3978 u72 72),Z7830,Z459⟩,⟨Z1341,(R (R Z4874 u72 72) u102 102),Z1341,Z1341⟩,⟨(R (R Z2264 u36 36) u42 42),Z5858,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6986 u30 30),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z594,Z4168,Z594,Z594⟩,⟨Z1533,(R Z5021 u102 102),Z1533,Z1533⟩,⟨Z2541,(R Z6150 u108 108),Z2541,Z2541⟩,⟨Z3342,(R (R (R Z7177 u18 18) u30 30) u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u65 Z62 65)⟩,⟨(R u15 Z767 15),(R (R Z4554 u36 36) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R (R Z5476 u87 87) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z6600,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3799,Z7671,(R Z268 u22 22)⟩,⟨Z1245,(R Z4750 u72 72),Z1245,Z1245⟩,⟨Z2096,(R Z5676 u102 102),Z2096,Z2096⟩,⟨(R u63 Z3036 63),(R Z6818 u30 30),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z491,(R Z4028 u72 72),Z491,Z491⟩,⟨Z1381,(R Z4906 u87 87),Z1381,Z1381⟩,⟨(R u110 Z2377 110),Z5984,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u110 Z3209 110),Z7010,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4332 u36 36) u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5053,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R (R Z7199 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7567 u30 30),(R u65 Z117 65)⟩,⟨Z936,(R Z4598 u102 102),Z936,Z936⟩,⟨Z1936,(R Z5512 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2927 49),(R Z6656 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,(R (R Z7713 u30 30) u108 108),(R u79 Z344 79)⟩,⟨Z1280,(R (R Z4809 u72 72) u87 87),Z1280,Z1280⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5779 u36 36),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3085,Z6891,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z517 15),(R Z4082 u36 36),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1407 32),(R Z4961 u87 87),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2454,Z6031,Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4366 u87 87),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u106 Z1758 106),Z5109,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2647,(R (R Z6210 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3456,(R (R Z7229 u18 18) u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R Z7251 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R Z4430 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z5167,Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6428,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z182,Z3725,(R Z7607 u108 108),Z182⟩,⟨Z1023,Z4678,Z1023,Z1023⟩,⟨Z2015,Z5573,Z2015,Z2015⟩,⟨(R Z2986 u42 42),Z6738,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z3886,(R Z7761 u108 108),(R u1 Z424 1)⟩,⟨Z1321,(R Z4848 u72 72),Z1321,Z1321⟩,⟨Z2230,Z5823,Z2230,Z2230⟩,⟨(R Z3122 u108 108),(R Z6960 u30 30),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z573,Z4136,Z573,Z573⟩,⟨(R (R Z1471 u30 30) u31 31),Z4989,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2528 113),(R Z6126 u30 30),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z7122 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,(R (R Z7270 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R Z4480 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1868 u108 108),(R Z5437 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2778 u22 22),Z6544,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R (R Z7638 u30 30) u108 108),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4730,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2045,(R Z5623 u102 102),Z2045,Z2045⟩,⟨(R u106 Z3007 106),Z6780,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z470,(R Z3994 u72 72),Z470,Z470⟩,⟨Z1349,(R Z4879 u72 72),Z1349,Z1349⟩,⟨Z2295,Z5865,Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6991 u30 30),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z612,Z4174,Z612,Z612⟩,⟨(R u86 Z1543 86),(R Z5027 u102 102),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2546 49),Z6159,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R Z7332 u30 30),(R u65 Z68 65)⟩,⟨(R u79 Z791 79),(R Z4571 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1917,(R Z5484 u87 87),Z1917,Z1917⟩,⟨(R u56 Z2865 56),(R Z6612 u108 108),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u86 Z290 86),Z3816,(R Z7689 u30 30),(R u86 Z290 86)⟩,⟨Z1257,(R (R Z4759 u72 72) u102 102),Z1257,Z1257⟩,⟨(R Z2107 u42 42),Z5700,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z6827,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z497,(R Z4036 u72 72),Z497,Z497⟩,⟨Z1389,(R Z4912 u102 102),Z1389,Z1389⟩,⟨(R u110 (R u106 Z2387 106) 110),Z5999,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u110 Z3215 110),Z7020,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4340 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5092 u36 36) u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z6194 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3413,(R (R (R Z7216 u18 18) u30 30) u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7572,(R u65 Z128 65)⟩,⟨(R Z941 u20 20),(R Z4606 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1946 u46 46),Z5520,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2940 113),(R Z6678 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z360,Z3860,(R Z7722 u30 30),Z360⟩,⟨Z1286,(R (R Z4816 u36 36) u72 72),Z1286,Z1286⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5785 u36 36),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3092 u64 64),(R (R Z6901 u18 18) u82 82),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4086 u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u84 Z1422 84),Z4966,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2479 u64 64),Z6063,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u127 Z3250 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R Z4385 u102 102),Z703,Z703⟩,⟨Z1784,(R Z5117 u36 36),Z1784,Z1784⟩,⟨Z2681,(R (R (R Z6215 u18 18) u82 82) u108 108),Z2681,Z2681⟩,⟨Z3464,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3555,(R (R Z7256 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4446,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1845,Z5179,Z1845,Z1845⟩,⟨(R u113 Z2738 113),(R Z6474 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3730,(R Z7613 u108 108),Z194⟩,⟨(R Z1048 u22 22),Z4690,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2025,Z5583,Z2025,Z2025⟩,⟨(R Z2991 u42 42),(R (R Z6751 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3923,(R Z7788 u108 108),(R u65 Z437 65)⟩,⟨Z1330,(R (R Z4863 u36 36) u72 72),Z1330,Z1330⟩,⟨(R Z2238 u108 108),Z5830,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3126 63),Z6975,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z581,(R Z4150 u36 36),Z581,Z581⟩,⟨Z1490,Z5000,Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z6136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,Z7131,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R Z7276 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),Z4494,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,(R Z5450 u87 87),Z1873,Z1873⟩,⟨Z2806,Z6563,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7644,(R u65 Z239 65)⟩,⟨Z1142,(R Z4738 u72 72),Z1142,Z1142⟩,⟨Z2061,Z5643,Z2061,Z2061⟩,⟨(R u106 Z3011 106),Z6809,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4002 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,(R Z4890 u72 72),Z1356,Z1356⟩,⟨(R Z2319 u46 46),Z5958,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3182,Z6995,Z3182,Z3182⟩⟩,⟨⟨(R Z616 u108 108),Z4186,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5032,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6168,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R (R Z7189 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R (R Z7348 u30 30) u108 108),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4584 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5497 u87 87),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u56 (R Z2884 u24 24) 56) u64 64),Z6631,(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R u56 (R Z2884 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u15 Z305 15),Z3828,(R Z7696 u30 30),(R u15 Z305 15)⟩,⟨Z1262,(R (R Z4799 u72 72) u87 87),Z1262,Z1262⟩,⟨(R u106 Z2113 106),(R (R Z5757 u36 36) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),(R (R Z6834 u30 30) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4052,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1394,Z4919,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6010 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,Z7034,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z659 79),(R Z4352 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z5097 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R (R Z7220 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R Z7586 u30 30),Z141⟩,⟨(R Z969 u87 87),(R Z4618 u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1980,(R Z5547 u36 36),Z1980,Z1980⟩,⟨(R u113 Z2952 113),(R Z6686 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z375,Z3868,Z7733,Z375⟩,⟨Z1292,(R Z4821 u72 72),Z1292,Z1292⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5792 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3097 u64 64),(R (R (R Z6906 u18 18) u30 30) u82 82),(R Z3097 u64 64),(R Z3097 u64 64)⟩⟩,⟨⟨(R u79 Z543 79),Z4098,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1429 84),Z4973,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2505 u108 108),(R Z6084 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4390,Z708,Z708⟩,⟨(R Z1788 u36 36),(R (R Z5148 u36 36) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2688 84),(R (R Z6224 u18 18) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3500,(R (R (R Z7238 u18 18) u30 30) u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R (R Z7260 u18 18) u82 82) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z4454,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1851,(R (R Z5421 u36 36) u87 87),Z1851,Z1851⟩,⟨(R u113 Z2745 113),Z6490,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3738,Z7620,(R u1 Z201 1)⟩,⟨(R u86 Z1059 86),Z4702,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2030,(R (R Z5608 u36 36) u102 102),Z2030,Z2030⟩,⟨(R u106 Z2997 106),(R (R Z6755 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3959,Z7817,(R u65 Z449 65)⟩,⟨Z1337,(R (R Z4868 u72 72) u102 102),Z1337,Z1337⟩,⟨Z2249,Z5837,Z2249,Z2249⟩,⟨(R u63 Z3137 63),(R Z6982 u30 30),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z586,(R Z4156 u102 102),Z586,Z586⟩,⟨Z1496,(R Z5016 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2536 113),Z6144,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7153 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R (R Z7281 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4506,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1892,(R (R Z5471 u36 36) u87 87),Z1892,Z1892⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6583 u108 108),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨Z251,Z3774,Z7660,Z251⟩,⟨Z1236,(R Z4745 u72 72),Z1236,Z1236⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z5668 u36 36),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3024 63),(R Z6813 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4016 u72 72) u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1366 u31 31),(R Z4897 u72 72),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u110 Z2330 110),(R (R Z5964 u18 18) u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R (R (R Z3201 u30 30) u46 46) u64 64),Z7000,(R (R (R Z3201 u30 30) u46 46) u64 64),(R (R (R Z3201 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4318 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5046,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u113 Z2575 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R (R Z7193 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,Z7411,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4590 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1928,(R Z5504 u87 87),Z1928,Z1928⟩,⟨(R u49 Z2917 49),Z6647,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3832,(R Z7706 u30 30),(R u15 Z317 15)⟩,⟨Z1268,(R (R (R Z4804 u72 72) u87 87) u102 102),Z1268,Z1268⟩,⟨Z2121,(R Z5764 u36 36),Z2121,Z2121⟩,⟨Z3071,Z6882,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z505 106),Z4070,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u32 Z1400 32),(R (R Z4956 u36 36) u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,(R Z4356 u87 87),Z682,Z682⟩,⟨(R (R Z1736 u36 36) u42 42),Z5102,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R Z7225 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3697,Z7597,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),Z4632,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1998,(R Z5554 u102 102),Z1998,Z1998⟩,⟨Z2961,Z6712,Z2961,Z2961⟩⟩,⟨⟨(R Z379 u24 24),Z3876,Z7742,(R Z379 u24 24)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R Z4828 u36 36) u72 72),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2193,(R Z5803 u102 102),Z2193,Z2193⟩,⟨Z3108,(R (R Z6910 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4106,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1436,Z4978,Z1436,Z1436⟩,⟨(R u49 Z2514 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z7097,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,Z4404,Z714,Z714⟩,⟨Z1797,(R Z5155 u36 36),Z1797,Z1797⟩,⟨Z2700,(R (R Z6230 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3506,(R (R (R Z7242 u18 18) u30 30) u82 82),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R (R Z7248 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),Z4420,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R Z5161 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6283,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z176,Z3706,Z7604,Z176⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4648,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2007,Z5562,Z2007,Z2007⟩,⟨Z2978,(R Z6726 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),Z3882,Z7752,(R u1 Z415 1)⟩,⟨Z1317,(R Z4844 u72 72),Z1317,Z1317⟩,⟨Z2214,(R Z5812 u102 102),Z2214,Z2214⟩,⟨Z3119,(R (R Z6916 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨Z1465,Z4985,Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6119,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z7113 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3578,(R (R Z7266 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),Z4468,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1863,(R Z5429 u87 87),Z1863,Z1863⟩,⟨(R u56 Z2764 56),(R Z6531 u30 30),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R Z7635 u30 30),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4716,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2039,(R Z5617 u102 102),Z2039,Z2039⟩,⟨Z3004,(R (R Z6761 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z460,(R Z3980 u72 72),Z7831,Z460⟩,⟨Z1343,(R (R Z4875 u72 72) u102 102),Z1343,Z1343⟩,⟨(R Z2265 u42 42),Z5859,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z6987 u30 30) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,Z4170,Z602,Z602⟩,⟨(R u86 Z1534 86),(R Z5023 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2542 49),(R Z6151 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3347,(R (R Z7178 u18 18) u82 82),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7290 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4556 u36 36) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1911,(R (R Z5477 u87 87) u102 102),Z1911,Z1911⟩,⟨(R (R Z2855 u87 87) u120 120),Z6604,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3810,Z7672,(R Z270 u22 22)⟩,⟨Z1247,(R (R Z4753 u72 72) u87 87),Z1247,Z1247⟩,⟨Z2102,Z5683,Z2102,Z2102⟩,⟨(R u63 Z3037 63),Z6819,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4030 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,Z4907,Z1382,Z1382⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5986 u30 30),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3211 110),Z7014,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z643,(R (R Z4333 u87 87) u102 102),Z643,Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5056,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z6190 u18 18) u30 30) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z7200 u18 18) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,Z7568,(R u65 Z118 65)⟩,⟨Z937,(R Z4600 u102 102),Z937,Z937⟩,⟨Z1937,Z5516,Z1937,Z1937⟩,⟨(R u49 Z2929 49),Z6663,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3854,(R Z7715 u30 30),(R (R Z349 u72 72) u87 87)⟩,⟨Z1282,(R (R Z4811 u72 72) u87 87),Z1282,Z1282⟩,⟨(R u106 Z2170 106),(R Z5781 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3086,Z6893,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R Z4083 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,(R Z4962 u87 87),Z1410,Z1410⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6034 u18 18) u82 82),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R Z7044 u18 18) u82 82),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4368 u87 87),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R Z1761 u102 102),Z5111,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2652 56),(R (R Z6211 u18 18) u82 82),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3458,(R (R Z7230 u18 18) u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R (R (R Z7252 u18 18) u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R Z4434 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1814,Z5168,Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R Z6450 u30 30),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3726,Z7609,(R u84 Z183 84)⟩,⟨Z1037,Z4680,Z1037,Z1037⟩,⟨Z2016,Z5576,Z2016,Z2016⟩,⟨(R Z2988 u42 42),Z6741,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3895 u72 72),Z7766,(R u1 Z426 1)⟩,⟨Z1324,(R (R (R Z4859 u36 36) u72 72) u102 102),Z1324,Z1324⟩,⟨Z2235,Z5824,Z2235,Z2235⟩,⟨(R Z3123 u108 108),(R Z6971 u30 30),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,⟨Z1478,Z4990,Z1478,Z1478⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,(R (R Z7123 u30 30) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R Z7272 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4482,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1869 u108 108),(R Z5439 u87 87),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u86 Z2788 86),Z6547,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z7640 u30 30),(R u65 Z233 65)⟩,⟨(R u86 Z1122 86),(R Z4733 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u56 Z2046 56),Z5628,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u106 Z3008 106),Z6784,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z471,(R Z3996 u72 72),Z471,Z471⟩,⟨Z1350,(R Z4881 u72 72),Z1350,Z1350⟩,⟨Z2314,Z5871,Z2314,Z2314⟩,⟨(R u127 Z3166 127),Z6992,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4176,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u86 Z1544 86),(R Z5028 u102 102),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,(R (R Z7185 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7333,(R u65 Z70 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4574 u36 36),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1918 u102 102),(R Z5486 u87 87),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u56 Z2871 56),Z6619,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3823,(R Z7690 u30 30),(R (R Z295 u72 72) u102 102)⟩,⟨Z1259,(R Z4764 u72 72),Z1259,Z1259⟩,⟨(R Z2108 u42 42),(R (R Z5753 u36 36) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6829 u30 30),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4042 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1390,Z4913,Z1390,Z1390⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6006,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u110 Z3217 110),Z7021,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4346 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5093 u87 87) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,(R (R Z7217 u18 18) u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7573 u108 108),(R u65 Z129 65)⟩,⟨(R u84 Z951 84),(R Z4608 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1950 u46 46),(R (R Z5542 u36 36) u102 102),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u113 Z2943 113),(R Z6679 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z364,Z3861,(R (R Z7724 u30 30) u108 108),Z364⟩,⟨Z1287,(R (R Z4817 u72 72) u102 102),Z1287,Z1287⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5788 u36 36),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R Z3093 u64 64),(R (R Z6902 u18 18) u82 82),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4087 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1423,(R Z4969 u36 36),Z1423,Z1423⟩,⟨(R u110 Z2494 110),Z6076,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 Z3251 127),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4386 u102 102),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1785,(R Z5118 u102 102),Z1785,Z1785⟩,⟨(R u84 Z2682 84),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3465,(R (R Z7235 u18 18) u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R (R Z7257 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4448,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1847,Z5181,Z1847,Z1847⟩,⟨(R u113 Z2739 113),Z6482,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3732,Z7615,(R u1 Z195 1)⟩,⟨Z1049,Z4692,Z1049,Z1049⟩,⟨Z2027,Z5586,Z2027,Z2027⟩,⟨Z2992,(R (R Z6752 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),(R Z3935 u36 36),(R Z7798 u108 108),(R u65 Z440 65)⟩,⟨Z1333,(R (R Z4864 u36 36) u72 72),Z1333,Z1333⟩,⟨(R Z2240 u108 108),Z5831,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6977 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z582,(R Z4153 u102 102),Z582,Z582⟩,⟨Z1491,(R (R Z5012 u36 36) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z6139,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7134,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7277 u18 18) u82 82),Z35⟩,⟨(R u15 Z760 15),Z4496,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1874,(R Z5452 u87 87),Z1874,Z1874⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6571,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨Z244,Z3769,Z7645,Z244⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z4741 u36 36) u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R Z2077 u102 102) u120 120),Z5648,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3013,Z6810,Z3013,Z3013⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4010 u36 36) u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1361,(R Z4892 u72 72),Z1361,Z1361⟩,⟨(R u110 Z2326 110),Z5959,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R (R Z3198 u46 46) u64 64),(R Z6996 u108 108),(R (R Z3198 u46 46) u64 64),(R (R Z3198 u46 46) u64 64)⟩⟩,⟨⟨(R Z617 u108 108),Z4188,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5034,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6170 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3373,(R (R Z7190 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7352 u30 30),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4585 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5498 u87 87),Z1923,Z1923⟩,⟨(R (R u56 (R Z2885 u24 24) 56) u64 64),Z6632,(R (R u56 (R Z2885 u24 24) 56) u64 64),(R (R u56 (R Z2885 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R Z7697 u30 30),(R u15 Z308 15)⟩,⟨Z1264,(R (R Z4800 u72 72) u87 87),Z1264,Z1264⟩,⟨(R u106 Z2115 106),(R (R Z5759 u36 36) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z6838 u30 30),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z502,(R Z4062 u87 87),Z502,Z502⟩,⟨(R u32 Z1395 32),(R Z4952 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6011 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3222 110),Z7035,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4353 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5098 u87 87),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2624 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R (R Z7221 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3688,(R Z7587 u30 30),Z146⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4620 u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1981,(R Z5550 u36 36),Z1981,Z1981⟩,⟨(R u113 Z2953 113),(R Z6688 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3873,(R Z7736 u108 108),(R Z376 u24 24)⟩,⟨Z1298,(R Z4822 u72 72),Z1298,Z1298⟩,⟨Z2189,(R Z5794 u102 102),Z2189,Z2189⟩,⟨Z3099,(R (R Z6907 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z544 79),Z4100,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1430,Z4974,Z1430,Z1430⟩,⟨(R u49 Z2509 49),Z6091,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z7058,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z709,Z4398,Z709,Z709⟩,⟨(R Z1789 u36 36),(R Z5151 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2689 84),(R (R Z6226 u18 18) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3501,(R (R (R Z7239 u18 18) u30 30) u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R (R Z7262 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),Z4456,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1854,(R (R Z5422 u87 87) u102 102),Z1854,Z1854⟩,⟨Z2750,(R Z6498 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R Z7624 u108 108),(R u1 Z206 1)⟩,⟨Z1069,Z4704,Z1069,Z1069⟩,⟨Z2032,(R Z5611 u36 36),Z2032,Z2032⟩,⟨Z2998,(R (R Z6756 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),Z3971,(R Z7824 u108 108),(R u65 Z450 65)⟩,⟨(R Z1338 u82 82),(R (R Z4870 u72 72) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2252,Z5853,Z2252,Z2252⟩,⟨(R u63 Z3140 63),(R Z6983 u30 30),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,Z4158,Z588,Z588⟩,⟨Z1497,(R Z5017 u36 36),Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z6146,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R (R Z7173 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z7282 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4508,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1893,(R (R Z5472 u36 36) u87 87),Z1893,Z1893⟩,⟨(R u63 Z2820 63),(R Z6584 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z258,Z3793,Z7665,Z258⟩,⟨Z1238,(R Z4746 u72 72),Z1238,Z1238⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5670 u36 36),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u63 Z3025 63),Z6815,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z486,(R Z4018 u72 72),Z486,Z486⟩,⟨Z1369,(R Z4899 u72 72),Z1369,Z1369⟩,⟨(R u110 Z2331 110),Z5967,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R (R Z3202 u30 30) u46 46),Z7001,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4320 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),Z5047,(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2593 u82 82),(R (R Z6182 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,(R (R Z7195 u18 18) u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z113,Z3651,Z7416,Z113⟩,⟨Z917,(R Z4591 u102 102),Z917,Z917⟩,⟨Z1930,(R Z5505 u87 87),Z1930,Z1930⟩,⟨(R u49 Z2920 49),Z6648,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3842,(R Z7709 u30 30),(R u15 Z318 15)⟩,⟨Z1271,(R (R Z4805 u72 72) u87 87),Z1271,Z1271⟩,⟨Z2135,(R Z5775 u36 36),Z2135,Z2135⟩,⟨Z3073,Z6883,Z3073,Z3073⟩⟩,⟨⟨Z506,Z4072,Z506,Z506⟩,⟨(R u32 Z1401 32),(R (R Z4957 u87 87) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6022,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4362 u87 87),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1737 u42 42),(R Z5105 u36 36),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2635 113),(R (R Z6206 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R (R Z7226 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3699,Z7598,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1005 84),Z4634,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2001,(R Z5555 u102 102),Z2001,Z2001⟩,⟨Z2965,Z6713,Z2965,Z2965⟩⟩,⟨⟨Z406,Z3878,(R Z7743 u108 108),Z406⟩,⟨(R Z1311 u30 30),(R (R Z4829 u72 72) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2198,(R Z5805 u102 102),Z2198,Z2198⟩,⟨Z3110,(R (R Z6911 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4108,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1440 84),Z4979,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2515 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7098,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4405,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1798,(R Z5156 u36 36),Z1798,Z1798⟩,⟨(R u49 Z2706 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R (R (R (R Z7243 u18 18) u30 30) u82 82) u108 108),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R (R Z7249 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z730 15),Z4422,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z5163 u102 102),Z1809,Z1809⟩,⟨(R u49 Z2718 49),Z6287,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3719,Z7605,(R u84 Z177 84)⟩,⟨(R u84 Z1016 84),Z4674,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2009,Z5565,Z2009,Z2009⟩,⟨Z2980,(R (R Z6731 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z421 1),Z3883,Z7753,(R u1 Z421 1)⟩,⟨Z1318,(R Z4845 u72 72),Z1318,Z1318⟩,⟨Z2215,(R Z5813 u102 102),Z2215,Z2215⟩,⟨(R Z3120 u108 108),(R Z6921 u30 30),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z567,(R Z4130 u87 87),Z567,Z567⟩,⟨Z1467,Z4986,Z1467,Z1467⟩,⟨(R u113 Z2526 113),Z6120,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7118 u30 30),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R (R (R Z7267 u18 18) u82 82) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4474 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1865 u108 108),(R Z5430 u87 87),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2765 56),Z6539,(R u56 Z2765 56),(R u56 Z2765 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R Z7636 u30 30),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4718,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u56 Z2040 56),(R Z5619 u102 102),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u106 Z3005 106),(R (R Z6762 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z462,(R (R Z3990 u72 72) u87 87),Z7832,Z462⟩,⟨Z1344,(R Z4877 u72 72),Z1344,Z1344⟩,⟨(R (R Z2266 u36 36) u42 42),Z5862,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6989 u30 30),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z603,Z4172,Z603,Z603⟩,⟨(R u86 Z1535 86),(R Z5024 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2543 49),(R Z6152 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R (R Z7179 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R Z7291 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z785 79),(R Z4560 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R (R Z5479 u87 87) u102 102),Z1912,Z1912⟩,⟨(R u56 Z2860 56),Z6607,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z272 u22 22),Z3811,(R Z7681 u108 108),(R Z272 u22 22)⟩,⟨Z1248,(R Z4754 u72 72),Z1248,Z1248⟩,⟨(R Z2104 u42 42),Z5685,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),Z6821,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4032 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,Z4908,Z1383,Z1383⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5991,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u110 Z3213 110),(R Z7017 u108 108),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4334 u87 87) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5088 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R (R (R Z6191 u18 18) u30 30) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3403,(R (R Z7201 u18 18) u82 82),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z7569,(R u65 Z126 65)⟩,⟨(R Z938 u20 20),(R Z4602 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1940,Z5517,Z1940,Z1940⟩,⟨(R u49 Z2930 49),Z6667,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z354,Z3858,(R Z7716 u30 30),Z354⟩,⟨Z1283,(R (R Z4812 u72 72) u87 87),Z1283,Z1283⟩,⟨(R u106 Z2171 106),(R Z5782 u36 36),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3087,(R Z6896 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z519 15),(R Z4084 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1413 32),(R Z4964 u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6035 u18 18) u82 82),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R u127 Z3248 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4370,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1765,Z5113,Z1765,Z1765⟩,⟨(R u56 Z2658 56),(R (R Z6212 u18 18) u82 82),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3460,(R (R Z7231 u18 18) u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3543,(R (R Z7254 u18 18) u82 82),(R u1 Z10 1)⟩,⟨(R u15 Z735 15),(R Z4436 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1815,Z5170,Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6459,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3727,Z7611,(R u84 Z187 84)⟩,⟨Z1038,Z4686,Z1038,Z1038⟩,⟨Z2022,Z5577,Z2022,Z2022⟩,⟨(R Z2989 u42 42),(R (R Z6748 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z429,(R Z3915 u87 87),Z7768,Z429⟩,⟨Z1326,(R (R Z4860 u36 36) u72 72),Z1326,Z1326⟩,⟨(R Z2236 u108 108),Z5826,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z6972,Z3124,Z3124⟩⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,⟨Z1479,(R Z4992 u36 36),Z1479,Z1479⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7127 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R (R Z7273 u18 18) u82 82) u108 108),(R u65 Z31 65)⟩,⟨(R u79 Z757 79),Z4490,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1870 u108 108),(R Z5441 u87 87),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u86 Z2797 86),(R Z6551 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z7641 u30 30),(R u65 Z237 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4736 u72 72) u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u56 Z2050 56),Z5630,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3009,Z6806,Z3009,Z3009⟩⟩,⟨⟨Z473,(R Z3998 u72 72),Z473,Z473⟩,⟨Z1351,(R Z4882 u72 72),Z1351,Z1351⟩,⟨(R Z2317 u46 46),(R (R Z5887 u18 18) u82 82),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3175,Z6993,Z3175,Z3175⟩⟩,⟨⟨(R Z614 u108 108),Z4182,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u86 Z1546 86),Z5030,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2549 49),Z6164,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R Z7186 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3639,Z7341,(R Z87 u82 82)⟩,⟨Z811,(R Z4576 u36 36),Z811,Z811⟩,⟨(R Z1919 u102 102),(R Z5487 u87 87),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u56 (R Z2881 u24 24) 56) u64 64),Z6622,(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩⟩,⟨⟨Z300,Z3826,(R Z7691 u30 30),Z300⟩,⟨Z1260,(R Z4766 u72 72),Z1260,Z1260⟩,⟨(R u106 Z2110 106),(R (R Z5755 u36 36) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),(R Z6830 u30 30),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z499,(R Z4046 u72 72),Z499,Z499⟩,⟨Z1392,Z4916,Z1392,Z1392⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6007,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u110 Z3219 110),Z7025,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4348 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5094 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R (R Z7218 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7577,(R u65 Z130 65)⟩,⟨(R u84 Z952 84),(R Z4614 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R Z5543 u36 36),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6683 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,Z3864,(R (R Z7726 u30 30) u108 108),Z366⟩,⟨Z1288,(R Z4818 u72 72),Z1288,Z1288⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5790 u102 102),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R Z3094 u64 64),(R (R Z6904 u18 18) u82 82),(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4088 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1424,(R Z4970 u102 102),Z1424,Z1424⟩,⟨(R u110 Z2495 110),Z6079,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3252 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4387 u102 102),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1786 u36 36),Z5125,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2683 84),(R (R Z6222 u18 18) u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3467,(R (R Z7236 u18 18) u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R (R Z7258 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4450,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1848,Z5183,Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z6483,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3733,Z7617,(R u1 Z199 1)⟩,⟨(R u86 Z1057 86),Z4694,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2028,(R Z5588 u36 36),Z2028,Z2028⟩,⟨(R u106 Z2994 106),(R (R (R Z6753 u18 18) u30 30) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3943,Z7801,(R u65 Z446 65)⟩,⟨(R Z1335 u82 82),(R (R Z4866 u36 36) u72 72),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2241,Z5833,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6979,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z583,(R Z4154 u102 102),Z583,Z583⟩,⟨Z1494,(R Z5013 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2534 113),Z6140,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7135,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R (R Z7278 u18 18) u82 82) u108 108),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4498,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1885,(R (R (R Z5464 u36 36) u87 87) u102 102),Z1885,Z1885⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6576,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨Z247,Z3771,(R Z7647 u108 108),Z247⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4742 u72 72) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5652,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4012 u36 36) u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1362 u31 31),(R Z4893 u72 72),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u110 Z2328 110),(R (R Z5962 u18 18) u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3199 u30 30) u64 64),Z6998,(R (R Z3199 u30 30) u64 64),(R (R Z3199 u30 30) u64 64)⟩⟩,⟨⟨Z618,(R Z4314 u87 87),Z618,Z618⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z5043,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨(R u113 Z2572 113),(R (R Z6172 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,(R (R (R Z7191 u18 18) u30 30) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7365 u108 108),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4587 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1925,(R Z5499 u87 87),Z1925,Z1925⟩,⟨Z2912,(R Z6635 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7699 u30 30),(R u15 Z309 15)⟩,⟨Z1265,(R (R Z4801 u72 72) u87 87),Z1265,Z1265⟩,⟨(R u106 Z2116 106),(R (R Z5760 u36 36) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),Z6848,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4064 u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1397,(R Z4953 u87 87),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6012 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3223 110),Z7036,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z671,(R Z4354 u87 87),Z671,Z671⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5100 u87 87),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2632 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3690,Z7588,Z152⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4628,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1990,(R Z5551 u102 102),Z1990,Z1990⟩,⟨(R u113 Z2956 113),Z6703,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3874,Z7739,(R Z377 u24 24)⟩,⟨Z1304,(R Z4824 u72 72),Z1304,Z1304⟩,⟨Z2191,(R Z5795 u102 102),Z2191,Z2191⟩,⟨Z3101,(R (R Z6908 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z545 79),Z4102,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1434 84),Z4975,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2510 49),Z6095,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7095,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4400,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1791,(R Z5152 u36 36),Z1791,Z1791⟩,⟨(R u84 Z2693 84),(R (R Z6227 u18 18) u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3503,(R (R (R Z7240 u18 18) u30 30) u82 82),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R (R Z7263 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4462,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1856,(R Z5425 u87 87),Z1856,Z1856⟩,⟨Z2753,(R Z6510 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z211 1),Z3741,(R Z7626 u108 108),(R u1 Z211 1)⟩,⟨(R Z1075 u87 87),Z4706,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u56 Z2033 56),(R Z5613 u36 36),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u106 Z3001 106),(R (R Z6757 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3974 u72 72),(R Z7825 u108 108),(R u65 Z452 65)⟩,⟨(R Z1339 u82 82),(R (R Z4871 u72 72) u102 102),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2261,Z5855,Z2261,Z2261⟩,⟨(R u127 Z3151 127),(R Z6984 u30 30),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z590,Z4160,Z590,Z590⟩,⟨Z1499,(R Z5019 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6147,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R (R Z7175 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R (R Z7284 u18 18) u82 82) u108 108),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4510,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1894,(R (R Z5473 u87 87) u102 102),Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z6591,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z260,Z3794,(R Z7668 u108 108),Z260⟩,⟨Z1239,(R Z4747 u72 72),Z1239,Z1239⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5674 u102 102),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3030 63),Z6816,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z488,(R Z4020 u72 72),Z488,Z488⟩,⟨Z1370,(R Z4900 u72 72),Z1370,Z1370⟩,⟨Z2347,Z5978,Z2347,Z2347⟩,⟨(R (R (R Z3203 u30 30) u46 46) u64 64),Z7007,(R (R (R Z3203 u30 30) u46 46) u64 64),(R (R (R Z3203 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4322 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z5049,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨Z2594,(R (R Z6184 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3393,(R (R Z7196 u18 18) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7423 u30 30),(R u65 Z115 65)⟩,⟨Z934,(R Z4592 u102 102),Z934,Z934⟩,⟨Z1931,(R Z5508 u87 87),Z1931,Z1931⟩,⟨(R u49 Z2921 49),Z6652,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3843,(R Z7710 u30 30),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z4807 u72 72) u87 87),Z1273,Z1273⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5777 u36 36),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3074,(R (R Z6884 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,⟨Z1404,(R Z4958 u87 87),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6023,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4364 u87 87),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u106 Z1752 106),(R Z5106 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2636 113),(R (R Z6207 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,(R (R (R Z7227 u18 18) u30 30) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3701,Z7599,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z4636,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2002,(R Z5557 u102 102),Z2002,Z2002⟩,⟨Z2966,(R (R Z6714 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z408 1),Z3879,Z7746,(R u1 Z408 1)⟩,⟨(R (R Z1313 u18 18) u30 30),(R Z4834 u72 72),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2199,(R Z5806 u102 102),Z2199,Z2199⟩,⟨Z3112,(R (R (R Z6912 u18 18) u82 82) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),Z4114,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1443 u96 96),(R Z4981 u36 36),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2518 49),Z6107,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7101,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u110 Z716 110),Z4407,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1799,(R Z5157 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,(R (R (R Z7245 u18 18) u30 30) u82 82),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35766 ok35766)
