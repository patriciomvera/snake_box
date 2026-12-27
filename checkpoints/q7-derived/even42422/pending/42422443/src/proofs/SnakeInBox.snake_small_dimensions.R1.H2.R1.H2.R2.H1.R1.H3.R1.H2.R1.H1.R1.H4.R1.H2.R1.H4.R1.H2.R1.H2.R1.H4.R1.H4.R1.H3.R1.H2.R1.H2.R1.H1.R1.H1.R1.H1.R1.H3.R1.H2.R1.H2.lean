import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677491246) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 1008923970718318644) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287348761) (lf 801722100888141844) (lf 53332287348761) (lf 53332287348761)) (lf 68726792364093)) (node (node (lf 2885787659) (lf 1008926176385433690) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 74772965220360) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990891) (lf 6174507044) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 85771907383428) (lf 16107044888) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564847) (lf 13959422032) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 111063828348996) (lf 68727060930605) (lf 68727060930605)) (lf 3359055)) (node (node (lf 1319063) (lf 123156577386536) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297806) (lf 81372987424776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 1098993765584617532) (lf 16577880243) (lf 16577880243)) (lf 13087408144))) (node (node (node (lf 1335443) (lf 927848737836482614) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 131953878499386) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1126021967331803290) (lf 118757188632596) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1056879)) (node (node (lf 1171471) (lf 7084252365015470014480) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 12819005460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 11140562982) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 84628054144109948558278664) (lf 9297933718055750565916) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1613893) (lf 909834883244310596) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 129755928952906) (lf 139104127590573) (lf 139104127590573)) (lf 3408225)) (node (node (lf 6509830173) (lf 7084387488397454164012) (lf 6509830173) (lf 6509830173)) (node (lf 16175079633) (lf 97865662087176) (lf 16175079633) (lf 16175079633)) (node (lf 2023667) (lf 972892974407680082) (lf 2023667) (lf 2023667)) (lf 123156241842200))) (node (node (node (lf 107762072748165) (lf 1135009371618508858) (lf 107762072748165) (lf 107762072748165)) (node (lf 11068532865973856059404) (lf 123159127523406) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 778327) (lf 7969876226739257507860) (lf 778327) (lf 778327)) (lf 2023615)) (node (node (lf 10035389073414974177288) (lf 123154966773776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 855786745484361882) (lf 1062930883168428052) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911047) (lf 11408998442) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 14698127515) (lf 9297996768450533867548) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 936859785985917002) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 134154915053656) (lf 16040943791) (lf 16040943791)) (lf 3342701)) (node (node (lf 319523) (lf 131952938975276) (lf 319523) (lf 319523)) (node (lf 5973368901) (lf 7748515291257270468616) (lf 5973368901) (lf 5973368901)) (lf 17248985305) (lf 1008895937198424092))) (node (node (node (lf 22541129293831) (lf 16107462768) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664260750) (lf 8855446079352376918102) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1153045214564843680) (lf 13556596772) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 2105537)) (node (node (lf 14161191059) (lf 1008898681950502936) (lf 14161191059) (lf 14161191059)) (node (lf 35738221977629) (lf 909818390569893926) (lf 35738221977629) (lf 35738221977629)) (node (lf 1080992019110461608) (lf 114361155321906) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473729)) (node (node (lf 87971467575444) (lf 9298167905236374257692) (lf 87971467575444) (lf 87971467575444)) (node (lf 13960298692) (lf 115455097012306) (lf 13960298692) (lf 13960298692)) (node (lf 132507057856721) (lf 9003056040948131495986) (lf 132507057856721) (lf 132507057856721)) (lf 3539325)) (node (node (lf 100617059377319) (lf 12214255668) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241689621) (lf 491532) (lf 6241689621) (lf 6241689621)) (lf 8255135803) (lf 94568939159596)))) (node (node (node (node (lf 1106053) (lf 1597492) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 105565330604086) (lf 15637749897) (lf 15637749897)) (node (lf 51133398278219) (lf 972858889278357524) (lf 51133398278219) (lf 51133398278219)) (lf 114852565098911132447113276)) (node (node (lf 11476787339) (lf 1135026965952036954) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 81370235961356) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990819) (lf 107758314094628) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 3691192343) (lf 1135026961187029016) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601568) (lf 1564764) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314358828) (lf 13154091076) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211601)) (node (node (lf 1269911) (lf 8855446054063609479208) (lf 1269911) (lf 1269911)) (node (lf 62128917192783) (lf 9002677715489687502856) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 127550328897596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080953530431176720))) (node (node (node (lf 1409359877) (lf 1080963977066709046) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 117660629778496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332555816989) (lf 134150351650836) (lf 53332555816989) (lf 53332555816989)) (lf 1007711)) (node (node (lf 5301985295) (lf 9297861653864642740240) (lf 5301985295) (lf 5301985295)) (node (lf 1581225) (lf 882786897200971796) (lf 1581225) (lf 1581225)) (node (lf 16443613413) (lf 118758396592166) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 10330573015638421438472) (lf 9297942725255005323292) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1630279) (lf 972885278027612228) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 13959397456) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 4362346513) (lf 8264979109117012951084) (lf 4362346513) (lf 4362346513)) (node (lf 1080987069898670224) (lf 114358336749576) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577880279) (lf 774708756574732316))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 15839109290) (lf 123159664394326) (lf 15839109290) (lf 15839109290)) (node (lf 1827031) (lf 7969939277134040809492) (lf 1827031) (lf 1827031)) (lf 8658067569)) (node (node (lf 114908697059465) (lf 9298140877041540218896) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227823600260169882) (lf 778276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 114360618450986) (lf 15503777959) (lf 15503777959)) (lf 3424565)) (node (node (lf 14698111115) (lf 8265006121918684200988) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 111057050501194) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 129757942218856) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457393)) (node (node (lf 1400995) (lf 9298140892434703007788) (lf 1400995) (lf 1400995)) (node (lf 7852499027) (lf 9002956938666584981512) (lf 7852499027) (lf 7852499027)) (lf 2007257) (lf 92369915904040))) (node (node (node (lf 22541666230281) (lf 963883583041880142) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031301390908245950482) (lf 9298239996915272777818) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 942187) (lf 753700) (lf 942187) (lf 942187)) (lf 3162371)) (node (node (lf 14161240211) (lf 963864884028997656) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 936853737262678058) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040960235) (lf 129754318340146) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 10738704532) (lf 7084324435803647606824) (lf 10738704532) (lf 10738704532)) (node (lf 15839396036) (lf 118753631895640) (lf 15839396036) (lf 15839396036)) (node (lf 1085498367919587536) (lf 972885277557686332) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506559)) (node (node (lf 127005875314855) (lf 1135009369000722484) (lf 127005875314855) (lf 127005875314855)) (node (lf 48934106587207) (lf 14093533196) (lf 48934106587207) (lf 48934106587207)) (lf 16980598971) (lf 11543085091)))) (node (node (node (node (lf 1597573) (lf 131952334995508) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 138550679928886) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357961242) (lf 93468420816916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606975724)) (node (node (lf 909820593553129611) (lf 1135039058432458864) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 65424633258023) (lf 107764957872140) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 1098992666072973348) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 12282159251) (lf 8855193845887406506012) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 15570108511) (lf 565315) (lf 565315)) (node (lf 15906726061) (lf 111063962566726) (lf 15906726061) (lf 15906726061)) (lf 3408215)) (node (node (lf 1237135) (lf 837764092583641132) (lf 1237135) (lf 1237135)) (node (lf 1513271053890756686) (lf 882780298319003656) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980549875) (lf 7969939303522319876164) (lf 16980549875) (lf 16980549875)) (lf 107213926793240))) (node (node (node (lf 2483134469) (lf 13087752250) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 138551351017536) (lf 59926403964965) (lf 59926403964965)) (node (lf 8389402717) (lf 9002812830075578630164) (lf 8389402717) (lf 8389402717)) (lf 2105583)) (node (node (lf 13892722831) (lf 94567664025616) (lf 13892722831) (lf 13892722831)) (node (lf 32439015923739) (lf 936853735786283028) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986815079) (lf 134151559610406) (lf 7986815079) (lf 7986815079)) (lf 3227943)) (node (node (lf 6107144219) (lf 1008892084880834588) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106338197510) (lf 1044942872669577284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 118761349382226) (lf 7584210991) (lf 7584210991)) (lf 3228003)) (node (node (lf 12953329821) (lf 7600923344060025405484) (lf 12953329821) (lf 12953329821)) (node (lf 120410953375891) (lf 127552476479496) (lf 120410953375891) (lf 120410953375891)) (lf 16577650871) (lf 864780749122306076))) (node (node (node (lf 13355786375) (lf 1135012670153392192) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 131956025983066) (lf 61026049810471) (lf 61026049810471)) (node (lf 106389051217826615441096736) (lf 9002983966861419020308) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 8657969217)) (node (node (lf 114358941237384) (lf 864776894657298456) (lf 114358941237384) (lf 114358941237384)) (node (lf 68723839311931) (lf 114355585286180) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282160193960349040680) (lf 127554758180906) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440955)) (node (node (lf 51129237020685) (lf 119857237147676) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698504331) (lf 1004418179583852624) (lf 14698504331) (lf 14698504331)) (node (lf 62129722695761) (lf 972875381952970802) (lf 62129722695761) (lf 62129722695761)) (lf 3277173)) (node (node (lf 88255274378863047984037892) (lf 1008901980485484590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7852417045) (lf 294924) (lf 7852417045) (lf 7852417045)) (lf 1908953) (lf 11274616867))) (node (node (node (lf 92918464454789) (lf 1080977171206242382) (lf 92918464454789) (lf 92918464454789)) (node (lf 1089973376620322978) (lf 74773166325768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925349) (lf 97860561813540) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 29139004497941) (lf 105557411659800) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570745373) (lf 778300) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943819) (lf 13959299132) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 778273) (lf 9297933724652820332584) (lf 778273) (lf 778273)) (node (lf 100949364644900102929432590) (lf 1062977062656868447) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 936857579513495612) (lf 7852679219) (lf 7852679219)) (lf 734172510832263184)) (node (node (lf 8486322024707362447522) (lf 1080969471201902644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9076798002144061571270) (lf 15838576652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846250171) (lf 963864889196724268)))) (node (node (node (node (lf 1597575) (lf 864791194952532022) (lf 1597575) (lf 1597575)) (node (lf 96218878664843) (lf 8265006138411358617658) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003407855771) (lf 108861583835156) (lf 138003407855771) (lf 138003407855771)) (lf 139105000128748)) (node (node (lf 9887652990688889487364) (lf 864770297587499024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388647) (lf 118753631862796) (lf 12282388647) (lf 12282388647)) (node (lf 7315693637) (lf 134148203970596) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 14429905047) (lf 7600833263271384809500) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 16375513183) (lf 1614019) (lf 1614019)) (node (lf 16980517101) (lf 115462277578826) (lf 16980517101) (lf 16980517101)) (lf 3178845)) (node (node (lf 1318945) (lf 981879282806980652) (lf 1318945) (lf 1318945)) (node (lf 14027448465) (lf 747672308961034248) (lf 14027448465) (lf 14027448465)) (node (lf 7986896983) (lf 9002983993249698086980) (lf 7986896983) (lf 7986896983)) (lf 1597464))) (node (node (node (lf 4630814725) (lf 981886984287633466) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 9298167925027583557696) (lf 33538124849165) (lf 33538124849165)) (node (lf 12839492374438441861148) (lf 81370034962452) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2056431)) (node (node (lf 13892706439) (lf 105562780467216) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 972858889748545556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 7453367402570055188518) (lf 16040927463) (lf 16040927463)) (lf 3309867)) (node (node (lf 6107389979) (lf 102265050841116) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 936857586962661446) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194343) (lf 134154512400466) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 15101075617) (lf 9298023798844391161900) (lf 15101075617) (lf 15101075617)) (node (lf 1089988771729391762) (lf 9002812823478508863496) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577798361) (lf 963859940924637212))) (node (node (node (lf 13355901063) (lf 14631067738) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 138554572243056) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622460577) (lf 936842186350477348) (lf 123709622460577) (lf 123709622460577)) (lf 17249050849)) (node (node (lf 3422773267) (lf 1134992876326060056) (lf 3422773267) (lf 3422773267)) (node (lf 33539064438813) (lf 127550328922148) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257833) (lf 1098971775351881770) (lf 15638257833) (lf 15638257833)) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 8043708243428550230044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906513099) (lf 1044949469739343952) (lf 15906513099) (lf 15906513099)) (node (lf 132507192107241) (lf 9002893911361545863218) (lf 132507192107241) (lf 132507192107241)) (lf 3219847)) (node (node (lf 30239724216359) (lf 119858445107246) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852466245) (lf 129749620129804) (lf 7852466245) (lf 7852466245)) (lf 8389615723) (lf 981877088682983464))) (node (node (node (lf 92368171745412) (lf 1008923975214694486) (lf 92368171745412) (lf 92368171745412)) (node (lf 33538661834789) (lf 882810539452432392) (lf 33538661834789) (lf 33538661834789)) (node (lf 1925351) (lf 107756703416356) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 85771907383428) (lf 1008911876090232856) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 13288333382) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 15570108476) (lf 15772246187) (lf 15772246187)) (lf 3162443)) (node (node (lf 188431) (lf 102265856147496) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 74770817318920) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1044949469739221052) (lf 16846332147) (lf 16846332147)) (lf 89619861766160)) (node (node (lf 1384489) (lf 15033172020) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 6174507020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732019293) (lf 1135001675037114412))))) (node (node (node (node (node (lf 90117) (lf 13087653934) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 1008926169741606964) (lf 11342766217) (lf 11342766217)) (node (lf 6510288921) (lf 81367887282196) (lf 6510288921) (lf 6510288921)) (lf 114852675792889672658419772)) (node (node (lf 5033271307) (lf 1080983768276009050) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 74773166784520) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925315) (lf 127550328635428) (lf 1925315) (lf 1925315)) (lf 3440913)) (node (node (lf 10470203524) (lf 16912449560) (lf 10470203524) (lf 10470203524)) (node (lf 1581121) (lf 14093639762) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 114362363281476) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457359)) (node (node (lf 1319055) (lf 131952670539816) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125265038) (lf 6567707497755597504520) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 118753430536252) (lf 16846315731) (lf 16846315731)) (lf 927831143100301328))) (node (node (node (lf 1597587) (lf 963870386754863158) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810658) (lf 138550948364346) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9224371956382669815962) (lf 9932865556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056863)) (node (node (lf 1140973575) (lf 85771570872336) (lf 1140973575) (lf 1140973575)) (node (lf 12953510057) (lf 9932890132) (lf 12953510057) (lf 12953510057)) (node (lf 15906709733) (lf 107763280150566) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 10330573015638421454868) (lf 783712100559470620) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1459221259480481796) (lf 936856481008582724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 134153975529546) (lf 15906676909) (lf 15906676909)) (lf 3440993)) (node (node (lf 2214797329) (lf 102266124582956) (lf 2214797329) (lf 2214797329)) (node (lf 15101206673) (lf 9127297032) (lf 15101206673) (lf 15101206673)) (node (lf 2023655) (lf 9002984000946279481426) (lf 2023655) (lf 2023655)) (lf 131952334995480))) (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (node (lf 1417386) (lf 131955220676686) (lf 1417386) (lf 1417386)) (node (lf 778319) (lf 882786896999645204) (lf 778319) (lf 778319)) (lf 1958111)) (node (node (lf 10035389081661512728588) (lf 131951059927056) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1126004372998078634) (lf 1099000914557960212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911015) (lf 107763548586026) (lf 16040911015) (lf 16040911015)) (lf 3440943)) (node (node (lf 12550627475) (lf 105563585773596) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 936859779543466058) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 15570108508) (lf 16040911055) (lf 16040911055)) (lf 3285391)) (node (node (lf 352291) (lf 138550008840236) (lf 352291) (lf 352291)) (node (lf 7852466259) (lf 882780299929878536) (lf 7852466259) (lf 7852466259)) (lf 2105589) (lf 1008913529384468508))) (node (node (node (lf 22541666164743) (lf 16107724912) (lf 22541666164743) (lf 22541666164743)) (node (lf 1071961176664227982) (lf 9298167937122211463254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9445746397715736690848) (lf 13959299108) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17248952545)) (node (node (lf 12013723795) (lf 1080956277062172696) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311925) (lf 12819185706) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742795) (lf 118759201898546) (lf 7315742795) (lf 7315742795)) (lf 3506497)) (node (node (lf 87971467575444) (lf 6420241649148895789096) (lf 87971467575444) (lf 87971467575444)) (node (lf 129756332376260) (lf 1044950569250971730) (lf 129756332376260) (lf 129756332376260)) (node (lf 141303419347153) (lf 891820483057057852) (lf 141303419347153) (lf 141303419347153)) (lf 3359103)) (node (node (lf 96218610196615) (lf 864793387331960884) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852498965) (lf 13153894412) (lf 7852498965) (lf 7852498965)) (lf 16980599027) (lf 819749701120606252)))) (node (node (node (node (lf 1138821) (lf 117658683621428) (lf 1138821) (lf 1138821)) (node (lf 127554691580040) (lf 117659958689846) (lf 127554691580040) (lf 127554691580040)) (node (lf 67626206978123) (lf 1098959680723779604) (lf 67626206978123) (lf 67626206978123)) (lf 114852675792886373586534460)) (node (node (lf 11476885643) (lf 1080987066810892384) (lf 11476885643) (lf 11476885643)) (node (lf 64324987297813) (lf 105014769303564) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929278100447367282850) (lf 1044942872669356068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 5838675991) (lf 1135030259721961496) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 778332) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104396091627) (lf 127556503011396) (lf 139104396091627) (lf 139104396091627)) (lf 3244369)) (node (node (lf 1269903) (lf 783720896652492844) (lf 1269903) (lf 1269903)) (node (lf 53331750412305) (lf 747672307484622856) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 134148203970620) (lf 2007157) (lf 2007157)) (lf 1134996725959720976))) (node (node (node (lf 2483101701) (lf 1135007172595253302) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (node (lf 8389369947) (lf 801722101559345172) (lf 8389369947) (lf 8389369947)) (lf 115457138689183988937637950)) (node (node (lf 9731956875) (lf 92368640737296) (lf 9731956875) (lf 9731956875)) (node (lf 12886393000) (lf 1004410478975811604) (lf 12886393000) (lf 12886393000)) (node (lf 15906676933) (lf 11140825126) (lf 15906676933) (lf 15906676933)) (lf 3309861)) (node (node (lf 1269787) (lf 837755296490618908) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 1004421477313478724) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211051) (lf 127557308317776) (lf 7584211051) (lf 7584211051)) (lf 3539297)) (node (node (lf 6509830161) (lf 8855274919476792344620) (lf 6509830161) (lf 6509830161)) (node (lf 6107619411) (lf 115457848393736) (lf 6107619411) (lf 6107619411)) (lf 16577880247) (lf 89620667072540))) (node (node (node (lf 9597689991) (lf 981890282822516800) (lf 9597689991) (lf 9597689991)) (node (lf 1933485) (lf 131955757547606) (lf 1933485) (lf 1933485)) (node (lf 1827023) (lf 945837291782946836) (lf 1827023) (lf 1827023)) (lf 8658067553)) (node (node (lf 114909770817673) (lf 9298167898639304491024) (lf 114909770817673) (lf 114909770817673)) (node (lf 35738222026805) (lf 107758515421220) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076870068535266164902) (lf 115460130095146) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 14698373275) (lf 8855301932278463594524) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 1044946171204460618) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 134155988795496) (lf 1974385) (lf 1974385)) (lf 3482023)) (node (node (lf 1466531) (lf 9298167914032467279916) (lf 1466531) (lf 1466531)) (node (lf 6241804309) (lf 1098953083654471688) (lf 6241804309) (lf 6241804309)) (lf 17248887001) (lf 819747502097350696))) (node (node (node (lf 9740061023700435124228) (lf 981897979403911246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213631667) (lf 9298240000213807661152) (lf 133603213631667) (lf 133603213631667)) (node (lf 942115) (lf 15570108452) (lf 942115) (lf 942115)) (lf 3187075)) (node (node (lf 14161436819) (lf 1008900880973791256) (lf 14161436819) (lf 14161436819)) (node (lf 33538661785629) (lf 93464864456746) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846266603) (lf 134152364916786) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 270363) (lf 94569274638376) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 1044953867785855064) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 107758314094652) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539327)) (node (node (lf 127004935774343) (lf 12885426228) (lf 127004935774343) (lf 127004935774343)) (node (lf 103367511432038939215151126) (lf 14496235532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846315739) (lf 11544059948)))) (node (node (node (node (lf 1138823) (lf 131954482479156) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 105565599039546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 104576584825608357357895706) (lf 97866467393556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606975724)) (node (node (lf 15944059559947) (lf 1135039060579942512) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633159703) (lf 107758515421196) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 115454895603748) (lf 7047258181) (lf 7047258181)) (lf 3375389)) (node (node (lf 14429642899) (lf 774704901304713244) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 15839256684) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 114362497499206) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)) (node (node (lf 1564823) (lf 864785690750517292) (lf 1564823) (lf 1564823)) (node (lf 1513262256791076880) (lf 1098953083654012936) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980549861) (lf 945863680062013508) (lf 16980549861) (lf 16980549861)) (lf 100066497314840))) (node (node (node (lf 4630618117) (lf 927843788759089210) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898317) (lf 8265105220901695832128) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510321693) (lf 882786895388966932) (lf 6510321693) (lf 6510321693)) (lf 2105567)) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 936830092729516052) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274567) (lf 801731997163995174) (lf 7047274567) (lf 7047274567)) (lf 3309863)) (node (node (lf 3959644179) (lf 1134992876326256668) (lf 3959644179) (lf 3959644179)) (node (lf 12027736550504384708614) (lf 1062957271447494724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927727) (lf 14093615186) (lf 7449927727) (lf 7449927727)) (lf 3309923)) (node (node (lf 15100813469) (lf 8043645201829859950636) (lf 15100813469) (lf 15100813469)) (node (lf 133605092909203) (lf 129751499767816) (lf 133605092909203) (lf 133605092909203)) (lf 16577896681) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 138553095848026) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 106390194929471084095537184) (lf 11140382756) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8657838145)) (node (node (lf 114359947894926) (lf 10469212184) (lf 114359947894926) (lf 114359947894926)) (node (lf 33539064504365) (lf 115455096930340) (lf 33539064504365) (lf 33539064504365)) (node (lf 1621353597059760168) (lf 129753781469226) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3473723)) (node (node (lf 51131384569877) (lf 123155772080156) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 972891875097378896) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 1044932977064640562) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3252619)) (node (node (lf 88255274414891845003001860) (lf 102266258800686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241853509) (lf 4026826764) (lf 6241853509) (lf 6241853509)) (lf 1153056760913527000) (lf 11275624488))) (node (node (node (lf 756683911430455428) (lf 1135020366734786638) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089971177395601554) (lf 860280996443275272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990885) (lf 936846584397053988) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 1946361877) (lf 426008) (lf 1946361877) (lf 1946361877)) (node (lf 532543) (lf 13154902084) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 14093533244) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 221207) (lf 95668786282536) (lf 221207) (lf 221207)) (node (lf 114912858300615) (lf 74769206706184) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896947) (lf 972886377069330492) (lf 7986896947) (lf 7986896947)) (lf 878287698908119056)) (node (node (lf 8486285992611741450374) (lf 1135012667535654964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191327264458147414166) (lf 16375513100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846119099) (lf 981879287706239020)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 8855301948771138011194) (lf 129204361732267) (lf 129204361732267)) (node (lf 1126021967331868874) (lf 111060607123476) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 140754468897004)) (node (node (lf 9887652997286160605194) (lf 9663873040) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12282388631) (lf 6376095756) (lf 12282388631) (lf 12282388631)) (node (lf 7315693605) (lf 1099005860212703268) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 963870385950048390) (lf 8043555121041219354652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 891820491177246788) (lf 1630403) (lf 1630403)) (node (lf 139104396091565) (lf 118760812511306) (lf 139104396091565) (lf 139104396091565)) (lf 3342685)) (node (node (lf 2214830105) (lf 1008900880973856812) (lf 2214830105) (lf 2214830105)) (node (lf 132506252353743) (lf 9002758780282980319240) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986896951) (lf 1098986069003305028) (lf 7986896951) (lf 7986896951)) (lf 117658683621400))) (node (node (node (lf 10000343173) (lf 1008908582051905594) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 9298239982621621616704) (lf 59927477723173) (lf 59927477723173)) (node (lf 1826911) (lf 1044916484390223892) (lf 1826911) (lf 1826911)) (lf 2056415)) (node (node (lf 13892968591) (lf 8265006115321614434320) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 81370236551188) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 7674728331454972461094) (lf 16577798375) (lf 16577798375)) (lf 3326251)) (node (node (lf 10537361555) (lf 7600896313666168111132) (lf 10537361555) (lf 10537361555)) (node (lf 963883583311200390) (lf 936857580520210502) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194319) (lf 14496268376) (lf 16175194319) (lf 16175194319)) (lf 3309929)) (node (node (lf 1008911880453062800) (lf 113261241024556) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1089990970752647314) (lf 936823494652952584) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2023657) (lf 963877533110681628))) (node (node (node (lf 13356032135) (lf 14631329882) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 8265105228598277226574) (lf 131403384971407) (lf 131403384971407)) (node (lf 1153045214564909264) (lf 11945787428) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 17249050817)) (node (node (lf 10134659219) (lf 774711497837576216) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 129749620613156) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175145189) (lf 11945869362) (lf 16175145189) (lf 16175145189)) (lf 3375425)) (node (node (lf 85837127663780156267462668) (lf 8265069172313467502620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15906463941) (lf 1062963868517261392) (lf 15906463941) (lf 15906463941)) (node (lf 132507192107217) (lf 9002947954557074407474) (lf 132507192107217) (lf 132507192107217)) (lf 3375485)) (node (node (lf 56628540203047) (lf 123156980039726) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973254165) (lf 11140382732) (lf 5973254165) (lf 5973254165)) (lf 8389615707) (lf 1008898686447255592))) (node (node (node (lf 92368641532038) (lf 1008923977362178134) (lf 92368641532038) (lf 92368641532038)) (node (lf 33538661834773) (lf 882780300131205128) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990887) (lf 108856349261860) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 85771907383428) (lf 13825064984) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581247) (lf 13557555274) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 15838576700) (lf 1941613) (lf 1941613)) (lf 3195211)) (node (node (lf 778255) (lf 105564391079976) (lf 778255) (lf 778255)) (node (lf 131405532684431) (lf 882780298318807048) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 1098992666072973372) (lf 16443662547) (lf 16443662547)) (lf 837759150552727568)) (node (node (lf 22542605918217) (lf 16107044916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777753) (lf 114355383959564) (lf 1777753) (lf 1777753)) (lf 68727329366109) (lf 878301994572759086))))) (node (node (node (node (node (lf 90119) (lf 963877534318641198) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 1080987063388209204) (lf 15637749927) (lf 15637749927)) (node (lf 15101272279) (lf 882786895388770324) (lf 15101272279) (lf 15101272279)) (lf 114852675792889672658288700)) (node (node (lf 2885902347) (lf 1080983770423492698) (lf 2885902347) (lf 2885902347)) (node (lf 33538661720085) (lf 1044909887320743944) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925283) (lf 134148203708452) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 1237015) (lf 1008923970718318616) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702560) (lf 14497079384) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13429788193594314407980) (lf 115461874925636) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490127)) (node (node (lf 1564833) (lf 138549740404776) (lf 1564833) (lf 1564833)) (node (lf 8781650092016033906830) (lf 7231790284410349322248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1044953867785797692) (lf 16846315699) (lf 16846315699)) (lf 981874338628845584))) (node (node (node (lf 7158066364012550996100) (lf 981884785264377910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 8265123232001670463546) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510321755) (lf 127553281785876) (lf 6510321755) (lf 6510321755)) (lf 1007735)) (node (node (lf 3154255887) (lf 8043483056850111528976) (lf 3154255887) (lf 3154255887)) (node (lf 1581239) (lf 14966489108) (lf 1581239) (lf 1581239)) (node (lf 16443580645) (lf 108862791794726) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 10330573011789929414664) (lf 95667980976156) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15369543813) (lf 945863680263340100) (lf 15369543813) (lf 15369543813)) (node (lf 16980484269) (lf 115462680232016) (lf 16980484269) (lf 16980484269)) (lf 3473761)) (node (node (lf 4362346521) (lf 7600896322462261133356) (lf 4362346521) (lf 4362346521)) (node (lf 16174948497) (lf 107761266884616) (lf 16174948497) (lf 16174948497)) (node (lf 2023639) (lf 1098993765584699474) (lf 2023639) (lf 2023639)) (lf 138549404860440))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (node (lf 15839109290) (lf 138552290541646) (lf 15839109290) (lf 15839109290)) (node (lf 1843423) (lf 9002893894868871446548) (lf 1843423) (lf 1843423)) (lf 1958079)) (node (node (lf 10035389081661512728584) (lf 138548129792016) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1126004372998078618) (lf 516132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781959) (lf 108863060230186) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 14698111123) (lf 7600923335263932383260) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 945866978798223434) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 15838576732) (lf 16040911023) (lf 16040911023)) (lf 3375473)) (node (node (lf 417827) (lf 8265105209906579554348) (lf 417827) (lf 417827)) (node (lf 5973368853) (lf 9002893888271801679880) (lf 5973368853) (lf 5973368853)) (lf 16443580633) (lf 1134996726765027356))) (node (node (node (lf 13745036271621) (lf 16912769148) (lf 13745036271621) (lf 13745036271621)) (node (lf 8781505959233624260750) (lf 8855446081551400173658) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876645) (lf 14093533220) (lf 876645) (lf 876645)) (lf 17248952513)) (node (node (lf 14161207443) (lf 94561490010136) (lf 14161207443) (lf 14161207443)) (node (lf 35738221912093) (lf 882810541734133802) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742763) (lf 11946131506) (lf 7315742763) (lf 7315742763)) (lf 3522881)) (node (node (lf 10738704538) (lf 774711498374479912) (lf 10738704538) (lf 10738704538)) (node (lf 15839396042) (lf 1062964968028889170) (lf 15839396042) (lf 15839396042)) (node (lf 9445818464107210014928) (lf 936856480001851452) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3383707)) (node (node (lf 127005338443943) (lf 12482723892) (lf 127005338443943) (lf 127005338443943)) (node (lf 7852302357) (lf 13556596748) (lf 7852302357) (lf 7852302357)) (lf 16980599019) (lf 837764099630121004)))) (node (node (node (node (lf 1204357) (lf 123156241842228) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 51133398212635) (lf 91269397528596) (lf 51133398212635) (lf 51133398212635)) (lf 139105067245805)) (node (node (lf 13624369291) (lf 1135030262339436640) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950764670996) (lf 1564684) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1876069) (lf 1062957271447273508) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 3691175955) (lf 92369446043676) (lf 3691175955) (lf 3691175955)) (node (lf 1441222253865320480) (lf 1826908) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175177963) (lf 129755526299716) (lf 16175177963) (lf 16175177963)) (lf 3293521)) (node (node (lf 1564827) (lf 95669054717996) (lf 1564827) (lf 1564827)) (node (lf 62127843434513) (lf 9127100424) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566517) (lf 1099005860212703292) (lf 8389566517) (lf 8389566517)) (lf 89620666875928))) (node (node (node (lf 4630585349) (lf 864793393975787578) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 123158187999296) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241869853) (lf 7969795161945964691476) (lf 6241869853) (lf 6241869853)) (lf 2105595)) (node (node (lf 9731956871) (lf 774698304234946576) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 891794096455729172) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 127554489745446) (lf 16443547845) (lf 16443547845)) (lf 3326245)) (node (node (lf 1946378259) (lf 864776894657495068) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504854511682) (lf 107764958068804) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211047) (lf 129756331606096) (lf 7584211047) (lf 7584211047)) (lf 3162467)) (node (node (lf 6510092321) (lf 9297996777246626889772) (lf 6510092321) (lf 6510092321)) (node (lf 63227757748243) (lf 118756383326216) (lf 63227757748243) (lf 63227757748243)) (lf 16577781975) (lf 819744752848519196))) (node (node (node (lf 10134560903) (lf 1008911880586788928) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (node (lf 1843297) (lf 9002956945263654748180) (lf 1843297) (lf 1843297)) (lf 8658067521)) (node (node (lf 87970662170760) (lf 774704900767711256) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738222026797) (lf 108858027065380) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908841) (lf 118758665027626) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 945870283775557712) (lf 14698537163) (lf 14698537163)) (node (lf 62129856946281) (lf 134156257230956) (lf 62129856946281) (lf 62129856946281)) (lf 3506545)) (node (node (lf 29140078370853) (lf 864786790262145070) (lf 29140078370853) (lf 29140078370853)) (node (lf 7852417093) (lf 9932275724) (lf 7852417093) (lf 7852417093)) (lf 2105577) (lf 837761900606865448))) (node (node (node (lf 9740061028098481635332) (lf 1008919577168183374) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133603213598867) (lf 105013293342740) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 15838576676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 1220629) (lf 95661001654296) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 12819251250) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726091) (lf 13153894460) (lf 15906726091) (lf 15906726091)) (lf 3227973)) (node (node (lf 270359) (lf 7895981175048344272936) (lf 270359) (lf 270359)) (node (lf 44535523139655) (lf 127550328922204) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804368) (lf 1044942872669356092) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 10939293720)) (node (node (lf 127005875364007) (lf 963875879145439284) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441748167) (lf 753676) (lf 119311441748167) (lf 119311441748167)) (lf 16846315707) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 138549404860468) (lf 1204359) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 7600923351756606799930) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407855819) (lf 9932603412) (lf 138003407855819) (lf 138003407855819)) (lf 140754468946164)) (node (node (lf 15944059559941) (lf 702640708586242064) (lf 15944059559941) (lf 15944059559941)) (node (lf 11437512784544503578646) (lf 108858027065356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047258149) (lf 1098993765584617508) (lf 7047258149) (lf 7047258149)) (lf 3391773)) (node (node (lf 12282159239) (lf 7084324429206577840156) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 15838576735) (lf 614467) (lf 614467)) (node (lf 16175177957) (lf 118760544075846) (lf 16175177957) (lf 16175177957)) (lf 3391835)) (node (node (lf 1564815) (lf 11543150636) (lf 1564815) (lf 1564815)) (node (lf 15101206735) (lf 91268592222216) (lf 15101206735) (lf 15101206735)) (node (lf 138554908754148) (lf 9002956971651933814852) (lf 138554908754148) (lf 138554908754148)) (lf 102265520603160))) (node (node (node (lf 2483200005) (lf 927848738104918074) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 8265123235300205346880) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725987057693) (lf 936830091722719252) (lf 68725987057693) (lf 68725987057693)) (lf 2105535)) (node (node (lf 13892706443) (lf 864770297587728400) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665770) (lf 945837291984273428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274535) (lf 972868784883204134) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 6107127827) (lf 100066027552796) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821735768159698950) (lf 1099000917779185732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 127557442535506) (lf 7449731119) (lf 7449731119)) (lf 3342691)) (node (node (lf 12953329809) (lf 8265006130714777223212) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970954113218) (lf 134149546344456) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577896665) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 131956428636256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 106390194929471084095471648) (lf 91263491948580) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2105597)) (node (node (lf 114359947894920) (lf 981870486713761816) (lf 114359947894920) (lf 114359947894920)) (node (lf 33539064504349) (lf 118753631862820) (lf 33539064504349) (lf 33539064504349)) (node (lf 1621357445551783976) (lf 801734196187250730) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3506491)) (node (node (lf 51131384569869) (lf 131951865233436) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058124478159274122) (lf 114362027835472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 1062947375842558002) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251)) (node (node (lf 88255274414894044026257412) (lf 105564793733166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7852499033) (lf 107756703219724) (lf 7852499033) (lf 7852499033)) (lf 2056315) (lf 11274838056))) (node (node (node (lf 79174032212100) (lf 1135020368882270286) (lf 79174032212100) (lf 79174032212100)) (node (lf 1089973376418857106) (lf 12818907144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876163) (lf 972875381952888868) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 3556974613) (lf 123151745187864) (lf 3556974613) (lf 3556974613)) (node (lf 516155) (lf 13154115652) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 14496235580) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 221199) (lf 11274715176) (lf 221199) (lf 221199)) (node (lf 131405666967755) (lf 765686706262343688) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255332403) (lf 108857825738812) (lf 8255332403) (lf 8255332403)) (lf 756694357259911184)) (node (node (lf 8486322021408760414342) (lf 13825065012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571222) (lf 107756703416332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298289549712696230074) (lf 1008900885470511148)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (node (lf 102815948431499) (lf 9298023806540972556346) (lf 102815948431499) (lf 102815948431499)) (node (lf 999919527894007962) (lf 114359142055956) (lf 999919527894007962) (lf 999919527894007962)) (lf 1056891)) (node (node (lf 9887652997285959254020) (lf 1008885487810838544) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16577388723) (lf 127550328922124) (lf 16577388723) (lf 16577388723)) (node (lf 7852564549) (lf 1099008059235991588) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 48929945329673) (lf 8264916049926136627228) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 891820484734795844) (lf 1663171) (lf 1663171)) (node (lf 16175177901) (lf 13556744266) (lf 16175177901) (lf 16175177901)) (lf 3318163)) (node (node (lf 2214830097) (lf 1135001672419278892) (lf 2214830097) (lf 2214830097)) (node (lf 123709085573265) (lf 93467615510536) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986798647) (lf 9003056050843736145988) (lf 7986798647) (lf 7986798647)) (lf 117660831105048))) (node (node (node (lf 13221568645) (lf 1080966176089964602) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 117661569302606) (lf 59926403915789) (lf 59926403915789)) (node (lf 794719) (lf 1098959680723976212) (lf 794719) (lf 794719)) (lf 2056383)) (node (node (lf 1187857) (lf 113259361976336) (lf 1187857) (lf 1187857)) (node (lf 138001260109995) (lf 122605479362580) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257863) (lf 8560199068592405823526) (lf 15638257863) (lf 15638257863)) (lf 3375405)) (node (node (lf 10537361547) (lf 8264979100320919928860) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177349128326) (lf 108858027245638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 127557845188696) (lf 16175194287) (lf 16175194287)) (lf 3178861)) (node (node (lf 1335331) (lf 117659287601196) (lf 1335331) (lf 1335331)) (node (lf 8929206034056095482002) (lf 972852292208787464) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023641) (lf 981874339434151964))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 9298167932724164952142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1013431976446263456) (lf 491556) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 2105585)) (node (node (lf 10403094675) (lf 11274616856) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 12819152934) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241449) (lf 107764085456946) (lf 15638241449) (lf 15638241449)) (lf 3408193)) (node (node (lf 85837127663781805736230924) (lf 8265105201110486532124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906513093) (lf 1099000918584492112) (lf 15906513093) (lf 15906513093)) (node (lf 132507192074449) (lf 8560262125584258891826) (lf 132507192074449) (lf 132507192074449)) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 138550143057966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852466197) (lf 11408850956) (lf 7852466197) (lf 7852466197)) (lf 8389615675) (lf 1080956280485314600))) (node (node (node (lf 92368641532036) (lf 1080981569252753494) (lf 92368641532036) (lf 92368641532036)) (node (lf 64325524299827) (lf 909801897895477256) (lf 64325524299827) (lf 64325524299827)) (node (lf 1892547) (lf 114354578489380) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 10470203538) (lf 14362001432) (lf 10470203538) (lf 10470203538)) (node (lf 1564859) (lf 13556768842) (lf 1564859) (lf 1564859)) (node (lf 68727060930667) (lf 16375513148) (lf 68727060930667) (lf 68727060930667)) (lf 3293515)) (node (node (lf 86441664369572614215221262) (lf 113260972589096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092566125297862) (lf 74772964802568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 972892974139195452) (lf 16443662515) (lf 16443662515)) (lf 864780748316999696)) (node (node (lf 57727112241189) (lf 16912449588) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510288983) (lf 1062977062656868364) (lf 6510288983) (lf 6510288983)) (lf 68727329366077) (lf 11677319203))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102265520603188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1135030259721961524) (lf 128104447402121) (lf 128104447402121)) (node (lf 15034163414) (lf 945837291111481364) (lf 15034163414) (lf 15034163414)) (lf 114852675792889672121417788)) (node (node (lf 5033517067) (lf 1135026963804553306) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299813) (lf 1062924286098661384) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990851) (lf 945863679390810148) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 1677910023) (lf 1008926169741606936) (lf 1677910023) (lf 1677910023)) (node (lf 1441222253865320508) (lf 14496292952) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13429788191944845590572) (lf 118760409858116) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178833)) (node (node (lf 1826977) (lf 8265105207707556298792) (lf 1826977) (lf 1826977)) (node (lf 1712209) (lf 7748299118475156291592) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 1098997064119550012) (lf 16309182643) (lf 16309182643)) (lf 1008895936393117712))) (node (node (node (lf 872488965) (lf 1008906383028650038) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 113262583201856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68725987057755) (lf 129752305074196) (lf 68725987057755) (lf 68725987057755)) (lf 1007727)) (node (node (lf 5301739535) (lf 8264843985735028801552) (lf 5301739535) (lf 5301739535)) (node (lf 1499305) (lf 882810540257738772) (lf 1499305) (lf 1499305)) (node (lf 15638241477) (lf 114360350015526) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 10330573015638421454856) (lf 7600842270470639566876) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 125357547602052) (lf 1004418178778546244) (lf 125357547602052) (lf 125357547602052)) (node (lf 9298240007368016167084) (lf 118761215164496) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490145)) (node (node (lf 6509830169) (lf 8043618180232095678508) (lf 6509830169) (lf 6509830169)) (node (lf 132506252353681) (lf 111059801817096) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023607) (lf 1098997064119582808) (lf 2023607) (lf 2023607)) (lf 756694358065217564))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (node (lf 15839109290) (lf 119861129461846) (lf 15839109290) (lf 15839109290)) (node (lf 1827035) (lf 936830092528189460) (lf 1827035) (lf 1827035)) (lf 9445859000902036996286)) (node (node (lf 10035389081661512712200) (lf 8265123208911926280208) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1126004372998013082) (lf 1564708) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781927) (lf 111062083518506) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 12550627467) (lf 8043645193033766928412) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 972888576562495562) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 16375513180) (lf 16040714415) (lf 16040714415)) (lf 3408241)) (node (node (lf 1368227) (lf 8265123224305089069100) (lf 1368227) (lf 1368227)) (node (lf 6241804357) (lf 945830694713180168) (lf 6241804357) (lf 6241804357)) (lf 2007273) (lf 774711505823563816))) (node (node (node (lf 22541129293829) (lf 16913031292) (lf 22541129293829) (lf 22541129293829)) (node (lf 32439284441139) (lf 9298167939321234718810) (lf 32439284441139) (lf 32439284441139)) (node (lf 876647) (lf 14496235556) (lf 876647) (lf 876647)) (lf 17248821441)) (node (node (lf 12013756563) (lf 11543085080) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311917) (lf 891817740988891178) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181262891) (lf 127555295051826) (lf 7181262891) (lf 7181262891)) (lf 3547567)) (node (node (lf 10537353364) (lf 6715389554328785485864) (lf 10537353364) (lf 10537353364)) (node (lf 15839346884) (lf 1099000918718709842) (lf 15839346884) (lf 15839346884)) (node (lf 1153054011731837160) (lf 945863679390810172) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408255)) (node (node (lf 100616656707719) (lf 1008908577555300404) (lf 100616656707719) (lf 100616656707719)) (node (lf 1761367) (lf 13959299084) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 864785697394393132)))) (node (node (node (node (lf 1335429) (lf 123158389325876) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 131953610063926) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626072694811) (lf 747678906030800916) (lf 67626072694811) (lf 67626072694811)) (lf 141304224719085)) (node (node (lf 13624500363) (lf 1135030264486920288) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 778252) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315726437) (lf 1098986069003108388) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 5838921751) (lf 8264898035527627112476) (lf 5838921751) (lf 5838921751)) (node (lf 140750441922720) (lf 15570821224) (lf 140750441922720) (lf 140750441922720)) (node (lf 16980484331) (lf 134153572876356) (lf 16980484331) (lf 16980484331)) (lf 3359063)) (node (node (lf 1826971) (lf 819749693805723692) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 801715503818375176) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936101522781798452) (lf 7453376426261984362564) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 94568939094040))) (node (node (node (lf 1409392645) (lf 12483584058) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 131954281152576) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725718605853) (lf 8560090972305744085012) (lf 68725718605853) (lf 68725718605853)) (lf 2105591)) (node (node (lf 11745239183) (lf 7084324422609508073488) (lf 11745239183) (lf 11745239183)) (node (lf 33539064487979) (lf 909808494965243924) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 129753513033766) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 3959660571) (lf 10469408796) (lf 3959660571) (lf 3959660571)) (node (lf 12027664488512300269574) (lf 107758515617860) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211023) (lf 134154378182736) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 10805813393) (lf 105564659515436) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 9127559176) (lf 133605361377491) (lf 133605361377491)) (lf 16577781943) (lf 837759151358033948))) (node (node (node (lf 11208302727) (lf 1080969474624847936) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 123159932829786) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555800657) (lf 972858889547218964) (lf 53332555800657) (lf 53332555800657)) (lf 8657969249)) (node (node (lf 936836693155233928) (lf 783712100156669976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026781) (lf 111057050353700) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621357445551800420) (lf 11409260586) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391803)) (node (node (lf 33537050976269) (lf 113260167282716) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893197963) (lf 945870277333106768) (lf 13893197963) (lf 13893197963)) (node (lf 70926084186217) (lf 882803388063383602) (lf 70926084186217) (lf 70926084186217)) (lf 3539313)) (node (node (lf 88255274414894044227608610) (lf 11677368366) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5570600981) (lf 936830091722391564) (lf 5570600981) (lf 5570600981)) (lf 2105561) (lf 864783498371137576))) (node (node (node (lf 92918464454791) (lf 1008919579315667022) (lf 92918464454791) (lf 92918464454791)) (node (lf 837769598262853778) (lf 666607518017028104) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892581) (lf 16375513124) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 29139004465171) (lf 11677319192) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723570810909) (lf 1564732) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726059) (lf 13288128572) (lf 15906726059) (lf 15906726059)) (lf 3293509)) (node (node (lf 270351) (lf 8264916056523206393896) (lf 270351) (lf 270351)) (node (lf 100949364644900102929465358) (lf 129749620613212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011597586640) (lf 1098986069003108412) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 92369916026920)) (node (node (lf 6715398561535624495238) (lf 1008911876090232884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 135804250415315) (lf 15570108428) (lf 135804250415315) (lf 135804250415315)) (lf 16846250203) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 837769597188259894) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 8043645209526441345082) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410684874907) (lf 107762072190996) (lf 120410684874907) (lf 120410684874907)) (lf 140754468946156)) (node (node (lf 24740957921293) (lf 79168327057424) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544503480342) (lf 115455096930316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852630117) (lf 1098997064119549988) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 14429642887) (lf 94568469331996) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 16376127604) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 129755660517446) (lf 132507057823917) (lf 132507057823917)) (lf 3490139)) (node (node (lf 8191210140627507527822) (lf 963864884029063212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16174948559) (lf 6567788562548890320904) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 972885277826285636) (lf 2023543) (lf 2023543)) (lf 1335320))) (node (node (node (lf 4630683653) (lf 963872585778118714) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 9298140903429819285568) (lf 59926403964941) (lf 59926403964941)) (node (lf 8389369885) (lf 972858889278554132) (lf 8389369885) (lf 8389369885)) (lf 2056439)) (node (node (lf 11745222791) (lf 9664102416) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 1004418175557320724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 91265639612454) (lf 6912794663) (lf 6912794663)) (lf 3244331)) (node (node (lf 6107127819) (lf 7084387479601361141788) (lf 6107127819) (lf 6107127819)) (node (lf 127008023109831) (lf 909835982755938374) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 129756465823826) (lf 16175194347) (lf 16175194347)) (lf 3178857)) (node (node (lf 15100813457) (lf 8855301941074556616748) (lf 15100813457) (lf 15100813457)) (node (lf 981902380672499858) (lf 801715504489578504) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023669) (lf 927831143905607708))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 138553498501216) (lf 96218744414351) (lf 96218744414351)) (node (lf 106390194929471083827036192) (lf 11408850980) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 17249050865)) (node (node (lf 3422724115) (lf 1008892084880637976) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860085) (lf 6376095780) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175145191) (lf 882798990016872490) (lf 16175145191) (lf 16175145191)) (lf 3522875)) (node (node (lf 85837127663781805736280084) (lf 138548935098396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027415749) (lf 114355585384528) (lf 14027415749) (lf 14027415749)) (node (lf 13577380161132323209296) (lf 1098976173398392882) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3187075)) (node (node (lf 1368103) (lf 113261375242286) (lf 1368103) (lf 1368103)) (node (lf 6241853461) (lf 127550328438796) (lf 6241853461) (lf 6241853461)) (lf 8389615731) (lf 13087604776))) (node (node (node (lf 756683911430455428) (lf 981902377450422358) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8929061901273685835922) (lf 105012487749640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 1098976173398310948) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 3557007381) (lf 12885426200) (lf 3557007381) (lf 3557007381)) (node (lf 516151) (lf 13289119814) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 753724) (lf 16846250155) (lf 16846250155)) (lf 3293511)) (node (node (lf 778267) (lf 100066832859176) (lf 778267) (lf 778267)) (node (lf 131405666967751) (lf 9126903816) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 114355383959612) (lf 16577896691) (lf 16577896691)) (lf 774708755769425936)) (node (node (lf 8486322024707295297670) (lf 14630469684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061472918) (lf 114354578489356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701) (lf 1080958479508570156)))) (node (node (node (node (lf 1597579) (lf 927841589735833654) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 123157785346106) (lf 102816082649227) (lf 102816082649227)) (node (lf 1126021967331868826) (lf 115458653700116) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1056887)) (node (node (lf 9887652997286160605188) (lf 702640710196887568) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16577388711) (lf 81370236092436) (lf 16577388711) (lf 16577388711)) (node (lf 7852564517) (lf 765703200144965670) (lf 7852564517) (lf 7852564517)) (lf 3440927)) (node (node (lf 10330320810210796666888) (lf 8855211860285916020764) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728707) (lf 909834889686761540) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 127556905664586) (lf 16980484325) (lf 16980484325)) (lf 3375457)) (node (node (lf 4362346525) (lf 100067101294636) (lf 4362346525) (lf 4362346525)) (node (lf 132505178595473) (lf 765686707470549000) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986667575) (lf 9003074065242245660740) (lf 7986667575) (lf 7986667575)) (lf 119857706909720))) (node (node (node (lf 13221666949) (lf 1080971125435793466) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 119860592590926) (lf 59927477723149) (lf 59927477723149)) (node (lf 778331) (lf 7748515297854340235284) (lf 778331) (lf 778331)) (lf 2023663)) (node (node (lf 44531361882121) (lf 119856431841296) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109979) (lf 1044916484390510612) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257831) (lf 8560226090190170095654) (lf 15638257831) (lf 15638257831)) (lf 3457325)) (node (node (lf 12550643867) (lf 8855274910680699322396) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575395639430) (lf 1044943972181205062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943823) (lf 129756868477016) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 303139) (lf 123156845821996) (lf 303139) (lf 303139)) (node (lf 6241853523) (lf 74772965195784) (lf 6241853523) (lf 6241853523)) (lf 17248985321) (lf 981891931620196380))) (node (node (node (lf 13745036271623) (lf 15033983072) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260774) (lf 8265123247394833252438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1153045214564909216) (lf 13153894436) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 2105569)) (node (node (lf 12013707411) (lf 963862685005709336) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977645) (lf 882796792805621798) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175145129) (lf 111062620389426) (lf 16175145129) (lf 16175145129)) (lf 3440961)) (node (node (lf 87971467575444) (lf 8855446047466539712540) (lf 87971467575444) (lf 87971467575444)) (node (lf 129756332376260) (lf 1004421478253002834) (lf 129756332376260) (lf 129756332376260)) (node (lf 141303419347177) (lf 9002983983354093436978) (lf 141303419347177) (lf 141303419347177)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 8265069182209072152622) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852499013) (lf 93462515236876) (lf 7852499013) (lf 7852499013)) (lf 8255332411) (lf 1134999476013858856))) (node (node (node (lf 1138699) (lf 1135024764781297750) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 936823495659749384) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892515) (lf 118753161871396) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 10000416900) (lf 15033171992) (lf 10000416900) (lf 10000416900)) (node (lf 1564855) (lf 13960208464) (lf 1564855) (lf 1564855)) (node (lf 68727060930661) (lf 108864805060676) (lf 68727060930661) (lf 68727060930661)) (lf 3342667)) (node (node (lf 1319067) (lf 119858042454056) (lf 1319067) (lf 1319067)) (node (lf 8191291231262545068174) (lf 666607514057605128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 115454895603772) (lf 16577880275) (lf 16577880275)) (lf 10939924496)) (node (node (lf 57727112241161) (lf 1008919572671742004) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973401625) (lf 9932406804) (lf 5973401625) (lf 5973401625)) (lf 68727329235005) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p23102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39d2734c2fd1cd10c9e18c832681fb111c07e4e5f838e397a72ac2fd1ca9398618f8e609c5713247154e39835638e2709c6531c2538f60da8e3c9c5f161c7174deb893637aa746c1b308bd37c60288df09c230bd47084e0586263812081c30102053a2e2538dce9bbf0bf46ef425f8602097a132c30104c90e16225838484430724110422583920892111c1c90445106e223841a86ab0c741aa4dbb839636ea1bfc44b06fd0df6225837c8707112c1c142a185fe0a821dac31f07690b2617e82c885870bf416142c185fa0b020fac1c703e907c60e381f083ef071c0fb42278392089a137c1cb04dd09ce0e58272877b0c7c1de43b7863e0eda0f7c1c703dd0cfe18d833e87f311241fc43f788920fda1fac44907e936f617e8dbc84ef072c13b4271839609c213ac1cb04e908a60e48228867b0c6c19e433986360ce219dc31b06750eee18f83ba87e311241f843f388920fca211c4470845107e223841e883b111c20e4421888e108222ec44508b9116e222845a88c311142304e5d863e3972722c1c91c893a260d88e3a8b7f11242df4e0983963822743c53d0ad93a160918e838e461a3e3aa868e9d0331bc2fd8c689cff097405b80af00e51a7634e817c8d971d543654e7d8a7a159a73dc1b1061d39e605b80b3004939de23e801903e539d621e865308a539ce6118cf7029e2fb2620cc4107860f741ec8c3e988339cc1e883cd188139ce62483e51b2139c62f3861487730c7c1dc4e6f860202bc0814e6d83421cac0ab86998dce1a6239ac1ad0e6939ae09c85e107561042734c5e90585115e21e8456864f00f41934e678a7214dc2454c45988a36641e28d948773161c1dc4e658cae146c3094d81987a36041e78d6e9cc7343c61483cf1a710ee607583b88e6b10f432984531c2e0c2a162c2fd05891aee272808108da084c39a86d90d75398607083ba9cbf013c0fa4e5d888e11241da4e5b898e130c3234269838a09a272cc23f17a1395e18f80e1077139562f482c49c1b195c7064e53863e0ee233bc71d0ced394601d80789c9f0c6c25e833c8e8b071c25f81f08d831d143604e4d814a0952725c1af1c8d0b1e17e82c69c930bf42f482c69c8f04fc0b24e4589f2023c1134dbf835e034a131c30104c52f2e24984d2978f097c2a0c5450a82122a5e1c1c301020852398c6b50cf11bbe38e86ee8d6f2f1c5e583cd17851ac62648dbe8d0b03dc0ab41df894612fc711410d871e06ac327843d0a620be405282ad0e3e1c943b2874b0d361b043b186850e9238fc12a80c3018a15542ab820d096a0114040802709ca123c10a86b90d6e1c743a986710e621ac4003846d03be04342cd817d0c5604ac2ea82c69c87199c720c1b9061d38fe29882f9014a094a3a3c75d0ebe1d1a71ec0af01a538ee32d830e861319341844e39887a193c1c784549c6f06d41874e35862212641914739892e1ce2719c6b50d4538c671186550c8d367e2dd85cd0c8d1b1e043821281ab1d5c36340d181aa060c0684c8d991a127c24d8d9e991b323424b8c8e9947317c0fd8ca29c5f03ac1de429585ee0a5233ac6750dd5384e1798e129c5b00b419143418636015405d83409c570a646df4e298eca1b02713c7211c4b1d7c34a4e238bca178c2454e2198c6329c0fd8ba883e7071c0f94dbf838e36fa70fc5e70c2d387629885568703112c05d83809c3702bc0684e19887a06b470984551c2f1b8c393c7290e4d385617b8e13835a0c32708c5e102720ada707c2fd0be2383629b864688bf111422f4e0b888e0bf42f986469c13161c075827282d302bc0da80cc82cf059c0bf81689bdf11b46f785069c0f12540e94e05896e01241994e0383a2380603586a50ceb1d6433a4dff8a7a15aa6fec5e90c8d37ee32b86109bf31cfc3534df7840207426fac5fb0a0d37ce33586e89be311d4237833c9bdf1cf43ab872c9bdb02f403a4deb837e00c411e81d49bd3154427185028e7f1d4c39f46f98df21d5c3744de78026002c03a4de58df21d5c3514de3893e0a2c0ea45bf8b6204641fa45b38b6616fc32345b9872e142629d856a820714f413140fd8bce107a03ec103001a03f203dc07d001201ea231c44508c514162dc85cb0c8d119628484650a0915be06e80f88ad315a4318856e9bc3138c2834ddf8be20b0a6eec48b0a9215e43234dd988ce134206ec0dd01b6065a357cdd90d5d0e062a3838084c30c04130461b8896151c1c246198c3218b430d4db9839636e26edc44b07011bde38e86f68e8b1d943a246f38eae1be2335c66b0de537663ab87368d6b1d5c35a4dd78dea1bea39cc5fd0a0d19b633687388deb19b437a4dd58ce61ae26e9c5071ba31be43ab873c8dfb19242ab425d86020972339c6730df9373e18c83269b9b03840804dcb818e37263928dc78e961a1208ac113022e0092088c11502220092187c2fb061d37162f38141083d370e05280c49b8315ac251856c9b7f016c0fa4dbd83620c3a3adc6cd0eca1d6a185c2f3061536ee06f8272942f01bc0388024936708dc62b49a793660b7c16589a7084a26a24d9ca1705a626cc21289b4942f28642128a169b73037c2be82729b6f06040c481649b6b071c00c847d03ed36ce0c1818b02c907460df81d09b63071c23d826b03ed36be62e828119b536b60298057032d36ae1e083d3189536a611a823b18ad) (q (ReplayFast.packedGroup 6 0x38a436d830c8d0b04c421686849e4f19240d5838f08623c9a7c3c0a7033a0e2c7c2cf051b9337240614f378c9e06ac79b469b8d361a3c08f4f6b8a8e3daa7c1c25d1f0306441504f7f81e2066c0ab4f7d8bb6181a7bdc28117693de601d80748e071c0c3924f7784ce38427bac267056d3dce06f826e9ee304641fb4ecb8c963b2a7b7c31f063a10727b6c63904c53dae05d82629ed30e047228e949ecf0d440a484209ecb00ec03a8f63802a03e27b0c34d1ec13a6674c80c49ec318b43188f5f88423d760c58dda9eb71a640ac46d58d2e1b527acc68f0d353d5e34c86048d2b10d434a4f55826210427a9c18b084111b6336846c8ce70dc41b784b30ce60d2a7a8c4c900b60cfa7a7c2171d2b02ec74a45338cfe1bc2003c215008a001c35c40ef81de14ca7a6c4d31e9719b43754f1f85fa3c7a7a4c03b1bea00927a3cd87186e0f946b44ea180763a8265bcbbf196e07ec6404f458d1e1b7c1864f4389f2376a762c5e71d893aae0d68eaa9e83037c07f4f3f8cce06e42304f3d80d2031279dc30b02b23ce634b86e29e6f14bc0538de29e6b34b411d8c629e0319647644eed8a763bb277fcf01042e0c3c0bf81831dfd3cce3328e369e6304ec09e8a169df304bc77c4f2f827604f40124ef985ba3be271dc1b51c753cb60a081649e5704fc7244f2988ae3a0c0944f178a62029438f87251c52371c3a48e3f1e2e030a3a0c67f0e813c9e70e8e389e4b083c6604f238b52191a790c53506dd3c7e2f682c50b0316043234f1d83623c6e332830e9e3314d41294f17846e155278ac4d31e2719b4352469f8dc61c9c22b46738ce61a7a788c05100e93c3e27b82289e1b17c41634f0b814a14c46f14f0985d20c2206ac2dd01a93c1e05280c29e0b10d4781c64b06653c0610b862d0c620b1c0c58ed69c3b1c943a48dc70e3e38a405285311c3a1d2c0ff80c49dff3b5c77ec639058d3bee0978ef98bba0ae277bc66308c13bd627782229de712b46e74ef18cc63b22777c64d1dd53bb6332856c9dd70c2c3038ee98ea21b72773c1411d893a6e74d85549dcb115c74181269c9b193c7268e389dc70d0c1b74ed58ca23b52770c6591d453b7e35686f09c4f372422b47659c521a02134c43504d116762f984228a6704b40ab426983420e3c04b8e391c4e1c940ba8dc70185035e28e856881ab177409782f5086a192c0d0843d0e3e1c843668e250ea20ae415b815702b2181c3028765010213942b880d70a061cf435a80d50d42084c134859d0a661cb276ec6631d453aa62978ea89db70c2c75880c29db302bc76bc21704c13b5675a87618e9e155234cc6990ec13b4e09c85e105713b460578dbe9d9f013c0f94ecd869a1072765ce4d06653b260d984609d8f050421040cf8316033a209c131085e176c2094ec5869a1082761c49b047a37ac760cdf90a0d389e0d08e269d7f0d3c0484ebd869a0e0275dc14b0be6108275cc0f302ad3ade31f83f69d6b067c759c65106153ac634386e29d5f194c1854e279c72389c0ac4ead815e3a5a755c6530616385c1994ea9814e0dba753c7490aad3a962f384208e9f1b943a74ea3836e0e8c2304e9b9d36115a348c6910dc53a866fa80769d3f04c42ed83ab08213a761998e9b8e4e1d3274cc7010d013a5e29e82609d2b151c1304e938a6a0952748c3a308c539ae2ed84109cb3114c726c6071c5b1d443904e199c7238566e480c49c1b07fc6354e078dde1a7a6fac04b009a065a6e5c38f1b9638e2397c17d0e5d378e06185550d131a243a74dc38a760e0a622c0a701892f1e62f849d18dd1dae1e68c168ed314f412f46d78dae1caa3b3c0eb0b0e09d23b2c605092e181a086c2fd02191aee0e186ba8ec70c045e3475f988231123aec4971be91d661798e188eaf10fc73547558bca38323a9c23b1cb11d2e17c8e4c83bf071c0ef430985e60c22394c3111c591b1e27386c68e3b00d46f14717837e381a373c6531c290c36179830c84a70be4129421583860852109c1c3042511560d48dc2866710f422a432d86260cb214bc3130665077617b8296838307040ee425585f209521a4c31506910ad617a82b483a706fc0e941cf837e073a0eac1bf03a90c1e1798306860b0bcc182432386220c8a197c313065d0cc61898330866b0c4c19a4413887e104a1b7c44306dd1b9637386e48daf1b9c36b46898dce1a220bec72902f91a5e39486968e0b1ca438246d98e521c5a343c7290d0d1a4639486908d5b1b64356467f8db219fa003c71d000d1c3638e870c8cfb1c7433e47498e961d22381c74b0e051b163a586c48d7f1d2c35f46c98eaa1b223a8c75f0eb91c563af87148d9f1d7c367472d8eca1cb2338c7650ce11c4e3b287128e1f1d9438747018eca1c02366c7650d991d0e3a187508e171d4c385467b8ea619ea384c7590e111a863ab86a08cd31d5c334462b8ed618aa399c7670c551cbe3b4862a8e5b1d8c315446d8e5e11b2350c72d08d91a7e399846c82fb1a840be469b8d3e05f2338c69b02f9001e33880068cdf19bc00346698cd2001a34ac1a1087a1154390875f0d2a04bc0ab875d0bba181438f87650d9a0a0c15b4e8f86e60da215bc2f5056d0ae617a82b8882310fc20843eb88820faa1b8c44306e10d1e18a834686970c541a54345862a0d12229c43d08a5114621e84509b570f6c6d54e75835a) (ReplayFast.packedGroup 6 0x385e2778226957b06b4329830d1c2e39d2555ce5d15862af41ef8aaa9cbb2b0c72e83c9156d397622484471cb9389e1c580a70356389c062440b881a102c397503f8076080c80d503d807e40ee2558dce96570f1c1df902b165540e62778526a06f15f481ac0df04e92c6e2508b1aa06729241c48a4aa0633a142294e5d876e397400684731b9d0ef624083bca05f023c27c8354a05b15f413a502b888a112420350259dd2180a484c03f01fd235646a9025120e10d44845025885210bc4854f1981523c62753c519075119ee328852f03520e34753830c8cdf19ec3374ea79d4e1b82811cee90c09406e0278078a0230a64155500d8892111c7ea50098af639727eac0e1076d38be18f8e2e9f63014419d4fad8c96182a7d0c6591d193d2e2f9814b058d3bae32685db1dd53bc61d08ef091b33ec44a748d591aa236446b4dfd8cae37f2751cf4b09a1033e0bf80ce971f197c7514b83853236c41394b7f97060a041418b7e97072e0c1458b8e9e77179c20d4aa7891e2a9c6fccf1303a1374e05f809e9b6b020c04c4bc38b4a101a1a4c08306910cc6259804706610d26271834896f7139411b8bc2969b0a640fa4b418bd2184a59cc29904e52cb62d88fac963700e40ea4afb8106138c6e9834895ef00c40158b7a95df067c79d4ae989521652573c4e50a0d2b96168899295bb0ba44d64ab189f60912545c2fd05fe3fea53bc2fd05fe3dca539c23d03a119de33b8aed20362b72281cdf90a0519de56e900d14e619dc57b4a73a0462b1c56e81f9040240ba33bd02314e619dc8158ac7092a074435186ab0d4e1a94379867d0e7e19b45538a730cee29dc8158ac7204612545468aff06ae2bec5458b08954f12cc548c55109a12a2e6f084e31f4129ce5898a8d032a29dc1ae835b0cee40ac5639023092a2b7480682ff060236d40e3818d14e63f54027803d03f207dc0e884790d461aac379867d151602440128ae301023fd45488b3916822ac427380e106962d341a44a9181022b748068af7205a2bea545c67720560bf4180822900fe0274584815515dd29ce53b835d0cee40ac5639023092a0bf41808a75040240440e886ab0cfa405404c8a7300fe4022539c67720562b1c811849515ba40345458ae714e62ba40238201017e380a53bc67720562b1c811849515ba403453b820103a21aac35286ef0cda409458d8a798966134a53bd02b158e408c24a8add14f207440ea81f904f23f5453b4a79a0562b1c81184950d561bbc19186ab0cfa2b745488a7915ca013c04c809d017a2cb40a88f79154d40be7ea8a74a05b139c1b683488cef19dc563502b958e00c45465029a0020742813c08306914096563802b0645408e8118b0e9baf375c1a446b98d7219f47fa502395ba0bfc18082050e8919de56e822b0cee2b8c1178a8ca02715ec7294b1f85fa0c048104ae58102020c5729013163d40861258243201313bc1144feb9fd607425e5c6eb0cda2f2a33bc2fd05fe0c041119009044101b633b806c9fcf00e47f381d280db011c036501f8af6395a80ec009002a03fa7ebc1f91fad3f9e352866d1fcd406e17e82ff06024066138826f08f6405e00a81f6a02b020404c501385fa0c0427c808f045111b623684d296ab139c1a44b4d86da2d542048b4c95632d540a88ab0a02302fc57f4717892a3c5438b500f888602a40be500d85fe0c04805c4c900b607da804c479002607da803c49b03aa37e46f04fa181063e8404e46a981061aa2802c4b306591d0e028833e8d531aac33e809c8b1f1aa43a1858e84ef03ac2c38276a00700fc74550019fe202627ffc2fd06023bd27fec3a501a53fee2be82709ff30b3c4f44ff78e8202727fac08101393fce00d80fe9fe319ec3534fef807e3bca7f6c1d31fd71aac3778322925724b449582d112653fa62598047052d3f9e2598bca9fcb0fb472b4fe380763f8607080fe9fbf00fc6e74fdd895a0c9a7edc4a7064d3f662bd8e609faf0bfc17d82aa9fab0bfc180804f03dd370e2988554873f0e7c6e142f585ea17743964fd38306062c0af4fd19fa227ac16889e49fa30b5c1718a129db719440d48eda917b3f4445e8a41071a230245ec38f071222f27e8c8c314860e2c52a4fcd88f60cf47e64fcf8392071c12f4fcd87660fe27e5c65d09be159a2c0c5850b01181e2ee8606874f06dc1d3866308c53c860548f209f9318bc31f85669f8f06bc0b24fc5829617cc20f4fc3815602b40124fc18cbe3a327dfceb106193ef609785dd056d3eee2d782a09f73192c21383329f6f1b947094fb58cbe117a7d9c59f021e077277dc2f1041e3bea716ce2d0c153ec61c4895493930e6419e491b9236272421489209237109c21a891a9f5f319c69f823d17d53eb608c83f89dcb069c77248d9884e23627d5c5db1d953ea623c82269f4f04ec0af40e581d203940cb4fa5807a01e209ec1651c8e04f41134fa38016004c03c4fa1885e0d2a7cfc1a51f3b0b8c1844f9b827e0b1a6e0c62d0bda17c46e0848a9f3310c420187349e87089429f8f429f2f151c05d83829f2b08bc5634ebf816a3afa7c9cc5d17c208bc6604ed3859a083c7694f9185723abe36786dc8d7f3d3419146bd89de0892310c1ad1d5d090610782cd04821af435f8e290dc2094c310830a9f1f14941254f8d827e39527c5c1b31c8d3e260d48e3f0ca2))) (q (ReplayFast.packedGroup 6 0x451e28e9124a28b07241214eb9886e3ae2303c6071df1450e16a82d71299277e05380a513bd45060d2819b114144fe2138946a27b06b422b513b827e0b12321c643004944e607583ba9fd712847f550c182fe118247dc75b0541191647d88fe8c87191432180e3218142fe0a390be873b06dc058839d01a5356e10182a09923356c13c8c90a26f0a6410551358afa09ca88ec0b106fd380e0158e0280af015c88e5133835a06840d388d093ef27f44fc842713ed44c62168a34a25f130419c469f83021a7a896d11d041544ae4a68429146d282e08581091415439687790e4a2530b2c17082e31281449e47c819b129144960e48246a2470b844ab492985c20b8c494511d8c8a18e43218631223944861d180d0a23f13cc1124dbd9b7a25e288ece5b03ed446e0108489077544660c582c8a1ff0bac17889f28eb7060487f46958d2a1a2a303c75b0c0d445e1d08f3ea22b04141505113826205f247dc38911f53e0e0e481c703963e0a888c2e10d09443e20188e6a21b1fbc3f5848aa063192c818510b89721382884c0170679441e0d5838b08ad438621890e08d2b04c4338430981e60694174843706121b7c371868f0d2e1a52882d07d07f1440e18e83190a320d7a84ec2c3213a0b12880c147044943d631c863121e91c8e32580f1086a1c8a87fc19101a543ce31c863f04d643cc15050fd874a034287dc2e1135d43e602e811ea1ef05fc18750f58a32184234cc4370d3140c60d3840301ea10c481850f383120b22831c1af01620e640694e9f89d2149a741c6390c621852391c19b08a61c8c390868f1c4a1a5634a81228e67110474f85db0e2a1cca228c54320c5048621980f308a23a0c090491585de2452878c1e10415045e1fa83f1022e0cf2877c31f06360fc2876c9bf071226ea3c8c78f0f22122a875c289192d43a61418c74a1cf01641504e6d8392071c85648cd9cda239407b88cca1cb04541fb50cf87ee433c1f84e8581120892491c0f501e6248a367c1a702123a1234cc6050d32055a34ec6cf0d390ad62ee82b4a1c71b2c14a50e185c61cd286fc2250112033286ec0f302b519be337809ca1b70e842b44e859d0a114286cc11905410fae08783ea9c5b10d478282ef1c5939b607980f512252e4e736833282d705ac5c94fad8ea23eb286bc05106fd435632790cca1a706bc83650d1886a0ba439a50cf82260eea866c1091dc9432e0c482a0a193108420d81451ca5431e16f90b4a18b1a4483550c389661c5a7accf59024541160d280f105c2411409250c181ce065a0a1c14b02860eea80ac01500e93fae01c8fea9fe31c5436e4f5b836e0e8c0694de5806240545bfcff103a11ace0988f5b1ef905b6078811e82d72dfc5c4827f177105766f2834a82b7056c0b5815c825300d40e84125825205b4092469582e6055a25bc64b0d29070625b80490d66070285fc143142d42f602b81f4a1771d9c15050b9809a0fe272ec97511ba03c448646af80b607ca268c4b51cba1abc2684b9396fe2e4a035c04500d542de7d182248def013c02682a08d671acc37b8e04a16b06b433a50b38d963eca858c66b052d3a460db8e90a15f3a1422b469f8322033233ac6530d3e188204fc4b50d7d026e6da867f0de24262001c09f0006026a035c02d00d619d439450ad815e0972855c2ed146142a64ca89af05c6270a853c2590a9126b685382e3059626b2853c9a105ae26e2852c17f031603320afc1af02bd428e028833c9d473a8c19150a186ee41f284fc1af0199413e14c904f169942760458224a13718e431886168d7f124c35f4f29834e3ca26e0c6391b811aee11b86ba954f00c45534a91891e2a4284cc0330645374e0138dd29f57109c7d54fe789263f9a79bc38d1e6d1a5616b8694a0ff12e483f507181ce41c2826c495209929ce0188a729bfb0bf46fe4de9891e37a2807c2f9201d3c1e0d48f0684d30bc41344e9f885a3a7a824c4a1209137de0158df695ef00e457b4fbd85ba3ef284bc19f1e1142560d98f2c9e0b068478246c783861b1a38ec1bf0e3941861ca9060873f02c41cf4dc5888e3712849c17f0316034a848c4930e51423e01d80fe9ee316c47b8508d897212ec3234e4d886a393245fca4f117e0e2c51f508b8282107a844c1b308b9421e01e8074a10717ac8415085831206040b0508382820ebc20f4fcd802a044c7e6508189e20d5283fc4e90946122a83ec4c1067941ee02a8196a0f3100c44d507794ae41d62018902a0e7349c5d680bf17d502b60d780ad032d29d633b81fb14e941c60c7818d20df160413a506d889602c40cb506b834a048a3cec1c706361324711479b8f361e742455069833e06a40d28894a0cf100c2198c4e925b24b407b80f311e124b646880f5125941961d5842d1895418e29f848aa0c30d3482fcf6108c205fc0c1842120bb18e46ed47598ca61d6282dc0a7071a14bc1b841b98372199c22f50598c6218e430850578caa174a7dbc1b501a51cae7db872aa0ab11142238a4f12a210d45294aa59fbe2a92553c23d154d414e19890518dee1aaa5afc3d707962d7a827c01504e5413610081d29fdb00e47f6504b853209c2824c0390645372e0d58dcaa08f048c822c6910615410e0aa809ca083037c07c4e759e2a0742299c53301391cf639e86f30691397625a804503fe07026fbc4951bed) (q (ReplayFast.packedGroup 6 0x21e2398443087e0f6454c86e90de219ac37986ad200a2a5c1a18215068e01fc04383cd15921c745758af88e3b08ac38e8a8695d70f341ec8b03160e11c41f68a471d76089c1ef8aea948f10fc2208a46953341241ef8ad6952f2be41ec8afd160e2a541e68b02952b10fc22083ed14e20d345234a718886110451e4215888610fc8f440439632010c58884a3042a29c2543ca9715122a547f28a9894e312343948a8714e200e471a4215842a0f7c54142158dd219ac239844308820f341ec83df07ca2da45b08abb1fca1bb459e4043963208540288043088611041ef91ed0dd219ac19791eaa3db412456b4215842a3de435a4adb87b22a8e1ef8b688d6b0f945514215817a11cc2218441087a0f641f283cd042a1ad41c987070e1219ac3758e3500020cbc5668a9f15a63f9456a4215817a1234221843d15b608541914adb807247b42518adaa3db00cc54e51eb87be2cf21a2c443087e138c1a250058886110480251e981060d1a8f3c55107214796221843d1481478e32f8ec8a39b198c22d46ed808e0cba35ac443087a412410ac6ed072504ce221843d2399021635a8085042a04cc334434b89c60d2a8f0c5910b2611428efc2ff0b4e191a8edc53d2329016e02d91daa3bb136c26b848a9b5b36b40fb51db89920cf2719ce3303a947662d683f6a39f473c12f51d78b0209c28eac013016607d408151d38b0615fc32351d18b52191c2c183f8990f0f246434c93879a324a8e7c0b3044d473682486ed07211c2e25f81f48d0b099c34246ed8e161bb28e5c3a10ad947262bc85770c8d05660ce82f1012e05626ffc65d1bfd3a4e0548e92a38f168c2d0848aa38b14bc1c685549f7f06a47df51c3835201a47dfcfbf01890e6e1cd853b0cc615b2348c69122a146fe32791bea383195430851bf83560e3c22b51bd8b22415a8ddc5a507ed433e2378473022e433c1dd8015067946e66a08d4707a6343a8dbc4ed06a946d626286468ccf199c73d51ad9fa246b2897c36520760d8273ccf5104c6151c897404f9f9e009473c804f04c509960e38264a367003c00b8076a3630c7418c8366a35f06a418551ad94620b2c51151ab9f7e030a8d4c395070138366818d2907c23072656cbd31c1a32b2884c47f221142a685490ab8fde27ac17389fc8fdf0b7c85547eb8fd61fbc01251a7935a45ca8d2d1771a12351c1f28c229db711bc23c852695cb0e3476d4055867e01546ed4991935a2644572899ca347014403b51a19a1234cc1e78c22a33f149430c46b3833a0bc404b86b2a33b0b8c32690231f3d466e2758526a33318e43168566a17704647b885bf0d5e42ea8cbc4db09ae388a3b0c6510ec20c1a8cac4df232719742b65191897a13828c7c4eb1b3d46360a881551829462e12c8fec9477193c3258a3a928f10cc2128946a313295c51682e912a5461e24c9098a14f13cc85349b589f626d28a0c1a322813f362d48fcca09b00ac8264a73893629ca8c2c5e71d8d1abe26486ae881710fc20550b980a242e28aac55922a9460e0db84609b53003400a807897bf12e425384e097a732b41ec83db185123a61fe840311d126ce6d489b317a608c45ef49b3847a26ca8c0c00f002e01e2430c38910c145fe028907ca2fb12e42a4517b8ebe31041ed83c1189945e66338d3d03fa32a28aece4506c1456e260837921453fb6027915e9cc712847f64c07980e456c6054c07879a0f94603476ba2ba1dac7315173a2e633e28bbd17718520f7c60b517787c60f84687517598c634ac0fe8ca6a2e731740fe8ca0a2e3067c3a7516f815e03328b6c4c303e13a763278e9d0aa91d3e3a79150930f0ffc4c350a78986429a876d0ed1381074e24a804703a545ae6a48bb3040231b24d5c4c106ee152249ec93d135545a64bd896b05ca24328b3c74f1d6519163228900a2cb419c516474f8e9e45325aac08716a9458e1e283d71b4945861ee83d50786312a4dbc91f136d2dd61168b7497930f7c1e38bc89937127464d4edf96363b7c824515f898607ca5e3c4b5171307f438b4b87978e127c2508d0e970b457c5c28b87079a2e228afd15f07ca0f3c5e4515f978a0f445e0515b879e3252706cd4107ca3082656cd0f1a0e0f7460b4c5398a62ec48ad8b8c98a732b47068c52995b08040fd8caca2bb398c1e883e51a09456e10081fd172930166438c0507a2323a8accbad1952455e0fd8c66a2ab12e48a9c4a309c144e65d68c67040234f2893c40311ed3b0652483ff11fd380612c911e83a700ac70081d28c87072c3214cd3847a3b0265fc587227132f665f836d197926d624c8c8c935726ac4a4493f927e26d2369c6d3128626bc16c8a1294330fb4203493f9b52334c1168c6c8daf1b5c49f49b5998233ec1188c5c8e071c0c79049ab94320b644da46d38da60b9416789a28da7245c16689388d8b1b4c3628f18927f44cc893491f9356247c166893ea20306b40d288fe9bcb28b48808a2e999b2fac69e8c67199a12546f251518ca20c328a7cd071fd6319a8a6c6510aa91dae3b58c1ea2030e2451350678c9e3a6a4d4c0f320cd24f64d4893d059a2472708c34d06fd26ae17282cf135526a617282cf135137961178de491af39a48808e548daf44cc0d2819f11ad10462ed8131085e104236acf050dae3be2342c2d51c221b54342514b8716289a8a4cde70415) (ReplayFast.packedGroup 6 0x30c2061c0a7033e0bcc22191510cf61b8c88986e10e921b8c38286870ca206a48e2852f014e123c1b780c309c6025c04985071ba20d2a542c4330eb1030675880c0925724ac8949143126d29c6041904294df1b8c382838d0a5e029c77186e10e92471427d836494db11247914a63815e29860d78ffc82df0e348b340c781ba03fa060c0c102de031a52fc64d026210bc5774a5d814e2b92523c0a71d32416a519c2cf1d6a04bc7c846258a760e5c2b641cd839a2e3215bc625056d286602d8f7085070a0c6374a01a2da1d142b649ff88de11ec2ca476583b20294298874b0eca03124f6c64f237e0e3c78b495d824a24160d28f44913b137c2b4487986c246dc1b4486fa1de0fd40cb80e11f851cee2498c9a84cb072413247159cce159a388c49b0a0629ca386c01b001603e2384c65d0ad51a5606e908e8c5306940d4889c8bdf0afc83845cba31a2f340a98be08b5312541008df71e2629e22bbc6650acd15162158756897710b47aa445d8b4a0fc221dc7150e21108e34a812287df0c042a286468293399c2b64003800629c40a4437b897a0ce20a4c387150e000a0a2c14902890d4e2f581930841000e8f2835300060e1c7b0435386a61c1a1afc1b708b90d4e32f8002868f3ba418543458b960e0a0bbc5eb09160d4c21041718af215ec8454043829617cc1624003868a010c220843d120a010c1a2843f087a110452f800302e2257450080f502ee298c6e2901f14da0d7a0bbc5f708820d1421e80430006280407a817112ba10fc52f81770b2a15e477341778006110421e8387095a12a42528a8514c205dc5998ac1203e2d941e38b6e82ef15445884171888210f45008441087a0d1c51982fb0b1618a40bb81710c460d7c53182ef07dd0d7e220843d10f221ec21f8a5f0876179c8f0835e868f03cc0a68441087a21e443d843f14be18a421d817702e2188c181834714c6179c8f0807d14da0d7e2db8646868f162c1f782ef05d227b21a2d061148e010e1c3804303060d14383840508c50d161a28387069a0df419b831b008641840ca843b0006472421e85a50c8e17bc1a3835f095221742454345808606440c580030b1618a40bb81710c4610f431f863906f60fdc20288ff1dce3b144a98a5707de0bbc4fc4043868a0e1c53783450086108c1f6837910dd108e1c38e1087df10dc7ab8eb8868f12b46e7800f09150d1652e804380860e1c22d870683270c74254873a80870e1c0218a6e826747242bd857703260fd2021c133069a010a099c003070e108c2bd863f21de14fc2a183ef0915010e00184ad094a12ec0998b2100862cc2099c347068a2d2c567855102650d1e37986e90df61c241a3904915b112ee00184a91629108e31f8a1907ea0de421143ef887a418442e4003870e0fbc25d845b00060fbc192c5a91631000e1c383ef09762a6431789ff064a000c58c8dcf001200fc22e818107ee393c3864a998886110451e89ff897641844ff470d96d60f7455f4145828a00922d4c70d153112ee221843d097629021d7c3af0b52045a25dc9ff07de000c21e838709760c7c57c83af10ba114457e83370bd6122c1a98f5e95fb11441be838306a606448ec848a95f3110421e8a48897727fc1a68387097627fa211c189032241742114a6f869a376a50cc3f307e2064431f838293ff1c1c1f78387150d0fbe538843f087a0fbc52745cb83220fe21f7c3ef14de0e1c2e58a71143227fa575c5e7084527fe1f78a6f10df0e1c25d45cb86fa0dfc31c8f528977106c20e86391eb90fbe221843d14e22c641f784ba8b3b052c2ce43ef94e229bc19280031632179c20d8421031a110421e844314b60ebc1f785e710de21b421d89ff0b96184483f8646954719645514a71880a291c537838720be10145384aa3a1823a922f5c5eb0bde122a537c441088629bc1a68a3d080a110c21e8a6f069a290254bc0b1070529be5238a5d887e10f42028a4e93ff2db41ef83e316623f7c55f4707887e10f452744bb94ba16344ff4393897616a424540438aa2010a192c393064a1c1c58c849100062a5a192c707163212440018a6f064a0f8c6e7803f153d29be0018b1907c60c9c5374a9d807a3c4254bc32715060c9456b47078e0e0e4e58c8af50922110c21e83df07ca2a6c55d803306461ba4375866b0e12401454b8393167a00ec0288dec95332a8c5944a8980763c42386c3d915e91c1e58a835b00062c6438687070de62a6410a8a9b07c62a2254ccb4907c63f7c557470d80060c9c58c8a9707c62a243868a6e95133f7c5444a9795361c345414a6f9fbe29ba386c443087a1c32543c65f08b51cee276848a8e1b02fc1c946f98066085426ac6f906450e4632c845a864b08042a88443087a0e44386873b09a9010e221843d068a0e4438486fa8007010c1928002950b110c220843d14b614ec32e8564948716942e94325894e12ac52183870ad215441924a4389562c52192c443087e10f45218a5520c22942001c0431632129c56c8a9d006212ac5b8823d088610fc220843d064a2a1c0a68b6d0bf610e438c871b0cd619fc356809d1ba6000c5398005150a02f40fc832f23462cfa543c387153a110c21f8b6d06ca0f245b18a87129e0d344a84a8782a2373455f471d95f616346f5404380862bd2043d0512009010e58c808700850d1e221843d23cd)))) (q (q (ReplayFast.packedGroup 6 0x3fc7888475063e215c3cc810b0ee603c4832812310b616743468f09100a0b547128eb910cd007e3cc806304aa19d440e8109101211d40d2801f10ce0b8c32680f5208d007e0d2888910aa110c33a881d0212218c00f880301522024243802304e60e7c3da8f8d06da0b2c41840a9814202a47718854873f1fec23a80f11eb204ac0988aeb10b50db64048675103a1fec243802304e60c7c7c68dc51062216c09c869d1eed09561548848803f018c431880908ea008c00c801f0022181c8ed838704aa1fac8638f5e84ab218c407806281f7197473e406390c603ec3eb8063003219d423e81f506da0c6c40e8781073e39bc42a8803015214d40ec82550d8638a436586db1f661b9c42b8f1110bd0db600c847d03ea0044303881d1006076403c8b9481f719d440e87d700c619d423a8011003202f403b8b4d08fa07d424380230b9203ec303880303b209cc4048b9b17160a045cb40fb88ea004400c80bd00ee008c18c831f1c2a06a442f8f110f32215c50581270b3e2e1434580fb0e1e3ac41f5885a80c71cd423a805d169a006433a847d03ea0c6c2e888630fae1e6440e8e6f00c6200c0ec8ca50cea20744318e6f1006076418d839f10aa0c741d2836d197a124c267436d86320c7465c836d1975133e0ec84b3099e1cdc749866b0d8642cc14b467588ea0a941538849110a01745a685d10b9e218c3eb831b0e6a0e7c02e8edd18a639dc743853d070e11d4404885f218e19d2442c2a70022006403c8475169a1724011831900220c7c07f8b848e57194c39547358f021f5c03487988ceb02bc23a80230032007c00887eb10aa217c880909f1db21ed441890d1059e219c39a8675085222127afc3a110bd3d562cf83ea9dcf0f246874e158f0206a423a89ed0ca6115c70a872510aa371c773845510053856053838b1c2a441a78bcc631fce340a402c139025e20126bfc64b08a5108e21f80f308451eee6b583cd1afd15161f5843b0a890fae1d583ea8da314bc29887bb1dce1b42654c38f0aa91cae395913c93db1e041c5838f10aa22264448862910b3c241c383892206221243dc1af22dd1dce0cd81a30ee521a60d589ec904306ac70a480590b63ac43da47fb85e60be465447bb86360c7c4108b2d10d11e6e09a8e6a8da30c6c18f87fb165a201223ac3fb1e2e11d2241d0e30da10f161e28d9282df14bc0b7447587f63d547af887b1f823d7c3dd848308fa11d4243879b00460c64008831f01f603cc7decdab18863eb61df8c3e9f230c6c18e838707123dfe88e88549edf19347df4f5f87fe1e627aec2e91efe3ce47cf4f5780d21d927aac85708021e627a9c19f0262055a7a3c5db0c9a1812757ceaf1f793d160c786469c9f04fc1604c51850e0a146284e378cc238da495c92b1c9d346e086838f1c3932a63038802969b2eb45a6831d1a360c7c69888091952338c153881d04ce16742048d3a9953121c01182a704e52d3600c847d0fae319c8ab8201195234f45a685c719c6350414088089e4712840e84b7998a20f3c6d14aeb863a0c7c575489387f645ea444c39706360c7475a46078c0e2224424488f8cc20c3a444c019002205a4154807890eb198473d483f83463cf241ac10b10271004772459d863a0c7c418859d10b5181e3c088490c0e3c7479146078c0e2122407c53d0a3a3f2a303c7b51e8a46c47738607222e14740118019003e004443387eb10aa217c04b8f868c0f3d1418e831906c20e1c8d884fb1dce11d424185271dfe390c407819d04860834303480f863a0c7c7b7841b02fe1efe316830e8c0f1efc303880f1126204c25b883e901f14bc4444607906a21d416e86068f7f223c40787bf05de33da444ce9d086a10a44444b7596f22dd45b94ce599ca351c1408c689e8b46c428c8f23863a0c641b08ee71c860ea2440c52f20cd035678284b701a91f0e32d90f71ca91efe3df842f086a22023dfc7c3084e1efa78bc5a521dd1a6607b858d0d313c462d2840521dd3c2618e831f1e753b9e2a3831b063a02ec1c24ee386360c7429d83849d8b36846cb83cd1b4d3ad629d837c9d6305047b7461b8176186a63ac28718e91c56237847b09ae1c5274cc58307693a3e3588f6a92570ba44954e4f925644a47fc4e359d1e0d9a63bc94314621b545094c0b9d5e425a600cc01050e141a600cc77181609f46004c7784f60a2463b4e119ed641f41314ded8c8e10546ead1d3077537461c4897c9aaf0e647d844c5898a16943a14c9b80a23e9261ec53b22fd30c621a8f0905d23eb436e4c2d89d213ac3234b0396060c3a5e5c4a916e315ec2ca4b6f98a230241408c2c9313148c288848a9223150424584ef04c1238e4c488e313522442303c64b086a181a5b5c3fd21c1044e0898b1096cb16442c9848a96c706dc0694b419e8e2d0461983d918792d061ed83dd1add2cfe32d8b40962316941fa4b078cba0522572c4ef15c91d1624087449607060c1314afd806e0c8a57cc493096a3a8a577c6570ad92b9670b82230112098a363cb551baa1b1a56ccd2f1a4e0f646814747815e098a2a9c7470aa51d4e3a98c6d04722fc2567c96b116201a44734a998b6243623b1cbcb21211ae635c8b7a8e8b086c3b143ad8cb2117a18bc047062e19ac33483ad1fd119ee0fa874500a60982036c06d0d55141e283827f050a355a283cc3d04f2) (q (ReplayFast.packedGroup 6 0x2ac42a98f7c821f390c0398017236604340b1810f038e0abc65b410f886a043c3b841638142192c0d5838f1c3a3c147dc80a1014a14c40e4824909f615543a68687107e1e7c3c6810f83623cb2086c017228e08ac7218073014207243ba87dd0fbe06ac298838f021a1f3408787a70362058c5588e9c82c7109c79687d8821f17740e482dd15623932086c38f0ede02840e581bd0392393c0868f050f4d005e721807305f6028423b8485038e072400b8527127e1f1c3fc87770fee192c05281ab0a620e3c70e8f051f721ea43f981b1088e050408781631d42314a03bc48908ee121423f8790802f005c3bf82f70fa5005e432800f002e01dc0e581c90d320ca40e68b7506de0b040bf8f1a86df1ebc04b877a839b072c0e48e4f001e005c03b83290f9a073440343298142072416d820f173d0bde0348796855f072c0e4877905ae0bbc3bd8e4f0ee101ce4468073101a072c0e482d705de20ec72787c080e71e1c00b81c7001e0bdc157807317310bde3ed80690f410abe3ed80a103b20a944134291802e071c0078c5d194201cc132c1fb174502863ff81c7039242b4050425d84ba09943f282eb0f5d099616982d50f5109763f0880705b21eaa11dc23b0fc2201c16d8814847708ec16b82ed0fc908ee3fc82d3108108d60e38c52821f13342ab874d0f1e1a1c41f40a18ffe10ec1f580a10f660ea2050c7ff05ee0284736877304760e2c3d9878881430bdc3c187ff0142072c0e381c91cda3f3c3b4825d0eea14a431c878903160b24154877b03921df40d691450eee0b346648c630462459a050c7830ffe072c0e381c91f9e097431f863903163e0c16480a10f9a1f2c3e4826719c1028605082a91089028617b843d0ffe10ec0e381c90ca608d408782650c4229bc7e7825d0c7e14a40508f830522207a132c2350396072467082af1991043e1568303039208ec3d9810f05a215143488890821f029c0d581c703923f3c12e863f0a5218e40c581911f0620a432982f30c423aac85a86e307f61c141b8836f06520d0c1fb842110fa220c2cf810f081508d63ff82f7046a072c0e381c91f9e1da412e8639223220f211dc43b038e07243b48870846b194c21d81cb046a3aac3108a6f1066008c4358429084e1edc7c68872846b10ec1328833046a45143f2423583921cbc79b823504763162397c1c9046608e462c42f787d61ffc21d886d0f061f6c3d9888b0a5e110c0e581c7039239b47e7825d0f0e1dcc31f86390142062c7c182c9104e20ec14882a910990a4617b81cb038e072432881a919c2332465382b1051f0acc14782910e5d1ece0e381c90ed11e0e3ff81c703921da43c147998b2e0a823c1c7ff087639b43c187990ee61e241c588708f3311dc23f81f9038e13848ba47838ffe39b40fc83eb038e0724007888b0ee639fc710477387d61ffc21d87830ee61e1a3c1c3eb0ffe10ec1c7838d10d91e063be877b059e1dc23b9c3890f051d7e16887e48eaf1d5c3d482cf0fc91d5e16682e50f5d1cce3f3885105b620b22a2c7f7109e0b3441e42658396072416082c3031618e4132416f835205ba22fc2d1235d10ee05d854704c90fae3ff8e6d1f9e0fac00b8631038e003c74680750ba21cd21f5c7ff1f9e07240e3825d030618c42448477090a11fc1f5846106b21d7a1f5c7ff1cda1dfc3ff8fcf0c6207240e3825d030618e40c5845f07f6108431f8f8303960b242a287b31036167c42c882f07d610b421d87568d33122423b848508fe44322a2c7ff1f9e071c7b581c90ed209740c1863f1f0611dc00786310c72062c6e780170322117c244802108420eec3b983fb03960b2429487b910ee10b42a283670a4a1fc404b8bec8a8b1a6439987ad0f5e1ef42a287c48e671e0441c8817107a210417b859f0c921cca3c0c477090a07243c082430a4d1e060e4893f224a1fcc3fc87e30a8b167c2a2469990fe20dc3dc887d10ee176c16e8649025e067434c880a8ee718fc882475f927e4494886473598a6082c3e946e783923e4a368c0f100d20492361ce250dba0c1234ec1cb0392393a348c52504891a360e38ca08ceb068c034811e856f0adc14a414b858205fc3df82c28047052c011460b83660582304c60b0c3a1822303c2a900f517ce25f82071cbd17061f68f508b6b16d42e086468b97156c2b191c88b3b295c4a9842f149d133e25a849503fa134a243c4a1092631aa23ec63f0c62174a23ac5a30995108e620875f11262de21e1c9f90eb227aa1dfc64d20460c1a1d5cdaf19f90e7e00885ed0be247721b6c3d90786364a18fc3d507a60efc6ca431d885a10dc2198a668637172c73943198a76464a091cbf71aee054461a40638342067c0ce88ba8047072c0e485f30591007e328895c80330694348906a802320243cc8123003e11d400881a70c9e0064084810b0da23a6c27d91b08033069c23a812301ea42ba008c85f00222e3c788802300c5004632f8475003200445a68e9100e9048e1c3801f08ea0c6c18e83190246197c78888570ff61e643c0810b071a068c42a906106fe3b2442d80a108461ed2091c85f0246007a18cc38704aa0c641c3831b063a3dfa18cc01f0712217a12ac65f2305048e7c889ec815306ac1c78f0a80473ac4008802301fe0c6418f88570f32216c07a83ab187e312c2e483df1899018e3da80110046) (ReplayFast.packedGroup 6 0x1cb408287990fc5058e0be810d01420724792410da28a043434c412b88ee003c6e78366821b05f4050820f0392043411c8bdc821b072462b41018162376a054cbdd045a2f42039c64f0151008e0118073228a1b9c3d440238396072400b8e6900e61ebc01186590f560b2c72087b080e7451403981cb0392005c734825d02021ddc3c086e68203008c07ecee1002d01ce0118e43021a072c0e480171cd24514080914501fa01cc086816b026210fc050819d014a0be40b181cb038e04ac3f18a990fe2042c3c7412b82121e3a07ec0fd00e604340119145002e04ac0b587f30a3206f20b5c19d014202940e4809713660902095c0170396072473481018dce1f9207ec0a100e604340ce80a5002e072c0e48e6905f2071c0808a9902d603f441e887d025e110409581638ce21b6c182412b8396071c54c887d02161e8a07ec1cb038e2a64050819d014a005c0e48e6905f2122401086511d661b6c5788e291c7e058c338812b025e03f441c4163814214c40e581c705f2041415085970e5a058c0bec1cb0392005c734882e82d7072c0e38101014201cc086819d014a005c0e48e6905f210fc098816b0a62194475986e30db605f408282a10b2e1cb42f0882e82d70c140e581c9002e39a441e80a10db61b3476991450fed0406039810d002e008c0e581c91cd20084007816b09f6076c108883d10520404408826701ee30aa108c0a10a623b541c386590912008422d8461080a05fc42c80fd9ca603f20edc16b09f60284039810d033a029400b80230cb20be421f813103b614c47598ed50dc60e1c0be845b080a282c3cb41db821a005c29286e70fed05ae0398023002e06f40b58211110505ae03981db025e0434578816a8423076c097819d087e05ac41486851021076e00b8023037a072c0e48e69107a20e421f813102d506f632c8e1e82d7067408680a11d661b8c05282f902fa08ec0508531033a043475986db1c521d2c05282530dca19440e581c9002e39a42fb82f9037a1e543c9876d041e08440b581db051e18ac6388d550bbe093a11dc0a10a62029436d8e2904a6008c0e581c9002e39a4084810b102e208c10784050fc608ec1c3839080e745140e581c9002e39a441680730fcd043612e8291059e0b6408642918396072400b8e6904ba20b48a2875684bb390c0114251848a149400b424f893637ba0b1c2b30469008e01180170a4a4494011c0230396072400b8e690142071c14987e50f521fd409781a104ba08d465082b304a2093c15687e302c61f9c71d82a305221f1a156c2670fc109760e581c9002e39a412e4163887a028417c81cb038e194c31086e30db605f40b1872c8527072c0e480171cd209743734023804645143d481c919822f740aa8cce849338ec00b40238456072c0e480171cd20974011410f8a62193c71f86c1195101ce16c86e6804707246604017802e1b9c0394017804601cc11580170396072417382f10e66393c3d8402380e6005c0e581c910a2008c16682e51082393c3e2402380e602840e480230fbe1a340ec882b021e3c94420402380e602840e581c9102a008c420820f19aa099c12440238392330400b885103960724160813f0f8a067c18286e30046221c21f810f105604ac00b88510f8a067c40a80a105f200840e3800f0f4a03e408480f102fa093c6074249854e20aa11dc6e10e920724558914c82d71b6c71486e305f202940d4874b052605f2039c07302d645143fc81c7054e1f8c3f0878f02120b8c11d8f9f034a08d462e8cfd0dbe09fc2e3868f21f2082a11dc1cb1b5d08d60e58cda82d7005c0864073802e01cc086d1450fcd01ce8a2810d00e6005c2448477090a11fc3fc87e5046a193457883070dc61b6c0b581a50f2108d63af87e6839b13848b9416b81420be40e581c7039232846608cdb03b2094412782b10fc60bd40be81638b2e445203bcdc9066501ce03987df021e20ac0e581c9058204fc3e280a103b2005c42881c719420b8440a407383960724160813f002e01cc03b87b105c61eaa09cc0331fe901de050801703960724160813f00e601dc087813903b2008c174884b085e071c655413990320ba43d640778f9e0ba43d34073802e028403b807303b204368a287c680ef072c0e482c1027e0b0c2ea810f004620643f188250f5a067c217807680e7071c62a81cb1966072464f82c1027e0b0c2ea8023055a005c8a2807280ef2ac477740738fce1fcc3d4842f033e297c1df8eeb00620a0424f8e3316f5005e05081cb0042071c0e4800f228a0aa400b810d0f8e1fe40ec80731c9e1ea403b87e105de03c407c8c0e80e7451408680a1002e0aa43e381d90396071c3f2823b0fc2099c659401788ee121400b8f33228a149c1528072821b11dc24280171e664514293810c821f072c0e381c905860b0431b90ca821b072449f4073839224fc3f14017855202840e581c71c8601cc00b9147021a043c3c5889103560e3c3278e1d237e1e9403484010eca21fc54c882a821f04348d98017228e390c039810f0f1204e44418023107a072c3d1881100d20b5c5db82a504ce20a209cc1ab0142029421e82350f4601a440887a301420be40e58021001e171c152816b105203b407c81090d361a7409c883c821f04348d980171c8601cc0b1810f0f0a08d421380a10a62192c0e484cd055e))) (q (q (ReplayFast.packedGroup 6 0x96425f87fe9007149c3ffc55508751fee2498ea28ff30e5c19c47f78532402a3facfa30d791fce3bc81f68c03037c0124011874a145428685450021141e2fd860119f90a0e28382828fe3012c86b47eb895a2dc23f3c7e7112e03dc44a47e781e603d444f47e58fca2f642478bd68fcb125424d8bfc8fc706bc09f81608fc3107c30847db8fb622c23efc185032a034a3eec5df08350136026875b00e91f6e3ed89ba8a0f0a2c28347db871626fa3ebc03116fe1f5a3ecc11507e51f5e0188db48fa708f4271871082bb138c0ae47098d7a089488f84790e1213823e7c28b1b0d1f362c08272883313d41aa42f788320bda3e5c8ab071625f23e4d14b11711f1e4628a450716295a3e2c5df08411f0617e839f0c8d1efe6338c2104fe338a3dec1670f730c6c48b47b7850a0a1c61447b596de0a2c13f8d5e8f6727ec4fa838913f11ec621a842712a11ebe29d910a8e071c0c78247ad8cba137c73e47ab930622ac4c08a971ba1051e10f81471dfa09823d4c4a323211e9e075858716711e9600b84cd02c91db618082ff0eda19da3d1c5e90c2917ce29d83971bb60e047424461897e17cc2af8461075e16ac32347a18116065a0b6c19f02d91e7e6378d4b04022ed20efc4a303be466a0c3c3a50a3a0da202cc18700b113060c384c08b97061c2e545b5830e16d23ccc18723ad1e5e0c38c2c8f2b061c6f64793830e3752063c187018d1e460c3886e87df061c1f74695830e1a523c7c18723a11e360c3906e8f17061c8e94789830e47223c3c1871b591e160c3918e8f07061c8ef40ad830e02b23c0c18721191dfe0c38dfc8b03061c2c040e5830e039222fc18708bd1df60c38f1e8ef7061c6fa4755830e1d523bcc1871cb51dde0c38d9e8877061c21d45b3830e16ca361c1871c1d14160c385048817061c205456f830e15ba06ec18701b9191e0c38646832f061c0cb4023833e0b84361802287fb0ff4201898687fb237c1fe88e08eeb061c0e3860d0c1e143c72d83ae8ee7197c2028a428aff11ec2bf82a11ab63b3a0c3c18716191dc61748eaa8edf00c4800476d941a07644ed471780561c5a3b4cec107fa100c47e463b847a3faa319c0091ec508c61188ae6889700ec07c4447897e1382222ca57063a240a1dec3bd06a910b645488a5084e229a18ec4011499061e18e842d095a061c1e58aa4885b2cac0c3c31d2012061c2168b2707c201f455b442d863a4024256842d1fbe2ada216c31d201240ac5af431d8c6618ec18e842d0c210c760c38445088e0c7482a842508562582216c187088a111c225842d0ed20c74219851914c91da62238950885b1094215842d12c214644af444b888a111c225842d0866293a225c769030e1114225838912a5112e22284470896256c21289588ed31dbc3b4900d0eda0f8c555476d95862d741f0876c8edf0f241e38b5d0edb0d7459a476996ce2d441ef835d164d1406053852f0a02378a0c7c0351711061e0c3818f02c91d9621888c88ebf0eec2bd85e30c2918162c684370c091d5e2868515075d1d36287851f0aa91d1604b8f848cf319e47fa473b8b8e082a399cc4f1b56310a367c4030d9d1a6621786988e5f17241c84723971a3dec5d047159852304c1408bfe82b338940ac46c5841e1b1477d46e789be082a372c14102bd1b0625185268d6723a447583ff1389016602c907a8d3b10bc35944f98b3e0582047c08f09f2089234dc0b900491a660988e6b1fe2425a348c38f03563862346c0f507fe042c86283048d0b137c18c4643807e3f82260c4c1236900460088b068c570044488462980222d92310c011131117ae00887148bc300443a2435380220d4a0bbc01102ed177e00885ea872700441c94145802205120a4c0110291013e008804e8b3f004479745978022465a2aac011238d154e00891e08a8b00448ee45418022190a294c011217d13360088f3088a30044228448b802241fa242c0111f851196008854088c300446e0445f80223d22224c0111ccd077e00881de88770044718441f8022388a205c0111bb904460088110822b004408a43eb8022285a012c01100490ebe008848a86df0ba484b8ee90c110ade36f86db0d961b3415b436da1260242199c10b0ca6204a194c5fb08c90a0e1418c5a860f214c430885c85f7107c43c42f98c7215b217bc18d1e890486201812085af193422f42cb87aa0db2159c30312550ac623d83ae8267112409942af80723c8a156ca75158d0a8e250873a852706b4314429183524542147c5a1237909763298a3a84a3000c559424f80062c02124c003164509060018a7e8477000c5ac423580062d5a116c00315a108460018b5a83b7000c5a141d380062d3a0e6c003167506f60018b5282fb06845c94121833604820b1c19b1d7104ae1778722821b192c71641058402074a07ec3dd22c5008e0cf9110802f005c01186570a32387c23b801d090a003c07e8355072e373c1b440fd8046005c28c812a804705f40868023020a06f48a281cd02c61f9c3f180fd0fea188436d86cd1f8e05043f98f770fc103f607e8104839b0a9c8a28163021a11dc0e3847f039a1f1a0dec249020b008c00b8e8903920944082416b99e60f1c6764105821a08d40b1817d01420be40e581c703921ddc3fb87e7014a14c40d486511d6633046508af10db60ac41598671051e) (ReplayFast.packedGroup 6 0x2f32449c28b11263092136c26d0589263e62f8d0d047a2f8a4c4cc671dbe341a4c3cc1718be09fc66e49779af635941f28c3485670acc7e88a3086db0094242836c92e323dc07889428287161c0a1876692db00c481449618f160fd24a6c0e7032d24ae47089811d5625ea490c90d130a0ba44bd4915945a462448a48f593de23d450389e7034a0b44777491594ae167477748fd94ae23fc516895311fa27e2488c26f1f9a09c2184ca5711fe28b418489528f27295c4a98a2d18161e4a082cd8518fe2ef40828d7291db162c326892a8f27254c77c8a1e8edb1db44c040e581ca2efa2f5c11507e9159e00b85970b8e39921d2c6570bd6159c29b862908f908a60458228830f24bc4f582e913f900461d2801081cb362464085a91ae9035e07287928023034400880d71fb6061a06bc0d7002121de17189709077032c06481968f0f25a44b8896512da2dac4b74011874a0042342c9af129a222a2b5c83b0c8d0e9e1d3856a8467165c3bb40cf8cba17aa008c01112c208142b485191dba25848ed89610022081410182f9019e075c33b82330cba0a9c3c381af12b21a12008c01109be2582141c0ed05051a164768994874f248448a89b8802300441058960802300440da81b7019606bc2b48519046625641d34011874a00422b5c91113350e9e48b89c3137e43444d740119cde2584038806f0d0a0aa48ca85370ad208cc06980ab1d0a146400883a71de221da008c569002e00940088fcd046615ac05e86b3080e33324b0c2330ad625aa4afc6570c2d099662e82651941256e4df872b135d23ee2aa885f0c1a191a449c1fd181915ae1d280d103f2256c4af88930cba15ac61e88fb0ba20e9a47dc95f12b608cc4b085d10b8e35046338cf5050e2652449c56101a219742d382ff0f2e15642b084d709b63e8c8c085451126160470b86f71d5a07cc47d495f92b6169c32e82ff12be1d544bb8567233214e430949778a32257e1d2895e92c30fec7b886b292bf034432e856d0466256c2b48e87054a07e47d191811fda1af44ca801121e6469a4adc95b1e6608cc4d741d983b2263a43bc3fb10ed256e0fc83030555256688789be929b245c170899492970b744d04941859e2b722bfccbf0afe0eea49bc9c305d2245a490c2e305c22482495d0250615248e1f283d11acd24464c9899d21a2244a47ec64d208923b647389c3137e04ac48b48eb83ae07c43bcc6770ef123a635784bd21ce0cfa445c9af216a26fa43bc9c311ce26bc18489168f6326bc55e89be8d1b069434645658c5a18e42b246038c9a180c7748f9e88c3167467b4233a1fa222c1198f33215509ae13582aa846708cc28c8233015213bc4368017045614543d8855f0ab211844498ae48f6308ac054823309de1ec41d290930a9633e417c887719da0d6c76e8cf70842167243bcc5d10ee328481f8c1507c233da3d8ca631d0a29822cec59d0f62255c2148a5291c326144c084351219237e00b816502ce00ec2cf48cf99022efc1008d8891532614173897a914f243446e898512ea04ac4c048a591ba26144bb89751302042481848978c96396244ac78f23b20eba449c5550f81224617e8196911b328c5d2488b8a3208ce1d282330ad1184e00b86290c2521de01c84b503fa1fea438c80b027e21c2439c4f704451c264398877126e0b6c4a64233874a08cc11580d1127e136c6ff8fa30e1122264bd872b1301221e15e8816910b2a34589823d158d220e50c8a9890ff317467c8201174521f68ea822290ef0b34173894090e70b9417882d9143921c64388a3105b6284a438c2e7059a288a437cc15051633f2119d0fd09be01c4799822b0ea602a427782a7040639bc74286bd1dea006c04583a505f2034c16281af208209cc2be818f0a32202a0c7cc5d194233e467e8c15096a0a2c0c740a99f2602a411c823318ad21b61158fff10d91d4e3a98c5d17c208f467d486d95c63e54546486b8926123c6864117822e06446ed48679f02040a432c08b044d20b649188cf01ee23b2250c49d094226d464e42c9859217b4416483d897a4762361c2fd0c8e1b0c41e48638bda0b22430c8dd130226a4486485f8aaa174a42dc435227d21663cb852690af418c85148558cae159a429c4a90b96165208dc013023521463c58e52832b0d3c6ed40cd830a065406642f98c5a0be23c3c7790f0d213e80b8272909b43241da45778a7a14642bb45ab8b56191a425c05303e9013e009804e9093016419d484592f642d44c048418caa1e0a050c53d049a0284180865d107f155432344eb89d620f62f683ae809f0024027483b94da16b41d747b596de1ed48748c96907312041134837885628d2419c425086228da3b2c4250ec920c60d38898905f198c8e5482d8be20eba415c3e507c6365a414c4c1067916ae2d785ab075d05162ef81450841209e32a824d014220962db83ef0c51208e2db85c30c8d207e32f8e90903b2b9412f458989de0eba2a0c54101ca162208dc01b0235206e1ae80d090070934050830109de096440148198116385a40bc5bd0b9e191a40ac3eb090a0242409c94b05b2286a408c0170a520b1a407d0a502bd20361ef8d8c809f0054027480b901643fc4a1480b85ce0b944ab480980a2016c7084805894613bc402480788ce134a230c4a309de158410384611f46089a402c5270602)) (q (ReplayFast.packedGroup 6 0x295a375cfd1235a27f2372c59d11f91a26212843114a518d66038c0487130e2444045ef8a6214bc493457f8bea208a29fc9a1190513d6307860d0b5513c62a88c26899f190431a85d285130a245ff40e381c62532199c91f102626da17fc75705ef14e426542558556197c2d385d2823327f44f286d5125d026e25487970c1a149a03cc4951ce900be7d1802f007636a407f402f80f201ec06581190b9e133c08c85cf0b7a01e403d8399074600bc7d280cb05fe1bdc3bd809b080d050e4fc872b13d5046603c807b0196046444782aa823300bc03c807b07463f7403c85a7007a406c1ae8c9b1fb6415c12587530f0d00be08c85c900f601e41cc83a3023200bc06585c30b8e133c278876904a9046603d8079074600bc1cc8cad0232032c27a411985fe01e46568407023220ec1fd85a7054a032c06485cf01362a6402d8b2d05ee45dc8c58247127e1ec204dc2ff028642e459690a10bde20a2017d1a50b92469403d802f00f2032c2e184ce805f01e403d91a507320e8c1ac9181017a0e1c4d4805d054a13c42e185c70e2a00bc3068525104e1af40548332805f12a40178bcb15d2149c8d0847b0afa08ac3ee809b13ee0f5c3df44f58b9e133a17bc2f701ad13c617f81190b7e220c0a1883a899f0c3c155445f9d761d9a225d1350afa0ec607380e3112209c21aac6892389064e142819284ab2fac6838d3f18422624633827f0c7645e414c8ce2832709fc66d411f8ea61aca03cc11f00f22f9c0c98d2d18c6326c7ed8d2b092a344c25982551e2a29ca12ac079023e3f6c01e901b22e9064e08f835b160d047e03c811f0ba2171c56c411f80f601e4631875b21262bfc08f85c90896469208fcd2b1a06349c82486eb0cda133c653903f07b63072083c57d0b2901e603d8e37055601ec7d185a7230236a4849875b08be041c1aa8b07055601ec7d18255069a1d6c84985a7230236a422f8079023e15fc203411f8b92326c8d24079960e0d544d48079055601ec12a875b017a46042d3811f0f563dc47cb854308fa3b3c15083fd0afa064c531411f80f60aac3ad90930b4e46047d18da908be2c1c64d811f19590d5615585a700f646047d18da921261d6c22f8b0705fe095403c89a900ba0ec41fd84f506a90ec603d80bd1f462c1c4d4805d07621eac7b884f107fa0d521d8c07b00a241f47d8805b0e8e16c43f18860831f0ec458840798556169c03d91811f4636a4849875b08be01e4083c5d10b8e3f6c65640ad8456297a03cc2ab0b4e0bfc583807b23023e8c6d490930eb6117c12a8107193600f480d80790b920d6c7b8824b0ea629b203cc07b0eb6424c01e8079015a406c64d8b0713521b9454b8f970a7e11f41fd835b20b2092c85b893f031d1b963d9864511b22adc078889317fd041e58382ab00f63e8c12a85a7230236a4849875b08be26a45938107023e2a5c7cb85531fda0a841b484198afa2ba208fc5c30b92169c17f915b10461e243ca85bf1ea21d0c150846f205a17a42ca41078b8617242d382ff00ba37943d98645034a2cac20c86e511b20b84078830517fe309460b8c190dbe4124259868f0dd2047c335810b020e0a5a20cc41921021e0a595c05120fa3ec43ca8b10964f0aac2d3807b23023e8c6d490930eb6117c8d2457f9f2e15fc1fc48fd91fa2af44f58a3111ee04ac4a143559bca1ecc1aa86e50dae236417083050dbe1a3c32280f10249117e17f845e89eb13c427a8816805f00bc01b80331799261e505898685130a24637444b9b52112c03d4b2384fa0a1c63943a7899e12546fc418f874e063a225ce51015a112a55bcab718d5117e81f845f05412c367d887430a860402583c36514760d82580c28f08ca23ea578c0170875117e01d845f208121be4378c5c8137305c5e68c1b090e026a575c0e10895224e0fe889319612b8e347867495bb30741458d2e95a313dc27988229587086c3574ab7984a0a2c6a5471585fe169c3cb428385061c5244aceb711292ace8dd86b2926f24dc4d74ab18caa1852555c183070916ae17f85aa954f35dc5fd814f188d2a9632a885e938b3a3c7cb421b84362712505c039141511c623c847109c12a36219843112ad29fe517872b14a929d609f822894df30741f18d2e94db0d7c3598a6294cf014485049bd8c6e18b42e9433391ce26bc4df8333137929962428fb694c72fac69f8d3d1a2a349c8bc8aa718cd298667e8c1507ca33b252fc08f127d26267d7898894870f1c6d14a3b89560c9a22fc1af08bd236646c8952946f16843104a35a37228d468383df1a7523ee32a88fa84ef07240758277043a009251ac3d907aa342250dc4730a4d28662328262805f2f8c0178c16942f2fbc635823919f1282e0198bd093db10541b049e798ba3b7c67649c583da0eba4dac399020126ce6338beb047233d24d4c01100f526864d0828504f230ba4d0cd5304fe30ea3c3cf71054a1acc8bc8786813b3fd404e8083198d1f0632e87c08eeb147c3ba471784021c5a302c2ef0c0918ae00b862a905706943c245e187ba20aa118c49b0461051e23885e0816702cc0a347a38cb61e8a3abc0170ead1de61c68ea888d7075c3bc40c3871a030a18bc46b062d1e16298874e810b070c04241a1834230c235cc2370d711c4611e87108b6316c485d44d189d21e120ffc1ff09a1264e5ff8c11045e) (ReplayFast.packedGroup 6 0x16340a285c9080e2f0c5ad83f90f4e0a0c162804301c217b41dd414596ba07e411591bb0ed2148c1cc89a90aaa27fc2e1840a82331494121820b003e03441c3820d039221ec10b81e303ca01f40c38793008204641c384fb0a460d640a2840e80af07240f282590ffd007e121801f00ae1494106821b055a314c12b85c915320af414c8b5322da221a15ec3ab13ca316c13e8c6e84af314c3578a9918a60aac14c8f710ed233d46338a051759086e4bd898311563e244b940578456090c00f820b0a4a148c27781c909f6086c1538b5d0aaa17242038a6d16b6095c02b8b2b06d62d3a02bc1d70cee061c09f82bd0c72015c16287a707f10af62e485cf102e1df415e8c01129a26dc1a288bc84af13ec1c383a906b226841b58ebb122a2d3c1718426843708ac00f820b0a4a07e427d914f054e2d745368769237611740c487a7179626f41628b5a803f086c1158243042e1484292852309f61dec12b8259060213bc0e4801f0dd62d345618382803f172427d877b060227b471584c90b820ebc3b5801f0b05086e1158243042e1484292852309f61dec12b825909de07241f986eb169a27142bf821a87e7090c10b85210a4a13ec3bd825704b207244f683f30b861bac41945218486085c18084ef039208ac0fc820b03ca096412b85210c42160e37583010afe205c2e485850b062d622bfc30113e22cac75e857f10652cae45e805b165527c64f688331cf2170c099452189de072429087fe8ef7314c7b5877b169927b61d483590c350fce1808e79099227b41f947bf8f7e27c25aec20b054e402a561c2ab0b9e17240e4822b099238ac561878b16b2469400fc0ed003d2d6648a8b5d16b129c650589e71dbe31845388bd08d6f317c68582011749007e2e486b7003d2d764d1893096b7408480c8a6905052d664998ee71a092d5e10588fc96a70a6480c427b84f6064c62d4b519ea216fc8054b4f98ba33e45d18cef20a637da0a7cc0d029e2f6a05cc37f06fa02e48af49719cae3f5423d87c4922b0a8459d469983ee0a9c0f9440f8b3a30e44b886d71d56295c34c8953149e23fc48a840f1eb923f662988fc969b22441d488bd1687318c695820117511cd60e38734967731a47f58d08854331a46a18201175d044653480ff0222037c1504b3593ea22dc4f5816f13f529fe53f872b0f7e2752595cd79177631f42d48d7080a71abc0f7916d00a60e1252fc8ab13060e3c4c04a05840209e46ae469b866e3dc22f7c5ef20cd02d605a869a93a3014c1c149a393463fac52f47858e5628143c289d0964f273c47989fb116e27844ba8b2383463d5a583c38f0eb12b662988760957b19041fa4a9993f227ec4e788b71e4e27f2536c9fb14c629ae45b838f13f11d9e54c87670b7d29a60058ff28123024408a490b893e163c0ea43bf85a20efa419c90b1065298e47989cf13f620ac4f54a5f98f2353c1408d6e94873dcc6dd85851f350afe0cb82bf0f2928e62f38e98944b0a8c24f84951b39286e4628a59071a29124d0ca3113ba296441589029263268449849e584f20a1c5dc82011ac126864d089e4940f1dec4484a03880a0cea41bc78b1cad0c7e18f883693ef27f421b892e93cb321c64749339dbe2682406c80d1ad924c664c8c9319111eee3dd8d8a92572f245e083c917890c7e18f893107be24aa498c31f14863662485c90b07a60f546b7490b9b0e0f7c6b449078c5e279247ace710ebd23c60eb86b10cee0fdc3178894906f3b141658d9b07823692419cd831b160f646b547658eca10cc218852512651d9649884370a4a281a35bc3fb002e173c40b878b0bbe1adc55e872b084a10c43b2838f14d11ade41986b719ca23c403488b4803f0fec00b88170baa177c41b801f120e339447a401f921629ac4658069003d241e21589f71406241c2c68602906f27bc41b8ce4883b050420e49f785a210ac5124837906e28e24f6c78b0c41279631b863f0ad526de4f68e608ecf1d9c65f49a9992e3fac6cc47679e961d9a4d1c279050e3fac6ac49a187be0f1c64a41a193d627e449781a113f926264d089a304fe353c4c48cb29347303c6018c33131307f47f549619c120a0a4a6cb23192124de49b894d04fa31d24a6cd5f04f2325a49bcd871aa20a0463f46418c6e18fc320856a87630ec4139492b87923642178c2d905e2288a36ac98112f2261436a890c924f004c70b491f92a60e2c4a748fd924224aa3a2c1ab0e89223e447896a8f432f8467880bf1745022604487a08f1b037c3c648a9901624da43bc8a912ca21dc4b448d9866e101a463c2bd0be9224e4b7872b12d10b7648b82dd13451bde67e8cfb0bf633da0c3c6f7030d1f263e48a2c907b26044bd890d12fe10a43ac4393907a0ebc1c989608a07126c28181d486f71e2c1da405580aa0dea448c8ab12f625f40b78982911f22ac04b890c8beb13dc2fa488181c609ca3e5c7cb130121168b488448cf712fc33d486191ba100c4c04813834a45423f1c6b1217a46ea3eec42f118d131e00888b687e716fc35883f107e6131c85e47bf8a62419a3d8c0af1d091eae07382c68f2b038c13a473384e6382408946f78dee28c41778942878b36ac1e283d71f590f166d583c50e6515fe2e187890afd1e1e2408a1a8ef726144bd82d112f11bde1719122884f28c4516842714551a664a98a4f0d32))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1444088d681cf09cc13880e71c91096e12d8e84870713bc742427d84fa316a130c46504c10d463c289cd0f7e27ba1a2c62f0c810cfe0198532861b13ac163425984b231448758c0885fb2fe405f8bbe85f7194418691c30dbe05e457142a398720f746c54259986e1f3c63f42579bb60dfc2a1833e845729ac4fd4133803e149409984ab06ba059c193831b030e1e8462e8cfd182a0a2c44f40538d62186c029412394de34a205cc3810d5e02e2086c10d024508765d780bf17d9085e6998c2307a2351a104cc4f1b4e0f446d041a19faa05044b84195976a2ebc1e48baa826740f400f407580b60e045a8404f9a5e34a41e48d24804b03843ec401f803e0094026c209005d009600f802f0552009403a81af0f4a007a012c04d0a4a007c03a858b040607e4012822b09f6061c2e482a702660d7c0d0807d0832013a099c18700e2080c0fc822b019603241d18217043a013c0d04075803e051403a908f02cd01d600f81450a4a061c7b2804d040607e4012822b054e44d44f3804f8a7e26244c38c7900ea31ea026c2a9002e007c0ca807102660134101802504b236fc26680ab090a3f4c81080df058a18dc31c85ed009d065600f8607032a007c2928f65030e2982099c2a904ae007c09980cb0f49095e00f8133009a13ec12b421d8486005c10e425780e2032c0648217070e0a9c121801714c60a0c10ec21d00362c7c071421d87d60874137421781f215bc00d8b1e8267007c3038133032b007c0b38147828a423a099c04d003e3d94153838709f6298c1418e090ed5013e2658620809b007c1018f6b0a4a13ec1218219042e051c0998ed1009a18c473d8194809b013c7bc804c831f18e48458878826708341018f6b00ba063c3a39093015e2d8c71e86390f260974153847d07f604cc12b82831222101a12bcaeb05f5063e1018f6b1eca0aa415382b3031d051e00f8243042e08641018f6b002e051c29284fb0a4615541548257032b051484781670566065212bc30100e21d1c03780cb01920fac31c854108c9065615382a91eca063e0a2826f04ad05160069014820328941518c8f0922322a03ac4b30d7d01367e98262804b007c02680250b9201d400f802500a204041ce8a028203007c012802f0552131403a852500ba051408090a308f6063c6d98dbe831f0aa42e783fb00fa063c70586e4831f0a9c154827105660a0c3d9897682030fec8318101069a1b920a2c075003e00940178d5707320fb48848145099a3f1a0a2c07d0ed504ce4fc89e10f6643344794075803e0094028807500761724099805100ea00ec006874308f6394c3b5413387da1daa05ac2fd04dd0096012801f009b456c5338360804b007c02885250266051400f802f016a01440389093009a144429184c50ba6133c0ca834516220094851847b22122c441b083510036063a1a8c3eb06a20eea012c3371ec2446c1d783b30049063e0c78878868b2c347d88743069a11ec1da8422832b01f47f0908f035e00841a287910c5e2af205ac01f005e01c402880cb01920e8c1cc90a3221211ec15384cf1102007c34a84f917a61ed43b28c4f0bc2369a012c025016a0652099c5c313fe2ba4099833e828b007c0288075007614946f38cad0b862c7c0a241cf8ae20a042c781ce868b41b44244341840a111a05bce79016e02ec19d414b82960b1c2f6827284370e54543415598de32c40fd8bb482a72d545ce401f803e174400f812b8b8e28d2086c15302aa2f3a00fc01f1c86007c71b85110a46149400f84fb054a19841548e7b061e06641c1810d14be04ac83c838f20ee24044aa834513f504ae10d838f14b224044aa812b13f504361c1801706820fec086885e870723041c18980821b162c83b840311a604344794341914e0d04460838392a623fc52b89f9068b01a41778ba28683086c1a08069068a192c8668f2913c203c449a434594b2435450843419202240c46988f3086a0bbc8338627112d086e45188c5113604ac45b4117822e0fd20ebc58d130905ae1a0826281cb345469e85a91759007e00f91210a4a13ec072820b0486314c106821b1ed6090c6298217140d0396072801f0a2205ac29280e503ae1abc115818719de2e8c67c85a918b9075e0728525003e090c27781d7045607e40c38ced1fd631720b5c1b302d6090a12cc525030e33b467e83e5045301f460a41e180fa2d020ebc1b302d70594723822881cb090c07281d70cee149400f82590cbe05163c48ae881cb07840a28525003e197c20282ab0532090c7a881d70cee08ac10b82590dd603941848167106e05aa0f0c14504aa007a0a2c1d70cee1cd400f81e50cbe0514310878904b2090a0a2c243003e078432f81d70cee149439a81f903ca05142028f510456085c12c87990dd603941848167106e24c4406892b0b52358c4d18932861301f414189f6828b197c0a2425785062cd20a2ca370ba504666828d0f07923422066c3c5234234c41e38d06803f007c8528fc70a4a03341fd8119003e03441c384fb0dae29fc18440cd82320334121801f01a21a7c85281c90a4a3f1c1c3822b16ae1abc2918359122a167475d87c5056647643b48cf482330334121801f01a20e1c106887b042e149436a82b30f262a3446740cd8a4a090c105801f01a20e1c34f90a5019a13bc0e484fb054e04645ae8a631342) (q (ReplayFast.packedGroup 6 0x157e6348bed047a3512299c145064e11bc5c78bc3080e00ec42b80da828b051448444638cc63a1a16dc2db07c20f6c69d42db98420f4c61142d385a60b6c4f9899d059a27a216dc5f713220b6c17389e287e319742e985a30b423f2428a8510874f04fc52182c086ff0df412d837e855b07f41d3411b8236022208bc62f053a02d202ac4df00aa005c286854480ab045c2ac855f0f121e2c18f8561239a14740088fdb0ac2015483981170abe156426b85c70eae16044d989371159061638589270cf501567ed81170abe156425180170a1a01543b4890707e21e2c2a241178ac2137c57f855f030a118c582876d089e2c2202ac4bd0a3a16ec2b0855f0ab2190429982ad06b61e2c08b80548c8312f43ab45338ab2157c28e85c7055a1e2c18f42ad88fe0ab44b543f3807e3d02074c4a901d10cfe101802e851321bc3db8288857b13bc86f40c181820a42118d05910a908862cb9198827317a430b409d82ce3c0404e83591e0202741ab809d027219647808e1f072a40ba09ccfa1044204e4202901e827308847d085f7027217142434139927e053415e8139127e2f8c6868cc318be2b9c04080311fed04e649f83c718ca2fa46658d37027208c215ec14d1a12351466787b917d904e63a081388443196430885e70bc6398408cc119057a14ca04ec7bf0a4a027209dc227044211e42798301087502768c28f011f4211640b2813b013a19647ec88f4813b3e8478087bf06ba0fcc04e814d126217146308bd118be121c041833e87e73c047c58fa108b219040b2409d813a3c047d08459002e003400a83f2832b00c43548734831b00c40158b76813b3c047d08459013a06340b2409d9f4217244848e830139035e4dd89af116205bc4e0409d9e020e8c7c591851f42116432c83670a1e05940a6818b0c82219406b8119007206540fc82af0d5619f404e8bed078e2fa20cac02f159e0652232c3df08c91efe30c8fef06cd1ee609c874115cd1ed63328e7c876b02a43dc439d873a057c1da47ab895612a451a47a5855200ba266c4cd005d1e4e153802e8f2311cc237904e8f0b00bc5d6477d805e03423bdc2ed0c8d1dae15288a48043003c01080fe83b3262c0ec896489a3134436047659d5e425a3a6c0ad06cd1d0e25187fe825704ac3a1903f22f2453a3a1d139229d1cd601881d083ef402c4e881f68e632704458838f137d1a1628d801e8b5f0cdc1fb452b99ce2e841008c5a89bb2554451894f02de250a207cbd116ee08045f743898f2642d463b4105871201f40824389835e42940b24333a06628f2167c333127a0e2416742ed89ee0892151c647053e1fca082c011020a0aa426c84dd0ba20a9c2dd85cd103e0344407869f081e0a8c30988588547005c3f0875311520a8c70482ed0a55103e008858904950ec600b9057137a1d348e042ed87f60bb2082c10501a10bb635982a71c122c4216cc46f08e6213a151c28305da0a8c6c142bb8956007a12cc9470b5d041612c913704b23824082876a84b3041412c8283081e2652082c35d0209096608280110b11065e14c83b082bf0a6c15d8196820b0aa41d187530416092c852815f0d3e09640f181e505b226f48e088a9139202f48dd86b302090b661c383fb0d09096605e8b5d04b226f48dd91c10d6622a40824259870e0fec4ad410584b20412167c2cf05b224ec166894485b30b641728a148bff3a9476d87c48a0f17fc2838d4c8dcb35142fe8d468dab160446386468d63252c4dc46958ec2459233fc49b19a629ca320c753103202a231bc083069518c640d801e8c5b43b434244a189423232186c0170619188651790b514a90b3e4d88919059e2692309c017083e2ac20bec43302f90aee04582bb10721e522d7d13112910d161a283f8882f0ef487d8916877b0b7c175894285e30ed481c42dd85ba0bc44ab82db12710b7616e89c281d3170c2db8858811b03a4046409b8c6e18b404d408d811a105c1de448592361212149c2930b5d181e1498607034622ea303c2930b5e23e2301c85b2255121e2438c5f092a342a300cd2b1e2e344a2f6c3b50151178613c8c128b5f06ac4184193982a064c62e40b5816a1f3215ec3df078e34e2080c1010d6e282c19186f10cfe0a8415e840f14e1097e74b884b04bd0fbe2d783ee8b9f0c441898d8e8b3f41a4468458f887a11042218a5a8b130d7400f4091812246ea2c1c35d0aff147400f45438c5215541f7454188d607da072c0e518cd14fe6c284b51969036e07f8fe101b514ce69983cd1a8d14b628e8132867f0cfc84c452b9b0635f41e58c3689d719242754523802e2862169c2d3135911fe4368884819f11fc067425b89e6096a290c1cb0c0114460e485888a03193c68d44f980e22052275c38d0a010d4e2548352899f195430944cb85c6180a248c52b0a5a1a82242c9cb138e10bc48e446599ae08bc5fa44239d76179c7b38e16834306842398e56883333641178c84812306240c88090881f103c20c8423142d11767418e9e888f098c40e818b1ca9084e0408ff50e62084a211c20116ee08e45d14419881e398c676823917c5103e62f8c6f07be31a2205cedb0f0e18aa1f9c59f02c90bb64ce8913086a266a169c2df05a60bb450e43c584e61eac138410d821a2a9a06dc0db07f10ed627788d71de90ece6378cfd04722fca1cec4ef1dea) (ReplayFast.packedGroup 6 0x1f45c0442383f200bc629423f847e1ce21bfcf97011e0dfa210c67b1e2629ca20fc04d01a1105e20b899513d60b9449743f9807e41020f9c1cf03e50fae28d823087cf073c00f80e8876f34ac2598d128763126c24a8d4884b7073c12d877a875b3f7c2398fe4873b2414835419b833645042cf41cf873a2c5c2e381cf15422b1c1ce8b1715162bb413f80350cee2f1c587439d839e2a841f18b08839f2b1c7eb847f039d0e26299807c839f29dc57683891fde2c5c0e7903d162617ec58443899fae11fc5638feb15e50d8e1f69012867f0da41b38397205d0cf64918d8081fb10bc07e83e30796368a199c6a923250c6e008851d11610c564c2897912fa1b144864307817222f2000c4b314f201e439b80012161057624d815c856718f415941a78862069a08bc63f022d0c062d685ae8527181c22682928577145c15d42cf862a173a02bc01100ad09860fa847b038e11bc13081ee857f06ac28042bd86022c02088c1c711e100860108110839f127c0e742b38b0a0afa13bc4a909e909b631491c084d30044199824a84af137c2b6421f93f227d43d9838b098d069e0d384031afd07ce0448224824f19fc4ca411b92d60674275864912d625f4134869d130203ae830897e81bb03ac20280dc81d7196428f84ef0392046c31c80eb0a86046c31c81f281d7046c12d80eb09de0894047801304ae429c04e805700fa452418d8c531219046e32c851f1ffe13bc0e4811b1dea17a441f411b8a3e03747ff81c9043e049c22c826d03e617a420f8e1703da046a136c21f15ca17a40f9421f8cb2147c27781c90c1a150a0cdc19b033a067c44c41f38cb21852093c659024e1852080c4ef044a023c08041278bd2391470b8101801644ba075c5d101bb3ffc27781c901d6060c06e851f072219641ca8101024e20147b687810a86184a093cfff09de072477a917d0bd21e043a1410181ba0e441ac8423072a0d7432c851f01d606cc0c081011ffe13bc0e482251dea004c00d870d0bd220a444a83b7019904067ff84ef03922c02075c3ad01b9015e1998101207203ac0268057024e0ec2080c33300ae11cc075804d024e00bc10184ef054e11f44de874715ca09dc84e40eb81d638ec27783330f6204047ff8127024b0414155410181d6147c199812708ba04040cc8ef48203098c0f6880281d70ccc02b80dd8f5640e202bcb8f00ae0cfc10f405780ae04940f9405781d6149402b821f03e605a41c380dd07f6049c0e4835d100a0d6442290110201087e0f9874701d6049c74141258602049c082405783e603ac29280dd07f613ec71e80d10dae015c10f8f69024a0b3c678405783e603ac28f877d039203441f585251c2e424c057830109de09b402b81c11f9a101a136c5e9099209b431540eb83e603ac1598e1b1476007a159c58901d707cc18080dd07f6049c27786c1207212ac07582b3070e0af408282a102d2211215ecd4718d23424017807103f2398c672828b2082308a159cd2901a2036c19f8f6a81d740e425582b322ba0acc81c84ab09de1b040f980dd024e072410f80af0b3a3af47e280d10efa0fac06d880915d607e407582830c010ace1ac838709de07cc06e83fb041a0af475d8865084218e440e833f02d20acc1c442bd81ba16720f9c0dd024e13bc18383332072089477a808f0956002c00d83611d760e1c1d181f3216e07e42ce8d0918d2351c731828b01f2308a0f9c4ef044a004c76d86c11ffe049c15e8105036a07cc47e43338576007c1ae832701a10c1e292830684e736c41d781e904e50c1e77a8127033317a455840dd833206bc277813d015e0c040d781c9213e086401783eb01ba3e9a0ccc4ef14ea3f1a093c4a9024e40e40cc8fdd003d0bc603781af11bd049e2928199009a049a0ccc5c7033109de112801b04e506662548199024e40e20e0c0af0a4506662c180d0824f0724254865509de18342a1862908d6049c2aa859109f63ffc17882251dea023c742864709823b842118cbf003629a47258553226a2cb41ce82a70b9206643be8c5306360e1c1fe88e30bde243a093c4a909de3f7400f82f1044a006c7d182a722690456274854881b7049412680db00220e1c8768115015a0d8a092c02f055200bc15380110c8a37940e086df0d1e036c0088387024e00bc03883070eb601bc322804d00ba1ecc13b833d20fa11bc23c8edb024a1f7c47d412587f603d409242778b4a0fdc1fc85c91fc22582126c3870eb6049c2d2832708de428c7ee803d024e00441fc8fe10f6600bc153896081b7004401787b3024e1694126879300e201bc1c3875b1fba0c9c81d846f048e428c1fc80db04ee0a0a126c387049904561c38127015e202408a424d8afe0da2093c0110c8a1e946f281270d1e1b7c0e041278f4a00443228de5034a0ccc085805d0ed2049a0e0c8131c26295208ac3e700223e5c199802f1da2005c126807103f2080c3a390ad0c7e045400d8219043e29943698ca1038233ba08ac02f00e200441f590e5022a17241fc80eb1b9a0a0c3d946e5945a0e3c517467f916e025c49744c99ed613247cb442f81fa08220aec08314e60574271823d032a10bc33f46a98ba2015233dc4950aa23764388464183f200ba317c0bf1c050ed60b383b48b4302a414189948b0310d43ee4257872a095a26cc4d90c25141e37b85070dc9))) (q (q (ReplayFast.packedGroup 6 0x171c2e484a9002e164422485ce82a30f0467940e1853223aa02cc60d0a8500c601581fb03a1000e001815100620f841e78b6916c2038459e805902e22db202cc00300620f840a8816116d100c60a8805900062aec55c83c7156a0384556817100622afa070ca9501c105c60018493151e00cc2b28322806300c402c81510b8a2ae20a8c05902a2000a070c059000603840a8c3db07a62aea070c059000603845a483e1155d03860708a8f042a1bcc3748059000605440b08abf09261be20b0c5c500610546001803107c205442e28b6c82a3000c2498afc81c301640018b6907c22ae2046c4a90c1e143c26083ae80b30234018815100b2000c1908bcb06cd023601881510af6395c070808d00b2000c1908443087a179c1b384a90c1e143c00b856b08a229020a8c05901c2000c19080311e76106c1b3857915d10386383808d849e0e54221843f147e425403e4059849e0cd41ca807d066a197c22184411d1a101451e4003811a110c220843d000629241ca8a3c80930504305400380b201245548a8f000606f4597408792a603dc4fc4003809202340188443087e10f40018087149e290442e817102820dcc19b835306cd021e046805902a1000e0468059088610fc00181b302c20504070400380922c7402c9085151e00c40018443087e05ec311843d149e290442e8171028219fc0b088ff1182060c0d88a2d238605dc25484a516662cc4565808714e505de0bb845108f20c041c28345082a16b2024c08d00b200c4221843f088210f4256804906ae07345278a41149221740b8814102ee11440b08337155507360248151836605840a08443087e03861ca8a3e80932a3c02480e102a22c2a024c35706ba110c55d8ac1155e038421b8a9f09360122046c059151e0924128808d046a06f60a880e1888610fc21e894f12a641844a8408d829a2a3c12880e1037a08d40188fdd0482023438c871b0de61ab40ed8211045a0c942e2823a811b00c421f843d087217dc1e5808c81c308d41eb8250811b1fac0e9405995ea3fbc018ca8f040e2c640188211046a08b436283d5037a0f7c124805903a602341d681cc811b01640e983df0492110c8018fe304760cbc1204059879208d2018c08d1632110c018805915b62cbc1ab8ad716920d2437f86ad092e08f438e4059865a00c458c808d092e2cbc35a83cd16c2038438b80330df20c8c5a486e900b219ac0fe8b3c866b10fc21e91e5069a293a196c031011a2c6419a858d08862b5c6f586a30de60d241964335811a2c6424b803108860d5c56b8049169100c658c808d092e110c2fd83df07920f8c19a8031164a0d5c569804916890cd61ea83df0bf6125c2218b2906ae2b540248b468063023458c85fb092e110c018833906762a7c1ab83348677110c1ab8fdf08e63f945668049166d0ce61038b1d00b20d9a018c5fb092e2bd41ab844300622a7c19acaaf009308f457d4031a0062b242218031047a2bec5a5804915c240fc53e832fa0a60c92046c207162901661f683730676163c046845900b10cb61ab8b48864b08f46fb41db86b608540ed42078daa1c2458c83350d3a0c9454986ed15522cbc10a86fb0dea081c1e48b24840f092419c8b1d040e128c8028b30840f092419c8b1d08861104802832f065a38145988047095e2b7c2b084e1040e29ea19ccfe507da1bdc23d848108e6122419c83770b651c2634e8b19093a1be43844717a11e2a0a384cb1907be2a6a192c6d506491a7636a869d16322c841ef8b488def3f941f6847b0ff21e1a376cb190daa0f941f18b2e8dab2c641ae84ab046a3f7c362c3e304a11a761ac824e8acb37cc80243358b06093a0fec44308821bb2024c4b3088611040fe804903a2414419a4537835246aa289c3951d91142e289850b0b9d0ede1c3877c83bb12c40ee42099f1e0822151d15f054509b61d08519002e2bbc2b285390a6e09b2104c2090d3a19641db839106ba3fbc30b85e50bd20ed411386b18016373a1dbc5c90411085e10b83b7183e0f24614420984121a7432c8dcf001a18641ae835b15461d7a104c09d00fa1ac42e880fd841203f48b08c288b5716ac05a46b1a33e1a7419386b1013a01f430c80dd07691ac61d090f515dd15961d08564841303f41048c2907923122036d04d005601b234ec51f095a18621dbc21707960f8c69c41cf98c634ac5d483b70e2d04960e781248cff073c8694089839e0222074c1cf01d113460e784d0820b073c082467b839e1d0a0afc1cf02bd0a8e0e782a28cef073c36a4647839e1e321c9c1cf07250dee0e7837a8c8b073c428463f839e1e52071c1cf01c518f60e788588137073c04d462b839e2b42303c1cf15e108ce0e782328c03073c41d45ef839e214a2b5c1cf0ad5173e0e788fa8b97073c41145b5839e205a2d9c1cf0ffd01660e780588983073c26045af839e172a2d6c1cf0b69167e0e787988b3b073c3cb40c7839e031a2c4c1cf0f1d16160e7878a8adf073c3c4456d839e1d5221dc1cf0875150e0e785b28a0b073c282453f839e15ba299c1cf0c8d148e03488f68a2f36145de8d690a7e1d8a280cbff183230942d48b8089eb473c29144eb839e1dd2264c709099113a61a6861a8993245c4a086b0898f073c3bb449f8cca14f4581447f886a1dc223ec7530f7910ce4cd8433084a245c6e28998885f) (ReplayFast.packedGroup 6 0x2cc73e414f915205c467b40b38a1a005c05991930cba14542f7885e82973dc43f14127893608f40ca411b9bae0cc208bc40d201d044e100842081f30e1c0bb40b38a160e92021c66103f20c3c73d8183008602cc21180f9022618cc38681f51f520982089c2891ff6064a07cc66103f202cc18781b51cf600bc093840e8167010c330830f036a39ec72181f9005e17442e380b300aa45540c2859f04ca20740aa80b504562c9a059c1f9005e02cc25f870b0fc618cc1448753115a266c472899700d210045d640b383f200bc132815501660a247b980b5850e09f2021c661061e05fc721801703f200bc02185d1016a456407c82c102960b1c7248f0d1c12044c1cf86c1032d03e60fc802f008602d413285c70b76198473d8017022e131c3e08b0301f217c42f4870d0d820a243a9811a822f07e4021802f016a09942e386611cf6045c88f870d0512046c8aa87528237245c0ec814e822f010c2e88661061e05fc31c82c503f202d42e3849f17be38240fc802f22b20b2c0aa40f98cc2131c58182ec816b171c2dd8661061e05fc73d80170e16004c00a863302960a2470084c70f82077c059c7531329010e330830f02fe07e4211804303e207bc23c8013002a08940a5404383f2108c330830f036a05fc73d8e43005e02cc08b81f5002a052c70080b50086395407c4117884619842d184c308d6382c2f48661061e06d473d8e4303f200bc07cc2a103f200bc46a8485031601a45d18b8d04722dda01cc1f1084500b6019802d00722dca06ec1fb040e234a066c5970a09022e4c1898511562434447811a801713bc35e808b044617a416280cd0016015c35e801b08e6128c59c8226819b015c35e801b09de088c2f4808b058a004c32a800b039209cc11385c70c29002e35e800b00ae13bc742801b01ca03e411185e90026033406e87c30b9206ea06ec0e5055617240af88410ba20a0c8af842312e903363fa84ef044617a407286bd0116004c04781c9070e1eac06682ab1082156c8af80dd0bfe20f48aa8c52819b1eac27786bd0016006c04580e501f2088c2f4808f03921f0c32d8117061e16ac0c0855b06ba26ac1fb85ff1c5e03320ddc05701ca1e8c0afc2ab0376057a113d1490d79081e07980f711e507ee07980f5125d05a6008804d0b8e041425c915302d2092c3a9817a82d3171c02684b90022041423883990a9205a41d180af213e454c34f863321421d4c12580d30c5907ce787867710cd07b616d8c1707ae341a0e0c87d044d065e49f86b282d7005c26b84db0cba1e0c2ef85a70876137c27b86770a8a16142df88e91ea205aa0c8c04b0709062e2168581119210a446541398cc6095a044c5930111039e0e586010192032c294863e8113039c09c857d0bd2412c0e0827500363c3c49f8271206e02240db824503d904e632a861701cf02240bf860d00ae0b1c81b8269076902262be80890c1a015c07382c7206e015c29283b481cf015c0c5863f214a20440174089a1360224225857d0c7e17a4420408984d215f40c581391c9240dc073829901123b840f64139832215f409c862b03e50226044857d02721d32044c57d02721d4c0444139838202bc0cb4089811204e47fd408983f60a6c044829d04d2057c32a825a83f715f4073829901ca0fe4122820903db03942e488cd0ece1acc61041bb88b206ea0ccc91f114505967f58c6c823f005c22440e5813a3a2400b81991f1e03940fd802f045a0aac2db85c70caa164c2c88165070e081c11a85330876179411d811f0b6207b427a423ba2723ebc449420783f604e20b2c19902ca17a411a85ca82cb03947c7802f045a06642e381fb013a05946938cf11a562ea46318f350402236c201896e82cb3a240728f8f045a19540fd8e1f02ca066400b85930b6e0aac04e82350a6610ec11d8f690d3621cc51c893f040d08ee2e38017074a22f211ac1fb213508b62e4819883f70664306860f01ca3e3c00b8e8902ce36dc15588410e2a209c314901d03f6457c81b8fba81cb06642db81990b223e3c0cc80e50c1a183c299859d02ce08b47958db7046a12a400b8e89013a0ebc24584c3041617247f18b111b8a081e3598206845b06640728167095218343078f8f02ca005c116423583320394254860d0c1e3e3c0b2801702ce02a4116c4ef045a15f46dc851104ee12e426183ef2292447a116c0e509de3e3c7c68a69044d08562be81928007000c17a4211800619c209dc0030e59039607281668273195409c40e594d203947c78199002e19542c985b7027204ec49f40e5a03a3e3c0cc909b02ca02742e489591ef2164c2e385cb04161e7407242079a7633d44d3843283fb309c1f08d448327064c13d85e117fd07ee7958a690d79074e29e8256836312d47a6419982ce186428f81651b6606c400b809d1d0606641ac8ea7070a2a240e9820b03b71e745584199a07a14640b28685013a066405481da83331a140cc915c83b71cc40e641d38a1e12f433d41cd9a0634bc0dec3df1a5106c60d881671f1e05940178ab10bc617a481a8acf0e4626520d8ce830c32147c744865502ce0aac42085e90c8e18647c786130362111c2f641b183da17b20bdc289132905960d780171b660594266909e81a70fec55940b181a2034c05880da82ef418c06d80d082e32a3452b843712a5058632e85b70b3a)) (q (ReplayFast.packedGroup 6 0x2dc01786308323026c2e540d38da617a445440b79c6e015c00880d30ef9022e0c8808b076e297c01780b681170e1c1af857f070e0e44844819109f6022c01790890afe00941c888a910fd06462bf838709a206443d4839100ae0dfc45e4191a2aa1aa423885d1003e1b040128073098e0e4407285e9009e1b4c67b8cf5089e02a44df40d3832202a4069419183be064402b838709f642b421189830152236c4b4882b12c5077e1ae85d100e5034e017869f070e0e8c1cc805b01a6256a0e4c60d0479071e34a862083830e3462241ad92fa22ac1c6898283171974500410f882e2f8443f888e80ab01cc012857f0f560154102810f07ce42a4419410f838e143c14784eb154901562bf87ab00e60a9c0128055021e062c072807d0469062e1f387872336149c1e28ddf05a620ca02ac57f0f5601cc2e384d900a9043e0e484ef00ae40e48a482bd044901ce017857f0f5601cc012810f09a20d04072841704c9043e03980b7a2720a841e986b680e715fc3d58983070e009427d897b00e625f429791710ec22434072887680e7260c1ac838709f60e544c081ad0e9e14c44b9861b1d2a3dac05b83371005009627d81b91c6e0aa41528661004a062c2bf8043038207d44c1835900a63dac4b5897311562604039810f111e083c6de418b804a0aa40178e3703720d6c1ae84ab03be062c0fa814b8f52052a0efce3703720aa4152802506ba07042928a5f0cc239ec03e8e5d11c2311a0e0c04303bd0096152851d00860aa400b854b04a600940e0416b8a4a005c02c837902d507be02c837702d507b60f789c50071015602a84d083af0b6c0f68d08838301f44b58e5d13250586721876a823f075c4ba4025a22e0092066c96b07fa3eba012c0250ed6033428d856707490336152811f019a171c0f984d7167e070208fc28f07e2164c2db862b02c2047c3da877f044500962de85c90ba2095c2b683eb04b61464012425b8aee088a12bc3fb114d07be0f7804e84a73c744c142338b1a03d47cf86df0d920a3436e87510dc61a5c326843706de437430285d90e21056621a815882a3004400b85d100aa1d4c12981510cae16e43ed804f0aba08ca0a8c25302a2174402a875309be004412b815f805e057a12bc2dd00aa095c2ae80170b761f0212bc011009e1f6c28486651151094e2e880550ea6054426f80111c860e840178391159e22a45d141518ba2039426f801100aa1d4c02685c7159e2ecc5d18bb50bfa270a091ccf502a233b2047c08f223e048a128c36b204d093e25482770a4d09362ee83be84931564199411188e6120423d90bd0221091684b8ff10825001e3a5800704a504861c7812102f21a42121c179024100962b685e90efe14e4267401b803600920d0c1a10839090603e87e7182a090412188ad05ca227a121c2e105be245a120c8b5115e0bac450423d8caa209211dc0b51b5d08e68f1807c832f0b540cb41cd870e073211ac243076908b60d282fa82b31d14782817502b21c82113c0531ed5058e84b82e91e72058a10cc26b10c5081e05c842283eb0ea40fa41fb98de35346878bf30f3e18ea0fac8bd009d07c60f8824a83e713cc27b84c683e300fc2bf41ef94be3bb43e541df94be013a016c02d15ee2e440138bd483b30b4c44541cf80fa06bc063403d915200f20e6ca9701b506f647b88b9145a28a4034864b1069042e7bc820a8033042c00c41bb938626fc23f89ae836b19341a38f4681630e1c0584197825e3dd20c8c19105520a94021896a832302a402b8752828b0d74027403d828a305401e903b02ce1d4c12588cc828b01f401782f10289048e0288190809f048c60e804f032e349a091c04f1a4e048c68183d31a51048e0278d271fde34bc1ea8d28809f013c2e281b52006048a0dac04f0b8a0732027c1bd039e048c0dd8ba91a56318c60e804f07da0ee4670827f209a1aac1b1800d1de606d20e7c1bd18c607640e741bd8b9234bc0ef803f037a340a0e7c1bb039d077e7f0804e83b3172456e404f8b92013a0ddc1bb1c1a06ec7ee8122837700ec2e48d2f0712340c1e68fe11a4906d669586ef1a0642445d4419787ae34a202cc5910a3e143c00b8451075e13ac02c8474822b130c08a418b88460c1c5a14185a266018c4a440cd80aa1564066418198da0a0467441778fe2421a05ec469121502b627483a8815710147e0407f849611f200eca9d00a200f400d801d00fe062c056835d015502b603f8753030901fe0cb801d00362a74028803d00fe0d6c055c05706d901fe54e802f01563d6c03f80bd03f23f6c0568177030231ac631824d06d60d3c630873d1bd102b654e80ab005e080c0288e11015a0d920cbca9d073237c4193418580fe05dc01781f9153a3f6c3f28bd103162f945f68a69179a04a4353873f0309062e0558f5b06ae0d3c1268be6830b37842fd8fdd17e506063b78a7282ef2a7405e802f03f23f6c6368bf1076225b20b5c09b0c1e15bc046414b8f5e0df2059c53d0cba02cc00b84c709ae137c0a5825f09ee15142c285c702d621d403e80fc82d702cc26f82ab029714f40598011002e16ec3e0823300aa137c152802f02960b4c3a9815f959e2e8a0a5c0b309ae136c00b853d098e177c2dd87c10b8e08cc02a84df0cba057c10c816b03e6052c1bd80fd20060cfa0afc0b300aa091a059c65d0a7a) (ReplayFast.packedGroup 6 0x2ba42bc82a70b9601ac45e83812259016600f835b0016010403d817703e9007e02a800b0082005c03d801f013602240fa804f07ce08ac02c808d15120852044c08900f6010402a81f507ce05ac03ac00b00f601040fa805509d601642bd85c900e90226016873b00ab014c0208133001601ec02a84ab06b601ac45e87310702117405483831bb501ae005804e80ab01ec02081f500f601040298133001600b4027873100aa080c7b5822b05123de46f3808f01510156020807b0016014c099804f0e6200b40fc822b011208145c3805519da2e8c65087a100d50226020800b00f6014c099804f04561cc41b5802d03f2015467e8ced19f22e8c24e90910dd206c43358ca1066233bc11d82890fee0a643d38dbb0a8e1e1c2f185b5063d01561de80e50fdd002e01682a9005a002c03d80410752080c7b5858301120d741c384fb00aa0a4c1fd814705120d42005c35d0016174402a400b805a0aa4020807b0b06002c1d4808906b20d7404880bb1ed6186c20580a10f550246020807b0b06002c1ae838709f642a404883fb00a90246310809115b214c451688b90356071a048c9d50e56276a005c07b0082160c1d4808906d60d641ae80910c36002c05b8bef17c62ddc05a86e9212102de05b8cd11a96347c5d88d0b16aa009c24e84d4816f02d437480b7212234046618cff0106139c08d40b7976a2ebc1ef8ba4816b19ac37980b50662054c5d340b59a222d546624091805a082c03d80410752160c044851f03b5022600b81ef01d101060168041020a015c05a80c9019601c41ac8583016e14fc2d081cb01c613e40c480e705662ac43c34041816a02dc02b802d008201c406580c90a7e08d2020c05701ae022405a858301360b0c05b8e37005a01ec36980170a1e171c1cc835906ba07e40c881c90b9204544d5807d0a2e0104048876881af02d42c180e8816f02d401680e50b060bc40748104816b00b405a82bb003e03440388dce816b013c05a909300ae01ec06880db1d7e03e4016807100de38dc4ca80b70a3e12a445482890a420eaa05bc07b016a38dc01680d1132a424c02b80db01f202dc74f80d70582005c11d86d30aa633f206bc0710112410414440b780f6034406d841f039a26d4276852700f619540c884c50ba6236430340b580ae02a203dcb8f00f602d406b80b7041201ec2e4805481af02dc397807a816f03a403dc07b0956373c006835d1e7e14b4104903d0f0e02dc83083bb042d02de03d835d1e7e082429684fb06b612ac3c3903d02ce22a46e7800d064e137410b83bb1d7609d4120810d06120bf203dc02d055202dc00f807b1f8222a40f0407b8cbe007c03d83950a2608e445480d680f7007c03d88a900fa035e06e8c1480f7007c202865f0b7a16743c384fb0366059c7c5813d1cae0b4c5f080d7083224c423287ba80e70a9c0164053855200b6016807b0cb2014c10480e10b9201cc22d40e1805a01ec10480b7813a01f48d2407b80a601ec074807b00a613443c3802d0cbe1dcc05b85bd0c7a12ac08c8e57234902de01681b904a901ee016807b016b17242c18a8680f7014c01680b70266007c1ae8f3e80a7147401683a11de2145428c8663016e005c79f8ef702fe014c12482f91d0e038423582a300261af416484c90152057a029c02d07423cfc017851d1de214642a580b700a613240a8887f02be31745d18cf919420e6c24a831503fd014e01683a11dee060c081817f0cc6473479f85150a3a005c2e8814902020862016c02d00f6160c027402d821e01ec027835d00aa047c03d804f016e043c1ac81f5005a186c0298e9509de005c2a3824f06ba02862e08118805b043c05b81f5023e01ec027835900a60d7405084fb0d5e0b3c0a283fb005e00b405a8983130222ac4b9886912d502d61fd8299090e1adc2958323038a1ba42e482a50f3e050c14980b50ae2071c2488620828b01ec027810f06ba015208fc10f023e0d7402a80a1084601ec1fd888907f6043c05080b7023e160c211898307523dac03d82a5028a25bc46d8acf21aa259a0a2c981115621a44b9411f80f6013a087c07b009e14740c5814b03be147401780a10316052c89c87ab023e02dc03d8145021e005c27d829f0532167429985190baa00941cb8293110642a442f844511da06f20c5c0a1005e062c15085c9005e1e7c1ae83df0d6d077e02182aa831701ec1fd854b0a32222412988a6823f14740508423029614644b585c90846047c1d9414b8a321eac03d8145021e028400b84fb0a1a0094155885f0f0623744c2897512f6162c2ea84ca828b156c027410f8ac6013a050c07b0142158402740a180f617440a28073009d022e29d833280f7043c045838700f6145428682f9014101ee1c3808b016e052c3e58423021e01ec152818a817302a43ed407b829602dc3e4808b0f96108c05c87db021e0e1c17c851903be01ec0c5887f05320b9c16682c51445077e28c802f10e221fa0a5c38701160c64087c08b070e02dc45e8a5f040e02dc05c8731117a022c1c3807b021e11bc0a588bd070e0a940f6414b870e02e404580b7117a1cc452f807b021e147c854887e821f0d6c27680b70a4e05ac0a580e5021d052e3d1915d0151022e1c380b709461aa445e85d102960d6c04540b985760e1c05b857f0a3a0d6c45e8a5f0172052c21140b78022)))) (q (q (ReplayFast.packedGroup 6 0x22c00882a905260a9c011802109be1974312805300161eb40fc8387004a1cac2189076804b053452b88c113be29044fc8a0d11fe193429b858d05c63e74084868d01ea1b7c37186db14920e7436487051c52169484183fb051a3c8478c85d30b2a08bc24681948047008426f865d0c4a0aa400887c9145a28c42188011055222e40d584df0cba18945138a311e06014c38f87011e420d0c7148f19041a0294325802d0046250c03a89af215208dc7d58ecb1456175476340238022152c15488b90356014c29a80a51462211c421814d0e063c147c38159086a0094041871f0e421c9404a8e291c4a371c78c8c4509ce001c4f5818701dd008626f865d0c4a0aa400880e50132008c3e48259145a0a9c0108a090d9e23da011c01101ca026426f865d0c4a008c4a9819912a210943ac40238022026426f865d0c4a026c45f8023043d026e04c809b002e0aa426f800b074a0fec011814281372a1452740998016179c4af40538552002c3d6865d09be004445989d500a6277407289250c4a275c13689db07162a12029c00b0f5a0aa44ea864d002222cc0d484df011a273c171830b0dc61c9c47783a1034e276a028c09b120217240288a2f0132255402989fa80a3026c1fd809912aa27ec71b88c3120203d40728a590b920a9402882a9141e260c08490310cea295434590950ee61c3c5288f551495014e0298a59034a16341718f9914aa425404e8a5114b210ac0da409b93f6240404c895501ca296443a8a2f05c63e647e08a54813327ec005814d01ee026417082ef05aa28bc52c8a21167e390c52a89010b9201f42018c20813327ec07b814d045101de21b90dc80df04242cd813b0aea0a5201ec00f00ed00763218d36801f01540378fdd001e0074027806f01623b8471b91e300790076008800b003a24fc4e081af001e013c026807d132a23342788ab6803b00bc101800f009e06dc06d8f6b030601bc7a1801d06fd01be007806e81233dac0fa408f89be002c86d408d801615a2045c00b113902262e485c31d19021e19e8c1480f7003c027407781a2003e134800e8043021c3ac892c801f0084072838700ee01ec395807d07f6003c0eb407b804238dc1d180e500fa26fc47f89f9077a03d460a4077804203940108655001638dc03e892d0c2e034c60a405380161862010ce37215238dc1d183870042014c02bc00b0ea5008671b800b001e0e8c02b8387213e02bc3a689591115003e007835d0ea5003e1ae824b1c6e003c1fd83a3070e256a007c0570022003c0108169094e171c08284710b9a01dc34f839280ef00842e385cd1d16003480181690c8a03f2010c021007e0d7403f40219b9e015c7798357073226f4239846f1c6e04942d38077109a03f480e8021039e02bc34c40778b7e220c22f90ce801f003c23b8dce80e735341ee8c2680e3138c2598313091e1a8402383130de619a418b879b069501be005836880af015c03a805700e600bc03880c9019601bc0a6800b0a7e24fc0bd406f80ae00bc03780cb001624fc46f891680eb002c123405780ae00bc03880c90196031c03f40738b9200bc03880c90196031c0eb802f00e23bca028c5d100e6171c0288cac80e7198473d807c80d7002c125815080a3174402c81b9001616ec15282a900aa01440ef80cc80b3002c03f40558016092a028c017007e190c2f583f51b6e1c32002c0050131012e2b0855d002e195c11085430c2101061aa81c0805b06ac03b402582b2035200fc12f033e0b840848267056e0c2c30e861f0906065a00ac61d0c4e155a009c24508221024775400b801600b400a801f004a039432e82a70552004c1ad90a90081004e025800b005a005400883610dce004c843404b8016005401684df05f2004c02a40158016004c00f80e5004a00441c380151de214540168f1d02ce3de405486e712b2076409f830d03d20e9a00ac01f002a009435e8a6902cd005600a800b0a7a007c0168ef10096158c00980b300a2079402d87571b6e162420340518a7a137c008826302163f4a025c00b23b600b200ac00b072e0052012c51d00150056045800a8027002c01680150dce07ac0f181e7002614ec1cb81f68027004c005802d002a1b9c0f587570ac6156c2c285af06ba0462009c0130016147401680150dce078c35e801f1de2004405c804e802b00b400584df00a2080c00880170026005400f850d0a2a016402581030a3a089403980250aaa0bfc17b81470b921974035813f05921b0c2c3853b0ab6063a035c26f0b410096005851d003e145428680e5002e00b426f80250cba155442f82ff0afa16bc2bc82c305a6010202cc0092075007e005851d003d01568ed865d054e150200fc00b0a3200b4154801e80a706ec48b401f803e002c2ad802d09be20bc0a7401f805a002c00f805311520a9c32e804189be152c0fc81d319da33e45f080330ff62be42598ca1201633ba00fc00b005a137c255801f0272118c7ef83b50d62447a00fc02d0082007c154800b11521e8418d401f801600b426f804106b60be400f87eb0b92106c012818708c1010601682a90079007e005850d06b600b4373801f00b617cc054401f8016013c1ad84ab1d6a087c7ef82888017007c005835b00aa016401685c701d201d4105400b80aa12a400f8dcf00120104292835b00f6016401685c70016) (q (ReplayFast.packedGroup 6 0x1c411640758086295c03a805c80fb01741fd80430372295a03cc13120c2294a039c0430032295a038c0f100d5017602e80431c86295a02ec05d0086295c0288a310ca201cc4ae405d80ba28c4064807113f901ce079806a80e3014432882a71422042407a839c80d700644ab404380d6017448180510c9e02641c7804307f601c2021c90300a2193c04c838f008601c606781791dc9010e481831d0b4a01ac330844d013201441c782a9130a0a945088b2313ba01c4027801d0086089c01e837501763b5c1a681110bea14ca038c903130a014404c838f00d60a945088b2313ba1134036ce95003901ae518809900a20e3c83a872a80bb0aa4064401981ca240c3338a3100a227f400c80ab1499006607a83ff0031004600880d080b7004406640518022014201ec0110079006e008801a809b00444c1403f8022270201cc011015900de00880ae806b0044054403180220972006c07d1fde17247e0800b00ae04ac0088769016a256471a800c805b0044058402b8aa20002014cbb50bf62eba011c02300fa0a22011c50701ca1d4c12589c28043004404e401d802202d2002c00b01660012007c23b075609e467540058ea6003c002828717c2003c3a980050502162c000849b0ba200741f9852b19ce1c8c03e8113029a013c0ca835719bd00762e8800f0ea60014143887f0ea6003c2e8800114e61a9433686a70e7e126c31d8d0b1676201c3ae400f8002003c2e4801d0ba207ea00ecbb52006352c3cf8113009e0d5c691815d1a8d003e3a9818d0002126c5bb8bf30b8a103c0e886ab0dde3fbc3948be2800b003c0278001092e06340ea86a50cda1a9c39f8005200600742a883290a060a84016401d800a003c0278001092e06340ea86ab0cfa400c01f8bb11a862fbc6e9814d0792373469a400f800206340029003007e03b41ab800f0bf6401c1e48fe11a31003e24b818d03aa1a9c39f86a30de606fc5d782a11a8634745f681270fae1f4c27186370692020c11f819d1d8604c40ab86930e021c4c038905a800b00040028d090bf62e940158be3131e02f4761400587be157c76f4001800a35342e48000800b31b40028bb30042000401781f900763d040c083891cc63432000c005176634fc0118d0d0002003c68b40019a7e008c6868021003a34fc1f480051766008c6868fdb1a9231b41d886410ea60002011c005176600847f183c11a6d00165f8802318da0ec4015805d22d6352401487531bee16a415680790d461aac68b8caf08ce1bcc33e8005009e0d5c690825100b500a6011805d22d61d4c04840238ea600440118d0d18da412437886ad0b8e12846a682af163600c40fc8181195e1e441a04023a00600866138c6d00420a1467d4021984e008469f83d71a89008601a802118da008c5d98d49006e01b468b8c2707ba34fc0118d49184e00845d9802907a234dc2e08bc7195d00de61380211766047469f8d4507c600d62e48d4c8047351461385c707c63532010c0211a7e008c7ee80728043013401781f9184e31b401086f10d5a1d4c0634021984e31b401a8d49005e07e4010800f1fba345c6a6828b2185008e0fe8d0c80433434613803707ca35342e28d4910d60c8a008c01100d60a94010803900450046035808d070e008400882aa8147028c062400d801a032a042c02f175d001e0428679014a04bc096800681ab171c446915907b20552012c00b004a01fa069c0650d71034679e8982804b039403e401783520092006c00d002d01b6100806c819f0e3c41091be819b1b9404d40cb83e203fa01cc00b019e03ec01c40c9920626140348098818f0ec409440b997062d4a048c1651a1900f601e8090803700f40d64017802e006a05bc017034102d601e81f4815b00f405640b3807a051a058c03d143502be01e8a5e815300f44484063807a018a050c03d159d027601e83a8813700f445c4099807a231204ac03d1155023e01e88b0811700f4459407b930a10dc486400f801e2a72029c02100a1012e1888e07230d001601580bf000a18ba016c4671521008e0b080230b8e005c00585c90749008e0058231002e002c2cb8dfa8023013c1d0802300220084027807b054a25ec45c8a2d11ee01a40728a310c960e5c51384031c4d008e152807b0022061445c802112f6013c47b8069005a3114011402d802223dc4a18a2d00f622e4010897b0d061a3c4f584030da10046010807b06060044029819b005a260446088ff12a601a40258dc70dc20c1417089f880a70044010804f00f600b44c088c111fe01a41cb8a41014e3dbc0728a568097311402783971481004639583fb0022012c027401180f6194c00884310eb1004600888c48097002c00b804b07490046029804f0cba002c008808b0b721f1a045c021130a240c03480531de2255c079895d00eb0fec5434053870e00844c28397148a029c8e18902805b0e840274025834623da011c397144d008604780230042137c32e86250a960aa40fc800b113a46641c382a7004a0f0c3ac8a0d11fe295c2c6810901ea467432682e3049a0e742ed8233143e0fec3b48a4f12a644ec1588732804b00840b880110042137c32e8625004a00b402788bf08561f1a016c055070e009400882a905260a9c011802109be1974312805321520c1437186890e0a29045278a0d11fe3c840848116804b) (ReplayFast.packedGroup 5 0xad406c82b8808b13fc2ee876500c228ca021c39513ad010683089d6807b00a40298972805307e401488ef12e601a40454029805200bc01e402990ea00a201ec82d085d00a60458973005201a44774029807a276c01289dd002206a40288029124a425c37186870382275c830803113b100a601e89db004a2774017800b00020224014403d80a2004401e8a85071e022a01ec011124a039470986e30116277439384311c7100e629786fc8063425c37186d90d2e0ba421b85db036a3d4c1e884ba805b171c80180218512017200ec025003d0016006800b000200147408619003d004600891270095004601280211286012c018804100421b5c00e860308a6026c01687251b8e25ec47b80690242090c008402d8082016a010c04100b6053400e804b006225ec02b809b00a2210c4238017135e010c2138a2b237e176c38f87251c3a1b346e389d5008a013c0108547017600e4016806d1dae083450986eb057100e604d80510a46372a016c175026e04d406780670cdd00764bd8049005a250c020805b00c6050401e801d009e00e476685c10f09018e025809b035600c4020805b08ae1c946e380c5014a2752016c09b0082016c0208063009600c422b87251b8e03140ba814d006201740c3802c809728b4020c04112f60126291809a808301cc32f8051004a026c00f8843002e192403a89431f8202ac8f18f8b0a2600bc0248a29070e2df45098a271502177429781c1148e0104340832b093213f409d8599009501d6012801f086e0212039c02f00e601d40d9892d170101ce039900300f101ce03980791fde095203cc02f174901d67da8073805e01445d780498136005c012801f085610dc515894320c2289c0e086810e021014024877880e318d43db808680930d0c024406b896e0172024c0b70091017e053852f0ca206a417986e30db61b8434387050e9207041b891c500be12cc27f84fd08da134c2eb8737027619ac2cc829680c315cc35d405d80ae01544ca404580c2028a003c74b008a02040138006805b03dc0be401f9206007c4e1807d146201741fd804314ae0264028807312ae202c04b8a5d0436291200fc0710132014403e8a3105221b843a486e30d0e19441538a11021201d44ee8f89003e01ac0168a4508aa3c1c6e180c301a5007e03882a7142201f451889fd0086295c32f805d07f6007c746895680d7010c52b806b00a2026403e8a3100ea277403882a71422042414886db03460bcc0528211008601e452b407580e20a9c508810913fa01f4518804314ae0264028801912ae030c00f8a451e9e288a038c98500fa28c40218a57013201444fe8075070e))) (q (q (ReplayFast.packedGroup 4 0x1f54782806b002a25e2003c875000723740268011034a007432f80950006004c00c8eb30dc21d24289801b000d0066008801305a200740018f8b12f1004e00e801900070094490890d11ba0094008801d012a261402681a51d66000c009801b20c200c44bf40138022004c83091a9068609144bf40138dc21d24008804d000f1f443ea802712f9000e0128921005e025400e88dd004a007c001804d0022069475986db1c5238fc371890d0db2015c00984e5009a02940d28eb30dc61a1c3ea86db1c5238fc0e186970a6201ec0b18077000e0874062401380220ba401a801301d5007601b88611111005677f82bf000700a44b982a913aa015c4c680031f1e007c2188003007a2c1c0454003802a00f400e89db1f16000a00ac92513b600f404581a9004a01744948eb30dc21d2436e87510dc61c1434b86df0d1e007432880f70b1a181421b80310c1217642eb815b02ae13fc049817502e6005405f816d11dd005631380150ffa20044ec8673008100e6258813a804f017c01c400393a6015c001804f01160e344eb906113b2009c8f18924804f177451986c70489000e045838713a60b442ee864d00ae06a416b86e30db61b8434387050d9a1d24021852f02de29743bc8039188a416c00187fd100213f40418027008e12cc02282130cde) (ReplayFast.packedGroup 3 0xc634400980062e32003c00318dd0016630800380ba000c002800d001d001602e81930007000c00583f300fd000e008805700ba001c00685c7000607e4211887f1c560a1428040038006001c2e3800d00ba001400890f11c12002409182851f7a3082004c5c9000f002c011805c800b004402e80130012001c2e38289000a0354001400780260024003401380ba002c00880090416171c011400980ba1e9c14c82d9002601c406f8f41001202e2009c025020d004602c800d0022003c02e40118022003402c4011804200ec7a040078846000e0018e4300ae25ac0038003004a00dc02b804d1302025400f890d0fa2)) (q (ReplayFast.packedGroup 2 0x2c0008057007e26bc047801711ce454436f86db0d96015402b800b007e000c015804f0fda023c3f4848f0a9a153c00981f9054e267c037801500220d5c0028025001a138c00f85f9007211b200ac109002a019401980c0802b027c0ee86be8007000c635401380062b12008c00318bd003e0018c66801b) (ReplayFast.packedGroup 1 0xc15480010007015c017800900aa0282000c001005a171c00880070ba20f64007400180aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23102 : (runProg 6 (evenMask 217) (s23102,get4 s23102 0) p23102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h70 h76 h82 h88 h90 h92 h94 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4331 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R Z5573 u90 90),Z986,Z986⟩,⟨Z2249,(R Z7040 u82 82),Z2249,Z2249⟩,Z3197⟩,⟨⟨(R u1 Z200 1),Z4696,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1297,(R Z6013 u110 110),Z1297,Z1297⟩,⟨(R u113 Z2534 113),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3392⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6375 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,(R (R Z7523 u24 24) u88 88),Z2768,Z2768⟩,Z3680⟩,⟨⟨(R u79 Z743 79),(R (R Z5273 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2027,(R (R Z6734 u24 24) u88 88),Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R Z7722 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4440,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5669 u36 36) u100 100),Z1070,Z1070⟩,⟨(R Z2345 u110 110),(R (R Z7090 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3234 63)⟩,⟨⟨Z300,Z4757,Z300,Z300⟩,⟨Z1393,(R (R Z6114 u24 24) u88 88),Z1393,Z1393⟩,⟨(R u49 Z2551 49),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3465⟩,⟨⟨Z587,Z5087,Z587,Z587⟩,⟨Z1712,Z6539,Z1712,Z1712⟩,⟨Z2797,(R (R Z7544 u24 24) u88 88),Z2797,Z2797⟩,Z3759⟩,⟨⟨(R u15 Z762 15),Z5352,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z2070 102),(R (R Z6793 u24 24) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7833 u110 110),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4510,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1100 u24 24),(R (R Z5764 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z376 u24 24),(R (R Z4864 u36 36) u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1494 u94 94),Z6163,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2632 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨(R u79 Z648 79),Z5137,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z6602,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R (R Z7560 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5379 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2138 42),Z6842,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u124 Z3109 124),Z4174⟩⟩,⟨⟨⟨Z147,(R (R Z4578 u36 36) u100 100),Z147,Z147⟩,⟨(R Z1179 u88 88),Z5857,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2504 u110 110),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u65 Z441 65),(R Z4933 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1512,Z6263,Z1512,Z1512⟩,⟨(R Z2696 u100 100),(R (R Z7494 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3617⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5189,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z6659 u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2897,Z7631,Z2897,Z2897⟩,Z3879⟩,⟨⟨Z948,(R (R (R Z5511 u36 36) u90 90) u100 100),Z948,Z948⟩,⟨(R u42 Z2154 42),(R (R (R (R Z6948 u24 24) u70 70) u88 88) u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u63 Z3140 63),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1016 92),(R (R Z5598 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2300,(R Z7048 u82 82),Z2300,Z2300⟩,Z3202⟩,⟨⟨(R u65 Z232 65),Z4708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z6031 u70 70),Z1307,Z1307⟩,⟨(R u113 Z2538 113),(R (R Z7253 u82 82) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3399⟩,⟨⟨(R u15 Z518 15),(R Z5050 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1629 u28 28),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2779 u38 38),(R (R (R Z7527 u24 24) u88 88) u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3690⟩,⟨⟨(R u79 Z747 79),Z5307,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2038,Z6747,Z2038,Z2038⟩,⟨Z2961,(R (R Z7727 u94 94) u110 110),Z2961,Z2961⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,(R (R Z5711 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2352,(R (R Z7094 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z320 15),Z4767,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z6131,(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R u113 Z2572 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3493⟩,⟨⟨(R Z591 u28 28),Z5101,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1765,Z6551,Z1765,Z1765⟩,⟨Z2806,(R (R (R Z7548 u24 24) u88 88) u110 110),Z2806,Z2806⟩,Z3763⟩,⟨⟨(R u15 Z766 15),Z5359,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2081 u100 100),(R (R Z6799 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3056 127),Z4126⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4516 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R Z5775 u36 36) u100 100),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7158,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨Z386,Z4897,Z386,Z386⟩,⟨Z1499,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1499,Z1499⟩,⟨(R u113 Z2636 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3566⟩,⟨⟨(R u79 Z659 79),Z5144,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),(R Z6615 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R (R Z7564 u24 24) u88 88),Z2855,Z2855⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5411,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2142 42),Z6873,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u124 (R u92 Z3113 92) 124),(R Z4198 u90 90)⟩⟩,⟨⟨⟨Z158,Z4628,Z158,Z158⟩,⟨Z1259,Z5867,Z1259,Z1259⟩,⟨(R u49 Z2518 49),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3317⟩,⟨⟨(R u65 Z450 65),(R Z4946 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z6322,Z1516,Z1516⟩,⟨(R u113 Z2727 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z5197,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z6675 u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R Z2908 u88 88),(R Z7692 u94 94),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3885⟩,⟨⟨Z952,(R Z5531 u90 90),Z952,Z952⟩,⟨Z2191,(R (R (R Z6953 u24 24) u70 70) u88 88),Z2191,Z2191⟩,(R u127 Z3154 127),(R (R Z4273 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4410 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5616 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2318,(R (R Z7068 u24 24) u88 88),Z2318,Z2318⟩,(R Z3224 u110 110)⟩,⟨⟨(R Z244 u70 70),Z4726,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1356,(R Z6062 u70 70),Z1356,Z1356⟩,⟨(R u49 Z2543 49),(R Z7277 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3437⟩,⟨⟨(R u79 Z550 79),Z5070,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6391 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2789 102),(R (R Z7531 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3718⟩,⟨⟨(R u79 Z751 79),(R Z5328 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6754 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u124 Z2992 124),Z7754,(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4476 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,(R (R Z5716 u36 36) u100 100),Z1083,Z1083⟩,⟨(R u42 Z2360 42),Z7106,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z4789 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1464,Z6142,Z1464,Z1464⟩,⟨(R u49 Z2596 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3501⟩,⟨⟨(R u15 Z622 15),(R Z5111 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u36 36),Z6559,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z7552 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3769⟩,⟨⟨(R u79 Z787 79),Z5365,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2122,(R (R Z6803 u24 24) u88 88),Z2122,Z2122⟩,(R u127 Z3063 127),Z4146⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,(R (R Z5780 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2476,Z7166,Z2476,Z2476⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4910 u76 76),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1504,(R Z6207 u82 82),Z1504,Z1504⟩,⟨(R Z2670 u36 36),(R (R Z7408 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3593⟩,⟨⟨Z689,(R (R Z5152 u36 36) u100 100),Z689,Z689⟩,⟨(R u102 Z1906 102),Z6632,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2871,(R Z7583 u94 94),Z2871,Z2871⟩,Z3847⟩,⟨⟨Z887,(R Z5427 u90 90),Z887,Z887⟩,⟨(R u42 Z2146 42),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u124 (R u92 Z3117 92) 124),(R (R Z4213 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,Z4638,Z179,Z179⟩,⟨(R Z1283 u90 90),(R Z5963 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3325⟩,⟨⟨Z471,(R (R Z4968 u76 76) u90 90),Z471,Z471⟩,⟨Z1520,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1520,Z1520⟩,⟨(R u113 Z2738 113),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨(R u15 Z730 15),Z5207,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2002,Z6703,Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R Z7698 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3978⟩,⟨⟨Z965,(R Z5539 u90 90),Z965,Z965⟩,⟨Z2236,(R (R (R Z6957 u24 24) u70 70) u88 88),Z2236,Z2236⟩,(R u127 Z3165 127),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4426,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1052,Z5659,Z1052,Z1052⟩,⟨Z2340,(R (R Z7086 u24 24) u88 88),Z2340,Z2340⟩,(R (R Z3228 u94 94) u110 110)⟩,⟨⟨(R Z270 u38 38),(R Z4740 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 Z1369 92),(R Z6083 u70 70),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2547 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨(R u79 Z557 79),Z5080,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6399 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2793 102),(R (R Z7540 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3742⟩,⟨⟨Z758,(R Z5335 u90 90),Z758,Z758⟩,⟨(R u102 Z2060 102),(R Z6768 u94 94),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3030 63),Z7762,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4494,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,Z5749,Z1093,Z1093⟩,⟨(R Z2372 u38 38),(R (R Z7124 u94 94) u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4849 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,Z6151,Z1471,Z1471⟩,⟨(R u113 Z2621 113),Z7354,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3524⟩,⟨⟨(R u15 Z634 15),(R (R Z5128 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),Z6574,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2837 127),(R (R Z7556 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩,⟨⟨(R u79 Z794 79),Z5372,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2133 u106 106),Z6817,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z3105 124),Z4166⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4570 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R (R Z5787 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2498,(R Z7195 u82 82),Z2498,Z2498⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z423 1),(R Z4920 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1508,(R Z6223 u82 82),Z1508,Z1508⟩,⟨(R u124 Z2682 124),(R Z7443 u94 94),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3613⟩,⟨⟨Z695,Z5167,Z695,Z695⟩,⟨(R u102 Z1953 102),Z6643,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2886,Z7596,Z2886,Z2886⟩,Z3868⟩,⟨⟨Z922,(R (R Z5468 u36 36) u100 100),Z922,Z922⟩,⟨(R u42 Z2150 42),(R (R Z6915 u70 70) u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u63 Z3126 63),Z4234⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4678,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1293,Z5990,Z1293,Z1293⟩,⟨(R u113 Z2530 113),(R (R Z7238 u82 82) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5008 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6367 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩,⟨⟨(R u15 Z735 15),(R (R Z5248 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,(R (R Z6720 u70 70) u94 94),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z7715 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3994 u90 90)⟩,⟨⟨Z970,(R (R (R Z5547 u36 36) u90 90) u100 100),Z970,Z970⟩,⟨Z2241,(R (R (R Z6988 u70 70) u94 94) u110 110),Z2241,Z2241⟩,Z3185,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4332 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 Z1004 92),(R Z5577 u90 90),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u42 Z2255 42),(R (R Z7042 u82 82) u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3199⟩,⟨⟨(R u1 Z201 1),Z4698,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,(R Z6015 u110 110),Z1298,Z1298⟩,⟨(R u113 Z2535 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3394⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1606,(R (R Z6379 u24 24) u88 88),Z1606,Z1606⟩,⟨(R Z2776 u38 38),(R (R Z7524 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3684⟩,⟨⟨(R u79 Z744 79),(R (R Z5274 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2028,Z6735,Z2028,Z2028⟩,⟨(R u113 Z2955 113),(R (R Z7723 u94 94) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1071,(R (R Z5671 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2347,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2347,Z2347⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z305 15),(R (R Z4758 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 Z1425 92),(R (R Z6115 u24 24) u88 88),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2568 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3488⟩,⟨⟨(R Z588 u28 28),(R Z5088 u90 90),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6543,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),(R (R Z7545 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3760⟩,⟨⟨(R u15 Z763 15),(R (R Z5353 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z2071 102),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7836,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4513 u36 36) u100 100),Z88,Z88⟩,⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R Z5765 u36 36) u100 100),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7133 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z4865 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1495 u94 94),Z6168,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2633 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3539⟩,⟨⟨(R u79 Z656 79),(R (R Z5138 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,Z6603,Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5381 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2139 42),(R Z6844 u110 110),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u124 (R u92 Z3110 92) 124),Z4176⟩⟩,⟨⟨⟨Z149,(R (R Z4580 u36 36) u100 100),Z149,Z149⟩,⟨(R Z1180 u88 88),Z5859,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2505,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2505,Z2505⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z446 65),(R Z4934 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,(R (R Z6294 u24 24) u88 88),Z1513,Z1513⟩,⟨(R u49 Z2706 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z5193,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6663,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨Z2899,(R Z7688 u94 94),Z2899,Z2899⟩,Z3880⟩,⟨⟨Z949,(R Z5521 u90 90),Z949,Z949⟩,⟨(R u42 Z2155 42),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3151 127),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4398 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5611 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2303,(R Z7052 u82 82),Z2303,Z2303⟩,Z3203⟩,⟨⟨(R u65 Z237 65),Z4710,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1308,(R Z6042 u70 70),Z1308,Z1308⟩,⟨(R u113 Z2540 113),(R Z7254 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3432⟩,⟨⟨(R u15 Z519 15),(R Z5053 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2781,(R (R Z7528 u24 24) u88 88),Z2781,Z2781⟩,Z3691⟩,⟨⟨(R u79 Z748 79),(R Z5313 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2039,(R Z6748 u82 82),Z2039,Z2039⟩,⟨Z2965,(R (R Z7729 u94 94) u110 110),Z2965,Z2965⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4466,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5712 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u42 Z2354 42),(R Z7096 u94 94),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z4774 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),Z6132,(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,⟨(R u113 Z2573 113),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3495⟩,⟨⟨Z618,(R Z5103 u90 90),Z618,Z618⟩,⟨Z1782,Z6552,Z1782,Z1782⟩,⟨(R u63 Z2808 63),(R (R Z7549 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3764⟩,⟨⟨(R u15 Z767 15),Z5360,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2084 42),(R (R Z6800 u24 24) u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3057 127),(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4534,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R Z5776 u36 36) u100 100),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7159 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨Z397,Z4900,Z397,Z397⟩,⟨Z1501,(R Z6195 u82 82),Z1501,Z1501⟩,⟨Z2645,(R (R Z7405 u24 24) u88 88),Z2645,Z2645⟩,Z3575⟩,⟨⟨(R u79 Z660 79),Z5145,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),Z6619,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R (R Z7565 u24 24) u88 88),Z2859,Z2859⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5414,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2143 42),(R Z6880 u110 110),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u124 Z3114 124),Z4202⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4630,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1274,Z5870,Z1274,Z1274⟩,⟨(R u49 Z2522 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3318⟩,⟨⟨(R u65 Z452 65),(R Z4948 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1517,(R Z6335 u110 110),Z1517,Z1517⟩,⟨(R u113 Z2731 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩,⟨⟨(R u15 Z726 15),(R (R Z5198 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,Z6679,Z1977,Z1977⟩,⟨(R Z2909 u88 88),(R (R Z7693 u94 94) u110 110),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3886⟩,⟨⟨Z953,(R (R (R Z5532 u36 36) u90 90) u100 100),Z953,Z953⟩,⟨Z2212,(R (R (R Z6954 u24 24) u70 70) u88 88),Z2212,Z2212⟩,(R u127 Z3162 127),(R (R Z4274 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4412 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,(R (R Z5653 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2319,(R (R Z7082 u24 24) u88 88),Z2319,Z2319⟩,(R Z3225 u94 94)⟩,⟨⟨Z249,Z4728,Z249,Z249⟩,⟨Z1361,(R Z6063 u70 70),Z1361,Z1361⟩,⟨(R u49 Z2544 49),(R (R Z7279 u82 82) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3451⟩,⟨⟨(R u79 Z551 79),(R Z5074 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6394 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2790,(R (R Z7532 u24 24) u88 88),Z2790,Z2790⟩,Z3733⟩,⟨⟨(R u79 Z752 79),(R Z5329 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6763 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u124 Z3002 124),(R Z7755 u110 110),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4482,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1084,Z5739,Z1084,Z1084⟩,⟨(R u42 Z2361 42),(R Z7118 u94 94),(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z4803 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,Z6143,Z1465,Z1465⟩,⟨(R u49 Z2597 49),(R Z7321 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3505⟩,⟨⟨(R u15 Z630 15),(R Z5114 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1789 u36 36),Z6563,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2824 63),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3773⟩,⟨⟨(R u79 Z788 79),Z5368,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2125,(R (R Z6804 u24 24) u88 88),Z2125,Z2125⟩,(R u124 Z3099 124),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4558 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R (R Z5782 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2477,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2477,Z2477⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1505,(R Z6211 u82 82),Z1505,Z1505⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z7409 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3594⟩,⟨⟨Z690,(R (R Z5153 u36 36) u100 100),Z690,Z690⟩,⟨Z1911,Z6635,Z1911,Z1911⟩,⟨(R Z2881 u24 24),(R Z7585 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3854⟩,⟨⟨Z888,(R (R Z5444 u36 36) u100 100),Z888,Z888⟩,⟨(R u42 Z2147 42),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u124 Z3118 124),(R (R Z4214 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4646,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1285 u90 90),Z5970,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2527 113),(R Z7220 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨(R u42 Z472 42),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨(R u15 Z731 15),(R (R Z5212 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2004,(R (R Z6714 u70 70) u82 82),Z2004,Z2004⟩,⟨(R u49 Z2927 49),(R Z7700 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3980⟩,⟨⟨Z966,(R Z5541 u90 90),Z966,Z966⟩,⟨Z2237,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2237,Z2237⟩,(R u127 Z3166 127),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4430 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,Z5660,Z1053,Z1053⟩,⟨(R Z2342 u110 110),(R (R Z7087 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R Z3229 u94 94) u110 110)⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u92 Z1370 92),(R (R Z6087 u70 70) u110 110),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2548 49),(R Z7291 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩,⟨⟨(R Z562 u76 76),Z5083,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6534,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2794,(R (R Z7541 u24 24) u88 88),Z2794,Z2794⟩,Z3749⟩,⟨⟨(R u15 Z759 15),(R Z5336 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2064,Z6778,Z2064,Z2064⟩,⟨(R u63 Z3031 63),(R Z7765 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4498,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1094,Z5751,Z1094,Z1094⟩,⟨Z2401,(R Z7125 u94 94),Z2401,Z2401⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z346 79),Z4855,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,(R Z6155 u110 110),Z1490,Z1490⟩,⟨(R u113 Z2622 113),Z7355,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3525⟩,⟨⟨(R u79 Z645 79),Z5130,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),Z6575,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2840 127),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3799⟩,⟨⟨(R Z810 u76 76),(R (R Z5374 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2134 u106 106),(R Z6832 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u124 (R u92 Z3106 92) 124),Z4168⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4572 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z5824,Z1171,Z1171⟩,⟨(R Z2501 u110 110),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z434 65),(R Z4921 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,(R Z6227 u82 82),Z1509,Z1509⟩,⟨(R u124 Z2684 124),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3614⟩,⟨⟨Z696,Z5168,Z696,Z696⟩,⟨(R u102 Z1956 102),Z6647,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2888,Z7617,Z2888,Z2888⟩,Z3873⟩,⟨⟨Z935,(R (R Z5469 u36 36) u100 100),Z935,Z935⟩,⟨(R u42 Z2151 42),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 Z3127 63),Z4238⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4680,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1294,Z5991,Z1294,Z1294⟩,⟨(R u113 Z2531 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2753,Z2753⟩,Z3663⟩,⟨⟨(R u15 Z739 15),(R (R Z5258 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2022,(R Z6721 u70 70),Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R Z7717 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4002⟩,⟨⟨Z973,(R (R (R Z5548 u36 36) u90 90) u100 100),Z973,Z973⟩,⟨Z2242,(R (R Z7018 u70 70) u110 110),Z2242,Z2242⟩,Z3194,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4348,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1005 92),(R Z5581 u90 90),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u124 Z2274 124),(R Z7043 u82 82),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3200⟩,⟨⟨(R u1 Z211 1),Z4700,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1305,Z6019,Z1305,Z1305⟩,⟨(R u113 Z2536 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3395⟩,⟨⟨Z512,(R Z5043 u76 76),Z512,Z512⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6382 u24 24) u88 88),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2777 u38 38),(R (R Z7525 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3686⟩,⟨⟨(R u79 Z745 79),(R (R Z5276 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2029,Z6738,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7724 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4450,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,Z5698,Z1072,Z1072⟩,⟨(R u42 Z2349 42),(R (R Z7092 u24 24) u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z308 15),Z4763,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R (R Z6116 u24 24) u88 88),(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨(R u113 Z2569 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3489⟩,⟨⟨(R Z589 u28 28),(R (R Z5092 u36 36) u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u102 Z1757 102),Z6547,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2799 102),(R (R Z7546 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3761⟩,⟨⟨(R u15 Z764 15),Z5355,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z2072 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7839 u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4514 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5767 u36 36) u100 100),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z378 u24 24),(R (R Z4867 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1496 u94 94),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2634 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨(R u79 Z657 79),Z5140,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),Z6607,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5404,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2140 42),Z6847,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u124 Z3111 124),Z4186⟩⟩,⟨⟨⟨Z152,(R (R Z4586 u36 36) u100 100),Z152,Z152⟩,⟨Z1181,Z5863,Z1181,Z1181⟩,⟨(R u49 Z2510 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4938 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1514,Z6310,Z1514,Z1514⟩,⟨(R u49 Z2707 49),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R Z5194 u90 90),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z6667,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨Z2906,(R Z7690 u94 94),Z2906,Z2906⟩,Z3881⟩,⟨⟨Z950,(R (R (R Z5522 u36 36) u90 90) u100 100),Z950,Z950⟩,⟨(R u42 Z2156 42),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3152 127),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4406 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5613 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2304,(R (R Z7054 u24 24) u88 88),Z2304,Z2304⟩,Z3208⟩,⟨⟨(R u65 Z238 65),Z4718,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1314 u28 28),(R (R (R Z6046 u24 24) u70 70) u88 88),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2541,(R Z7255 u82 82),Z2541,Z2541⟩,Z3433⟩,⟨⟨(R u15 Z524 15),(R (R Z5063 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z6388 u24 24) u88 88) u110 110),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u102 Z2782 102),(R (R Z7529 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3694⟩,⟨⟨(R u79 Z749 79),(R (R Z5317 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2040,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2040,Z2040⟩,⟨(R u42 Z2984 42),(R Z7731 u94 94),(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4470,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1081,(R (R Z5713 u36 36) u100 100),Z1081,Z1081⟩,⟨(R u42 Z2355 42),Z7102,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z331 79),(R Z4785 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,Z6135,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3496⟩,⟨⟨(R u15 Z619 15),(R Z5104 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1786 u36 36),(R Z6554 u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2811 63),(R (R Z7550 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩,⟨⟨(R u15 Z768 15),Z5362,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2099,(R (R Z6801 u24 24) u88 88),Z2099,Z2099⟩,(R u127 Z3061 127),Z4138⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4538,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z5778 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2454,Z7162,Z2454,Z2454⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4905 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1502,(R Z6199 u82 82),Z1502,Z1502⟩,⟨Z2647,(R (R Z7406 u24 24) u88 88),Z2647,Z2647⟩,Z3589⟩,⟨⟨Z671,Z5147,Z671,Z671⟩,⟨(R u102 Z1899 102),Z6630,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2860,(R (R Z7566 u24 24) u88 88),Z2860,Z2860⟩,Z3831⟩,⟨⟨Z875,(R Z5420 u90 90),Z875,Z875⟩,⟨(R u42 Z2144 42),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u124 (R u92 Z3115 92) 124),Z4206⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4634,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1280,Z5883,Z1280,Z1280⟩,⟨(R u49 Z2524 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨Z459,(R (R Z4952 u76 76) u90 90),Z459,Z459⟩,⟨Z1518,(R (R Z6350 u24 24) u88 88),Z1518,Z1518⟩,⟨(R u113 Z2732 113),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩,⟨⟨(R u15 Z727 15),Z5202,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1978,(R Z6691 u110 110),Z1978,Z1978⟩,⟨(R Z2910 u88 88),(R Z7694 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z3899 u76 76)⟩,⟨⟨Z961,(R Z5536 u90 90),Z961,Z961⟩,⟨Z2217,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z2217,Z2217⟩,(R u127 Z3163 127),(R (R Z4275 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4418 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,Z5655,Z1048,Z1048⟩,⟨Z2338,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2338,Z2338⟩,(R (R Z3226 u94 94) u110 110)⟩,⟨⟨Z258,(R Z4733 u76 76),Z258,Z258⟩,⟨(R Z1364 u28 28),(R Z6067 u70 70),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2545 49),(R Z7282 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3452⟩,⟨⟨(R u79 Z555 79),Z5077,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6395 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2791 102),(R (R Z7534 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3735⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z2058 102),(R (R Z6765 u24 24) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7758,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4484,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1085,Z5743,Z1085,Z1085⟩,⟨Z2364,(R Z7121 u94 94),Z2364,Z2364⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z341 79),(R Z4815 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1469,Z6147,Z1469,Z1469⟩,⟨(R u49 Z2598 49),(R Z7348 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩,⟨⟨(R u15 Z631 15),(R (R Z5117 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1791,Z6568,Z1791,Z1791⟩,⟨(R u63 Z2826 63),(R (R Z7554 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩,⟨⟨(R u79 Z792 79),Z5369,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2130 u106 106),(R (R Z6805 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u124 Z3100 124),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4560 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R (R Z5783 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2478,(R (R Z7177 u82 82) u94 94),Z2478,Z2478⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4916 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1506,(R Z6215 u82 82),Z1506,Z1506⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z7412 u94 94),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3595⟩,⟨⟨Z691,(R (R Z5154 u36 36) u100 100),Z691,Z691⟩,⟨Z1923,(R Z6638 u110 110),Z1923,Z1923⟩,⟨(R Z2883 u24 24),(R Z7586 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3861⟩,⟨⟨Z889,(R (R Z5454 u36 36) u100 100),Z889,Z889⟩,⟨(R u42 Z2148 42),(R (R Z6907 u70 70) u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3124,(R (R Z4215 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4648,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1286 u90 90),(R (R Z5974 u24 24) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2528 113),(R Z7222 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3352⟩,⟨⟨(R u42 Z475 42),(R (R Z4975 u76 76) u90 90),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6363 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2006,(R Z6716 u70 70),Z2006,Z2006⟩,⟨(R u49 Z2930 49),(R (R Z7701 u94 94) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3982⟩,⟨⟨Z967,(R (R (R Z5543 u36 36) u90 90) u100 100),Z967,Z967⟩,⟨Z2238,(R (R Z6982 u70 70) u94 94),Z2238,Z2238⟩,Z3175,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4432 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1057,Z5662,Z1057,Z1057⟩,⟨(R Z2343 u110 110),(R (R Z7088 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z272 u38 38),(R Z4747 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u92 Z1371 92),(R Z6091 u70 70),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2549 49),(R Z7292 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3462⟩,⟨⟨Z580,Z5084,Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2795 102),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3756⟩,⟨⟨(R u15 Z760 15),(R Z5339 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2065,(R (R Z6779 u24 24) u88 88),Z2065,Z2065⟩,⟨(R u63 Z3036 63),Z7767,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4502,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z5762 u36 36) u100 100),Z1095,Z1095⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7127 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3256 127)⟩,⟨⟨Z353,(R (R Z4860 u36 36) u100 100),Z353,Z353⟩,⟨Z1491,(R Z6156 u110 110),Z1491,Z1491⟩,⟨(R u113 Z2623 113),Z7374,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3527⟩,⟨⟨(R u79 Z646 79),Z5134,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),(R Z6587 u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2841 127),(R (R Z7558 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3810⟩,⟨⟨Z811,(R (R Z5376 u36 36) u100 100),Z811,Z811⟩,⟨Z2135,(R Z6834 u94 94),Z2135,Z2135⟩,(R u124 (R u92 Z3107 92) 124),Z4170⟩⟩,⟨⟨⟨Z141,(R (R Z4574 u36 36) u100 100),Z141,Z141⟩,⟨(R Z1176 u88 88),Z5834,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2502 u110 110),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R (R Z6238 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u124 Z2688 124),(R (R Z7491 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3615⟩,⟨⟨Z697,Z5179,Z697,Z697⟩,⟨(R u102 Z1962 102),Z6652,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2891,Z7624,Z2891,Z2891⟩,Z3874⟩,⟨⟨Z940,(R (R Z5472 u36 36) u100 100),Z940,Z940⟩,⟨(R u42 Z2152 42),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u63 Z3128 63),Z4242⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4682,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1295,Z5999,Z1295,Z1295⟩,⟨(R u113 Z2532 113),(R (R Z7241 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3378⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6371 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2755,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2755,Z2755⟩,Z3668⟩,⟨⟨(R u15 Z741 15),(R (R Z5269 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2024,(R (R Z6727 u70 70) u110 110),Z2024,Z2024⟩,⟨(R u113 Z2947 113),(R Z7718 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4006⟩,⟨⟨Z974,(R (R (R Z5550 u36 36) u90 90) u100 100),Z974,Z974⟩,⟨(R u42 Z2243 42),(R Z7034 u70 70),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3195,(R (R Z4329 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4374 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,(R Z5583 u90 90),Z1006,Z1006⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z7047 u82 82),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3201⟩,⟨⟨(R u1 Z213 1),Z4706,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1306,Z6023,Z1306,Z1306⟩,⟨(R u113 Z2537 113),(R Z7251 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3397⟩,⟨⟨(R u15 Z517 15),(R Z5047 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z6383 u24 24) u88 88),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2778 u38 38),(R (R Z7526 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3689⟩,⟨⟨(R u79 Z746 79),Z5299,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2030,Z6742,Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R Z7726 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,(R (R Z5709 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2351,(R (R Z7093 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z309 15),Z4764,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u124 (R u92 Z1429 92) 124),Z6130,(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨(R u113 Z2570 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3491⟩,⟨⟨(R Z590 u28 28),Z5094,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6548,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2801,(R (R Z7547 u24 24) u88 88),Z2801,Z2801⟩,Z3762⟩,⟨⟨(R u15 Z765 15),Z5358,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2076,(R (R Z6798 u24 24) u88 88),Z2076,Z2076⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7845 u110 110),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4515 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5774 u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7154 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z379 u24 24),Z4894,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1497 u94 94),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2635 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨(R u79 Z658 79),Z5143,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),Z6611,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5408,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2141 42),(R Z6870 u110 110),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u124 (R u92 Z3112 92) 124),Z4190⟩⟩,⟨⟨⟨Z153,(R (R Z4588 u36 36) u100 100),Z153,Z153⟩,⟨Z1236,Z5865,Z1236,Z1236⟩,⟨(R u49 Z2514 49),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1515,Z6314,Z1515,Z1515⟩,⟨(R u49 Z2719 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z5195,(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z6672,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R Z2907 u88 88),(R Z7691 u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3882⟩,⟨⟨Z951,(R Z5528 u90 90),Z951,Z951⟩,⟨Z2189,(R (R (R Z6952 u24 24) u70 70) u88 88),Z2189,Z2189⟩,(R u127 Z3153 127),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4408 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R Z5614 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2314,(R Z7057 u94 94),Z2314,Z2314⟩,Z3214⟩,⟨⟨(R u65 Z239 65),Z4720,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,(R (R (R Z6047 u24 24) u70 70) u88 88),Z1355,Z1355⟩,⟨(R u49 Z2542 49),(R Z7256 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3434⟩,⟨⟨(R u15 Z531 15),Z5069,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6390 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u102 Z2787 102),(R (R Z7530 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3716⟩,⟨⟨(R u79 Z750 79),(R Z5327 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,(R Z6751 u82 82),Z2050,Z2050⟩,⟨(R Z2987 u60 60),Z7733,(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4474 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5714 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2358,Z7104,Z2358,Z2358⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z334 79),Z4788,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1452,Z6139,Z1452,Z1452⟩,⟨Z2594,(R (R Z7318 u24 24) u88 88),Z2594,Z2594⟩,Z3498⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1787 u36 36),(R Z6555 u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2814 63),(R (R Z7551 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩,⟨⟨(R u79 Z786 79),(R (R Z5363 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2121,Z2121⟩,(R u127 Z3062 127),Z4142⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4542,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R (R Z5779 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2465,(R Z7163 u110 110),Z2465,Z2465⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z401 u70 70),(R Z4906 u76 76),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1503,(R Z6203 u82 82),Z1503,Z1503⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R (R Z7407 u24 24) u88 88) u110 110),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3591⟩,⟨⟨Z688,(R (R Z5149 u36 36) u100 100),Z688,Z688⟩,⟨(R u102 Z1901 102),Z6631,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2870,(R Z7578 u94 94),Z2870,Z2870⟩,Z3832⟩,⟨⟨Z886,(R (R (R Z5421 u36 36) u90 90) u100 100),Z886,Z886⟩,⟨(R u42 Z2145 42),(R Z6894 u70 70),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u124 (R u92 Z3116 92) 124),Z4210⟩⟩,⟨⟨⟨Z173,Z4636,Z173,Z173⟩,⟨(R Z1282 u90 90),Z5959,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2525 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3321⟩,⟨⟨Z465,(R (R (R Z4956 u36 36) u76 76) u100 100),Z465,Z465⟩,⟨Z1519,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1519,Z1519⟩,⟨(R u113 Z2733 113),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3639⟩,⟨⟨(R u15 Z728 15),Z5204,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2001,(R Z6695 u110 110),Z2001,Z2001⟩,⟨(R Z2911 u88 88),(R Z7696 u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3907⟩,⟨⟨Z964,(R Z5538 u90 90),Z964,Z964⟩,⟨Z2218,(R (R (R Z6956 u24 24) u70 70) u88 88),Z2218,Z2218⟩,(R u127 Z3164 127),(R (R Z4276 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,Z5658,Z1051,Z1051⟩,⟨Z2339,(R (R Z7085 u24 24) u88 88),Z2339,Z2339⟩,(R (R Z3227 u94 94) u110 110)⟩,⟨⟨Z261,(R (R Z4737 u76 76) u90 90),Z261,Z261⟩,⟨(R Z1366 u28 28),(R Z6079 u70 70),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2546 49),(R Z7286 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨(R u79 Z556 79),(R (R Z5078 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6398 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2792,(R (R Z7537 u24 24) u88 88),Z2792,Z2792⟩,Z3739⟩,⟨⟨(R u79 Z757 79),(R Z5334 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z2059 102),Z6766,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3018,(R Z7759 u110 110),Z3018,Z3018⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,Z5746,Z1086,Z1086⟩,⟨(R u42 Z2367 42),(R Z7123 u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,Z6148,Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R (R Z7349 u94 94) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3521⟩,⟨⟨(R u15 Z633 15),Z5127,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1808,Z6571,Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R (R Z7555 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩,⟨⟨(R u79 Z793 79),Z5370,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2131 u106 106),(R Z6807 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 (R u92 Z3101 92) 124),Z4158⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4568 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z5785 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2479,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2479,Z2479⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z414 1),(R Z4917 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,(R (R Z6219 u82 82) u110 110),Z1507,Z1507⟩,⟨(R u124 Z2678 124),(R Z7434 u94 94),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3596⟩,⟨⟨Z694,(R (R Z5156 u36 36) u100 100),Z694,Z694⟩,⟨(R u102 Z1951 102),(R Z6639 u110 110),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2884 u24 24),(R Z7587 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3866⟩,⟨⟨Z917,(R (R Z5465 u36 36) u100 100),Z917,Z917⟩,⟨(R u42 Z2149 42),(R (R Z6914 u70 70) u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u63 Z3125 63),(R (R Z4216 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4674,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1287,(R Z5986 u94 94),Z1287,Z1287⟩,⟨(R u113 Z2529 113),(R Z7226 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨(R u42 Z478 42),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6366 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩,⟨⟨(R u15 Z734 15),(R (R Z5237 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2009,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R (R Z7714 u94 94) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3986⟩,⟨⟨Z969,(R (R (R Z5546 u36 36) u90 90) u100 100),Z969,Z969⟩,⟨Z2240,(R (R Z6985 u70 70) u94 94),Z2240,Z2240⟩,Z3177,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4438,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,(R (R Z5668 u36 36) u100 100),Z1063,Z1063⟩,⟨(R Z2344 u110 110),(R (R Z7089 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z273 u38 38),(R Z4754 u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u92 Z1376 92),(R Z6103 u82 82),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2550 49),(R Z7296 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3463⟩,⟨⟨(R Z586 u28 28),Z5085,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2796 102),(R (R Z7543 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3758⟩,⟨⟨(R u15 Z761 15),(R (R Z5342 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2066,(R Z6782 u94 94),Z2066,Z2066⟩,⟨(R u63 Z3037 63),Z7768,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4504,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R (R Z5763 u36 36) u100 100),Z1096,Z1096⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨Z366,(R (R Z4863 u36 36) u100 100),Z366,Z366⟩,⟨Z1492,Z6159,Z1492,Z1492⟩,⟨(R u113 Z2624 113),Z7380,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3531⟩,⟨⟨(R u79 Z647 79),Z5135,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),Z6591,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z7559 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5378 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2137 42),(R (R Z6835 u94 94) u110 110),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u124 Z3108 124),Z4172⟩⟩,⟨⟨⟨Z146,(R (R Z4576 u36 36) u100 100),Z146,Z146⟩,⟨(R Z1177 u88 88),Z5853,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2503 u110 110),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u65 Z440 65),(R Z4931 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1511,Z6255,Z1511,Z1511⟩,⟨(R u124 Z2691 124),(R (R Z7493 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3616⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5187,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6656,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2896,Z7626,Z2896,Z2896⟩,Z3875⟩,⟨⟨Z941,Z5484,Z941,Z941⟩,⟨(R u42 Z2153 42),(R (R Z6935 u70 70) u94 94),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u63 Z3137 63),Z4250⟩⟩,⟨⟨⟨Z194,Z4690,Z194,Z194⟩,⟨Z1296,Z6003,Z1296,Z1296⟩,⟨(R u113 Z2533 113),(R (R Z7243 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3380⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6374 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2764,(R (R Z7522 u24 24) u88 88),Z2764,Z2764⟩,Z3670⟩,⟨⟨(R u79 Z742 79),(R (R Z5272 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2025,(R Z6731 u82 82),Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R (R Z7719 u94 94) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z980,(R Z5562 u90 90),Z980,Z980⟩,⟨(R u42 Z2246 42),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3196,(R (R Z4330 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23102 ok23102)
